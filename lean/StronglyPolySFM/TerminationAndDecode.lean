module

public import StronglyPolySFM.PrefixCut
public import StronglyPolySFM.CoordSeparation
public import StronglyPolySFM.RationalRecentering
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# StronglyPolySFM.TerminationAndDecode

Section 7 and Theorem 1 of the manuscript:
- AM–GM eigenvalue bound `det H(0) ≤ (tr H(0) / n)^n` and origin barrier upper bound eq. (19);
- Theorem 16 (`thm:rounds`): Explicit resolution of the potential bound giving
  `k' ≤ 120000 * n * log(n + 2)` cut insertions for all `n ≥ 2`;
- Proposition 17 (`prop:decode`): Downward induction correctness of the terminal Birkhoff
  decoder (`terminalDecodeBlocks`), endpoint restoration (`F(∅) > c`, `F(P_k) > c`),
  exact characterization of ALL minimizers of `f`, and exact round/width/query counts
  (`k - 1` rounds, width `≤ k - 1`, `k(k-1)/2` queries);
- Theorem 1 (`thm:main`): Complete end-to-end deterministic strongly polynomial SFM
  algorithm assembling merges, weighted-tree separation, short prefix cuts, rational
  recentering, termination within `O(n log(n+2))` rounds (width `≤ n + 1`), and
  terminal Birkhoff decoding of all minimizers.
-/

namespace StronglyPolySFM

open scoped BigOperators Matrix
open StronglyPolySFM.SpecDefs

/-! ### AM–GM Determinant Bound & Origin Barrier Envelope (eq. (19)) -/

/-- AM–GM on the `n` positive eigenvalues of symmetric positive definite `H(0)`:
`det H(0) ≤ (trace H(0) / n)^n` for `n ≥ 1`. -/
theorem metricH_det_le_trace_div_pow {n m : ℕ} (hn : 1 ≤ n) (K : Polytope n m) :
    (metricH K 0).det ≤ (Matrix.trace (metricH K 0) / (n : ℝ)) ^ n := by
  have hHerm := metricH_isHermitian K 0
  have hPos := metricH_posDef (zero_inIntPolytope K)
  have heig_pos : ∀ i : Fin n, 0 < hHerm.eigenvalues i := fun i =>
    (hHerm.posDef_iff_eigenvalues_pos.mp hPos) i
  have hdet : (metricH K 0).det = ∏ i : Fin n, hHerm.eigenvalues i := hHerm.det_eq_prod_eigenvalues
  have htr : Matrix.trace (metricH K 0) = ∑ i : Fin n, hHerm.eigenvalues i :=
    hHerm.trace_eq_sum_eigenvalues
  rw [hdet, htr]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hsum_w : ∑ _i : Fin n, (1 / (n : ℝ)) = 1 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one_div, div_self (ne_of_gt hn_pos)]
  have hamgm := Real.geom_mean_le_arith_mean_weighted Finset.univ (fun _ : Fin n => (1 / (n : ℝ)))
    hHerm.eigenvalues (fun _ _ => by positivity) hsum_w (fun i _ => le_of_lt (heig_pos i))
  have hlhs : ∏ i : Fin n, (hHerm.eigenvalues i) ^ (1 / (n : ℝ)) =
      (∏ i : Fin n, hHerm.eigenvalues i) ^ (1 / (n : ℝ)) := by
    rw [Real.finsetProd_rpow _ _ (fun i _ => le_of_lt (heig_pos i))]
  have hrhs : ∑ i : Fin n, (1 / (n : ℝ)) * hHerm.eigenvalues i =
      (∑ i : Fin n, hHerm.eigenvalues i) / (n : ℝ) := by
    rw [← Finset.mul_sum, one_div_mul_eq_div]
  rw [hlhs, hrhs] at hamgm
  have hpow := pow_le_pow_left₀ (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => le_of_lt (heig_pos i)) _)
    hamgm n
  have hprod_nn : 0 ≤ ∏ i : Fin n, hHerm.eigenvalues i :=
    Finset.prod_nonneg fun i _ => le_of_lt (heig_pos i)
  have hcancel : ((∏ i : Fin n, hHerm.eigenvalues i) ^ (1 / (n : ℝ))) ^ n =
      ∏ i : Fin n, hHerm.eigenvalues i := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hprod_nn, one_div_mul_cancel (ne_of_gt hn_pos),
      Real.rpow_one]
  rwa [hcancel] at hpow

/-- Origin barrier upper bound (eq. (19)): if every row has `ρ_i ≥ δ(n, m) / 4`,
then `Ψ(0) ≤ (n / 2) * log(16 m / (n δ(n, m)²))`. -/
theorem psi_zero_upper {n m : ℕ} (hn : 1 ≤ n) (K : Polytope n m)
    (hrho : ∀ i : Fin m, sepDelta n m / 4 ≤ K.rho i) :
    Matrix.trace (metricH K 0) ≤ 16 * (m : ℝ) / (sepDelta n m) ^ 2 ∧
    psi K 0 ≤ ((n : ℝ) / 2) * Real.log (16 * (m : ℝ) / ((n : ℝ) * (sepDelta n m) ^ 2)) := by
  have hm_pos : 1 ≤ m := by have := K.cube_ge; omega
  have hδ_pos : 0 < sepDelta n m := sepDelta_pos hn hm_pos
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  -- Trace bound: `tr H(0) = ∑_i ‖a_i‖₂² / ρ_i² ≤ m * 16 / δ²`
  have htr_le : Matrix.trace (metricH K 0) ≤ 16 * (m : ℝ) / (sepDelta n m) ^ 2 := by
    have htr_eq : Matrix.trace (metricH K 0) =
        ∑ i : Fin m, (∑ r : Fin n, (K.a i r) ^ 2) / (K.rho i) ^ 2 := by
      simp only [Matrix.trace, Matrix.diag, metricH, Matrix.mul_apply, Matrix.transpose_apply,
        scaledA, slack_zero]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp_rw [div_eq_mul_inv]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun r _ => by ring
    rw [htr_eq]
    have hrow : ∀ i : Fin m, (∑ r : Fin n, (K.a i r) ^ 2) / (K.rho i) ^ 2 ≤ 16 / (sepDelta n m) ^ 2 := by
      intro i
      have hl2 : ∑ r : Fin n, (K.a i r) ^ 2 ≤ 1 := by
        have hsq : ∀ s : Finset (Fin n), ∑ r ∈ s, (K.a i r) ^ 2 ≤ (∑ r ∈ s, |K.a i r|) ^ 2 := by
          intro s
          induction s using Finset.induction_on with
          | empty => simp
          | insert a s ha ih =>
            rw [Finset.sum_insert ha, Finset.sum_insert ha]
            have hnn : 0 ≤ ∑ r ∈ s, |K.a i r| := Finset.sum_nonneg fun _ _ => abs_nonneg _
            nlinarith [sq_abs (K.a i a), abs_nonneg (K.a i a)]
        calc ∑ r : Fin n, (K.a i r) ^ 2 ≤ (∑ r : Fin n, |K.a i r|) ^ 2 := hsq Finset.univ
          _ ≤ 1 ^ 2 := pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => abs_nonneg _) (K.l1_le_one i) 2
          _ = 1 := one_pow 2
      have hρ2 : (sepDelta n m / 4) ^ 2 ≤ (K.rho i) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (hrho i) 2
      calc
        (∑ r : Fin n, (K.a i r) ^ 2) / (K.rho i) ^ 2
          ≤ 1 / (K.rho i) ^ 2 := div_le_div_of_nonneg_right hl2 (sq_nonneg _)
        _ ≤ 1 / (sepDelta n m / 4) ^ 2 := div_le_div_of_nonneg_left zero_le_one (by positivity) hρ2
        _ = 16 / (sepDelta n m) ^ 2 := by field_simp [ne_of_gt hδ_pos]; ring
    calc
      ∑ i : Fin m, (∑ r : Fin n, (K.a i r) ^ 2) / (K.rho i) ^ 2
        ≤ ∑ _i : Fin m, (16 / (sepDelta n m) ^ 2) := Finset.sum_le_sum fun i _ => hrow i
      _ = (m : ℝ) * (16 / (sepDelta n m) ^ 2) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ = 16 * (m : ℝ) / (sepDelta n m) ^ 2 := by ring
  refine ⟨htr_le, ?_⟩
  have hpsi0 : psi K 0 = (1 / 2 : ℝ) * Real.log (metricH K 0).det := by
    unfold psi
    have hlog0 : ∑ i : Fin m, Real.log (slack K 0 i / K.rho i) = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [slack_zero, div_self (ne_of_gt (K.rho_pos i)), Real.log_one]
    rw [hlog0, mul_zero, sub_zero]
  rw [hpsi0]
  have hdet_le := metricH_det_le_trace_div_pow hn K
  have htr_div : Matrix.trace (metricH K 0) / (n : ℝ) ≤ 16 * (m : ℝ) / ((n : ℝ) * (sepDelta n m) ^ 2) := by
    rw [div_le_div_iff₀ hn_pos (by positivity)]
    have h1 := (le_div_iff₀ (pow_pos hδ_pos 2)).mp htr_le
    nlinarith
  have hdet_ub : (metricH K 0).det ≤ (16 * (m : ℝ) / ((n : ℝ) * (sepDelta n m) ^ 2)) ^ n := by
    have htr_nn : 0 ≤ Matrix.trace (metricH K 0) / (n : ℝ) := by
      have hHerm := metricH_isHermitian K 0
      have hPos := metricH_posDef (zero_inIntPolytope K)
      rw [hHerm.trace_eq_sum_eigenvalues]
      exact div_nonneg (Finset.sum_nonneg fun i _ => le_of_lt ((hHerm.posDef_iff_eigenvalues_pos.mp hPos) i))
        (le_of_lt hn_pos)
    exact le_trans hdet_le (pow_le_pow_left₀ htr_nn htr_div n)
  have hlog := Real.log_le_log (metricH_det_pos (zero_inIntPolytope K)) hdet_ub
  rw [Real.log_pow] at hlog
  linarith

/-! ### Theorem 16 (`thm:rounds`): Explicit `O(n log(n + 2))` Cut-Insertion Bound -/

/-- Explicit universal constant bound for Theorem 16 (`thm:rounds`):
if `n ≥ 2`, `m = 2n + k'`, and `(n/2) log 2 + k'/1024 ≤ (n/2) log(16 m / (n δ(n,m)²))`,
then `k' ≤ 120000 * n * log(n + 2)`. -/
theorem thm_rounds_bound {n k' : ℕ} (hn : 2 ≤ n)
    (hpot : ((n : ℝ) / 2) * Real.log 2 + (k' : ℝ) / 1024 ≤
      ((n : ℝ) / 2) * Real.log (16 * ((2 * n + k' : ℕ) : ℝ) / ((n : ℝ) * (sepDelta n (2 * n + k')) ^ 2))) :
    (k' : ℝ) ≤ 120000 * (n : ℝ) * Real.log ((n : ℝ) + 2) := by
  let m := 2 * n + k'
  have hm_pos : 1 ≤ m := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hδ_pos : 0 < sepDelta n m := sepDelta_pos (by omega) hm_pos
  -- Bound `16 m / (n δ^2) ≤ 2^102 * (n + 2)^30 * (3 + u')^5` where `u' = k' / n`
  let u' : ℝ := (k' : ℝ) / (n : ℝ)
  have hu'_nn : 0 ≤ u' := by positivity
  have hm_eq : (m : ℝ) = (n : ℝ) * (2 + u') := by
    dsimp only [m, u']; push_cast; field_simp [ne_of_gt hn_pos]
  have hD_le : (sepD n : ℝ) ≤ 256 * (n : ℝ) ^ 6 := by
    exact_mod_cast sepD_le hn
  have hinv_delta : 1 / sepDelta n m ≤ (2 : ℝ) ^ 49 * (n : ℝ) ^ 13 * (m : ℝ) ^ 2 := by
    unfold sepDelta eta outerB
    rw [one_div_div]
    have hD2 : (sepD n : ℝ) ^ 2 ≤ (256 * (n : ℝ) ^ 6) ^ 2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) hD_le 2
    have h1 : 32 * (n : ℝ) * (64 * (m : ℝ)) ^ 2 * (sepD n : ℝ) ^ 2 / (1 / 65536 : ℝ) ≤
        32 * (n : ℝ) * (64 * (m : ℝ)) ^ 2 * (256 * (n : ℝ) ^ 6) ^ 2 / (1 / 65536 : ℝ) := by
      gcongr
    have h2 : 32 * (n : ℝ) * (64 * (m : ℝ)) ^ 2 * (256 * (n : ℝ) ^ 6) ^ 2 / (1 / 65536 : ℝ) =
        (2 : ℝ) ^ 49 * (n : ℝ) ^ 13 * (m : ℝ) ^ 2 := by ring
    linarith
  have harg_le : 16 * (m : ℝ) / ((n : ℝ) * (sepDelta n m) ^ 2) ≤
      (2 : ℝ) ^ 102 * ((n : ℝ) + 2) ^ 30 * (3 + u') ^ 5 := by
    have hinv2 : (1 / sepDelta n m) ^ 2 ≤ ((2 : ℝ) ^ 49 * (n : ℝ) ^ 13 * (m : ℝ) ^ 2) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hinv_delta 2
    have h1 : 16 * (m : ℝ) / ((n : ℝ) * (sepDelta n m) ^ 2) =
        (16 * (m : ℝ) / (n : ℝ)) * (1 / sepDelta n m) ^ 2 := by
      field_simp [ne_of_gt hn_pos, ne_of_gt hδ_pos]
    rw [h1]
    have h2 : (16 * (m : ℝ) / (n : ℝ)) * (1 / sepDelta n m) ^ 2 ≤
        (16 * (m : ℝ) / (n : ℝ)) * ((2 : ℝ) ^ 49 * (n : ℝ) ^ 13 * (m : ℝ) ^ 2) ^ 2 :=
      mul_le_mul_of_nonneg_left hinv2 (by positivity)
    have h3 : (16 * (m : ℝ) / (n : ℝ)) * ((2 : ℝ) ^ 49 * (n : ℝ) ^ 13 * (m : ℝ) ^ 2) ^ 2 =
        (2 : ℝ) ^ 102 * (n : ℝ) ^ 30 * (2 + u') ^ 5 := by
      rw [hm_eq]; field_simp [ne_of_gt hn_pos]; ring
    have h4 : (n : ℝ) ^ 30 ≤ ((n : ℝ) + 2) ^ 30 := pow_le_pow_left₀ (by positivity) (by linarith) 30
    have h5 : (2 + u') ^ 5 ≤ (3 + u') ^ 5 := pow_le_pow_left₀ (by positivity) (by linarith) 5
    have h6 : (2 : ℝ) ^ 102 * (n : ℝ) ^ 30 * (2 + u') ^ 5 ≤
        (2 : ℝ) ^ 102 * ((n : ℝ) + 2) ^ 30 * (3 + u') ^ 5 := by gcongr
    linarith
  have hlog_le : Real.log (16 * (m : ℝ) / ((n : ℝ) * (sepDelta n m) ^ 2)) ≤
      102 * Real.log 2 + 30 * Real.log ((n : ℝ) + 2) + 5 * Real.log (3 + u') := by
    have h := Real.log_le_log (by positivity) harg_le
    rw [Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow, Real.log_pow] at h
    exact h
  have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hu'_ineq : u' ≤ 512 * (102 * Real.log 2 + 30 * Real.log ((n : ℝ) + 2) + 5 * Real.log (3 + u')) := by
    have hlog_term : 0 ≤ ((n : ℝ) / 2) * Real.log 2 := mul_nonneg (by positivity) hlog2_nn
    have h1 : (k' : ℝ) / 1024 ≤ ((n : ℝ) / 2) * Real.log (16 * (m : ℝ) / ((n : ℝ) * (sepDelta n m) ^ 2)) := by
      dsimp only [m] at hpot ⊢; linarith
    have h2 : (k' : ℝ) / 1024 ≤ ((n : ℝ) / 2) *
        (102 * Real.log 2 + 30 * Real.log ((n : ℝ) + 2) + 5 * Real.log (3 + u')) :=
      le_trans h1 (mul_le_mul_of_nonneg_left hlog_le (by positivity))
    dsimp only [u']
    rw [div_le_iff₀ hn_pos]
    linarith
  -- Linearize `2560 * log(3 + u') ≤ 2560 * log 5120 + (3 + u') / 2`
  have hlin : Real.log (3 + u') ≤ Real.log 5120 + (3 + u') / 5120 := by
    have h := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < (3 + u') / 5120)
    rw [Real.log_div (by positivity) (by norm_num)] at h
    linarith
  -- Compare `log 2` and `1` against `log(n + 2)` (since `n ≥ 2 → n + 2 ≥ 4 > e`)
  have hlog4_le : 2 * Real.log 2 ≤ Real.log ((n : ℝ) + 2) := by
    have h4 : (4 : ℝ) ≤ (n : ℝ) + 2 := by exact_mod_cast (by omega : 4 ≤ n + 2)
    have h := Real.log_le_log (by norm_num : (0 : ℝ) < 4) h4
    have hl4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; ring
    linarith
  have hone_le_logn2 : 1 ≤ Real.log ((n : ℝ) + 2) := by
    have he : Real.exp 1 < 4 := by have := Real.exp_one_lt_d9; linarith
    have h4 : (4 : ℝ) ≤ (n : ℝ) + 2 := by exact_mod_cast (by omega : 4 ≤ n + 2)
    have h := Real.log_le_log (Real.exp_pos 1) (le_trans (le_of_lt he) h4)
    rwa [Real.log_exp] at h
  have hlog5120 : Real.log 5120 ≤ 13 * Real.log 2 := by
    have h := Real.log_le_log (by norm_num : (0 : ℝ) < 5120) (by norm_num : (5120 : ℝ) ≤ (2 : ℝ) ^ 13)
    rwa [Real.log_pow] at h
  have hu'_final : u' ≤ 120000 * Real.log ((n : ℝ) + 2) := by
    linarith
  have := (div_le_iff₀ hn_pos).mp hu'_final
  linarith

/-! ### Proposition 17 (`prop:decode`): Terminal Birkhoff Decoder Exactness & Complexity -/

/-- Exactness of the terminal Birkhoff decoder on a block function `F` with `S = 0`
(Proposition 17, block level). -/
theorem prop_decode_block_exact {k : ℕ} (hk : 1 ≤ k) {F : Finset (Fin k) → ℝ}
    (hF : IsSubmodular F) (hS : totalPrefixExcess F = 0) :
    let Z : Set (Finset (Fin k)) := {X | endpointLowered F X = 0}
    let D : Fin k → Finset (Fin k) := fun i =>
      (Finset.univ.filter (fun X : Finset (Fin k) => endpointLowered F X = 0 ∧ i ∈ X)).inf id
    IsRingFamily Z ∧
    (∀ i : Fin k, D i ∈ Z ∧ i ∈ D i ∧ D i ⊆ stdPrefix k (i.val + 1)) ∧
    (∀ i : Fin k, terminalDecodeBlocks F i = D i) ∧
    (∀ X : Finset (Fin k), X ∈ Z ↔ ∀ i ∈ X, D i ⊆ X) ∧
    (∀ X : Finset (Fin k), IsMinimizer F X ↔
      X ∈ Z ∧ (chainMin F < F ∅ → ⟨0, hk⟩ ∈ X) ∧
      (chainMin F < F Finset.univ → ⟨k - 1, by omega⟩ ∉ X)) := by
  classical
  intro Z D
  have hzero := zero_excess_certifies_optimal hF hS
  have hh_sub : IsSubmodular (endpointLowered F) := (lem_greedy hF).1
  have hh_nn : ∀ X, 0 ≤ endpointLowered F X := hzero.2.1
  have hZ_ring : IsRingFamily Z := by
    intro A hA B hB
    have hsm := hh_sub A B
    have hu := hh_nn (A ∪ B)
    have hi := hh_nn (A ∩ B)
    simp only [Z, Set.mem_ofPred_eq] at hA hB ⊢
    constructor <;> linarith
  have hZ_pref : ∀ j ≤ k, stdPrefix k j ∈ Z := fun j hj => hzero.1 j hj
  have hZ_empty : (∅ : Finset (Fin k)) ∈ Z := by simp [Z, endpointLowered]
  have hZ_univ : (Finset.univ : Finset (Fin k)) ∈ Z := by simp [Z, endpointLowered]
  -- Properties of the minimal zero set `D i`
  have hD_props : ∀ i : Fin k,
      D i ∈ Z ∧ i ∈ D i ∧ D i ⊆ stdPrefix k (i.val + 1) ∧
      ∀ X : Finset (Fin k), X ∈ Z → i ∈ X → D i ⊆ X := by
    intro i
    let fam := Finset.univ.filter (fun X : Finset (Fin k) => endpointLowered F X = 0 ∧ i ∈ X)
    have hPi_mem : stdPrefix k (i.val + 1) ∈ fam := by
      simp only [fam, Finset.mem_filter, Finset.mem_univ, true_and, stdPrefix]
      exact ⟨hZ_pref (i.val + 1) i.isLt, by omega⟩
    have hfam_ne : fam.Nonempty := ⟨stdPrefix k (i.val + 1), hPi_mem⟩
    have hinf_in : ∀ (s : Finset (Finset (Fin k))), s.Nonempty → (∀ X ∈ s, X ∈ Z ∧ i ∈ X) →
        s.inf id ∈ Z ∧ i ∈ s.inf id := by
      intro s
      induction s using Finset.induction_on with
      | empty => intro hne; simp at hne
      | insert a s ha ih =>
        intro _ hall
        by_cases hs : s = ∅
        · subst hs
          simpa using hall a (Finset.mem_insert_self a ∅)
        · have hsne : s.Nonempty := Finset.nonempty_iff_ne_empty.mpr hs
          have ha' := hall a (Finset.mem_insert_self a s)
          have hs' := ih hsne fun X hX => hall X (Finset.mem_insert_of_mem hX)
          rw [Finset.inf_insert]
          exact ⟨(hZ_ring a ha'.1 (s.inf id) hs'.1).2, Finset.mem_inter.mpr ⟨ha'.2, hs'.2⟩⟩
    have hD_in := hinf_in fam hfam_ne (fun X hX => (Finset.mem_filter.mp hX).2)
    have hD_le : ∀ X : Finset (Fin k), X ∈ Z → i ∈ X → D i ⊆ X := by
      intro X hXZ hiX
      have hXmem : X ∈ fam := Finset.mem_filter.mpr ⟨Finset.mem_univ X, hXZ, hiX⟩
      exact Finset.inf_le (f := id) hXmem
    exact ⟨hD_in.1, hD_in.2, hD_le _ (hZ_pref (i.val + 1) i.isLt) (by simp [stdPrefix]), hD_le⟩
  -- Downward induction on `s = 0, ..., k - 1`:
  -- `decodeFrom F (chainMin F) s i = D i ∩ {r | k - 1 - s ≤ r.val}` for all `i` with `k - 1 - s ≤ i.val`!
  have hdec_ind : ∀ s : ℕ, s ≤ k - 1 → ∀ i : Fin k, k - 1 - s ≤ i.val →
      decodeFrom F (chainMin F) s i =
        (D i).filter (fun r : Fin k => k - 1 - s ≤ r.val) := by
    intro s
    induction s with
    | zero =>
      intro _ i hi
      have hival : i.val = k - 1 := by omega
      ext r
      simp only [decodeFrom, Finset.mem_singleton, Finset.mem_filter]
      constructor
      · rintro rfl
        exact ⟨(hD_props r).2.1, by omega⟩
      · rintro ⟨hrD, hrge⟩
        have hrsub := (hD_props i).2.2.1 hrD
        simp only [stdPrefix, Finset.mem_filter, Finset.mem_univ, true_and] at hrsub
        exact Fin.ext (by omega)
    | succ s ih =>
      intro hs i hi
      have hlt : k - 1 > s := by omega
      let j : Fin k := ⟨k - 2 - s, by omega⟩
      have hjval : j.val = k - 2 - s := rfl
      have hstep_eq : decodeFrom F (chainMin F) (s + 1) i =
          decodeStepR F (chainMin F) j (decodeFrom F (chainMin F) s) i := by
        simp [decodeFrom, hlt, j]
      rw [hstep_eq]
      unfold decodeStepR
      by_cases hij : j.val < i.val
      · simp only [hij, ↓reduceIte]
        have hprev : decodeFrom F (chainMin F) s i =
            (D i).filter (fun r : Fin k => k - 1 - s ≤ r.val) := ih (by omega) i (by omega)
        let Q := stdPrefix k j.val ∪ decodeFrom F (chainMin F) s i
        -- Q is proper and nonempty: `i ∈ Q` and `j ∉ Q`
        have hiQ : i ∈ Q := Finset.mem_union_right _ (by
          rw [hprev]; exact Finset.mem_filter.mpr ⟨(hD_props i).2.1, by omega⟩)
        have hjnotQ : j ∉ Q := by
          simp only [Q, Finset.mem_union, hprev, stdPrefix, Finset.mem_filter, Finset.mem_univ,
            true_and, not_or, not_and]
          exact ⟨by omega, fun _ => by omega⟩
        have hQne0 : Q ≠ ∅ := fun h => Finset.notMem_empty i (h ▸ hiQ)
        have hQneU : Q ≠ Finset.univ := fun h => hjnotQ (h ▸ Finset.mem_univ j)
        have hhQ : endpointLowered F Q = F Q - chainMin F := by
          simp [endpointLowered, hQne0, hQneU]
        -- Equivalence: `chainMin F < F Q ↔ j ∈ D i`
        have hiff_j : chainMin F < F Q ↔ j ∈ D i := by
          constructor
          · intro hgt
            by_contra hjnotD
            -- Then `D i ⊆ Q`, so `Q = stdPrefix k j.val ∪ D i ∈ Z`, forcing `F Q = chainMin F`!
            have hDsubQ : D i ⊆ Q := by
              intro r hr
              have hlt_i := (hD_props i).2.2.1 hr
              simp only [stdPrefix, Finset.mem_filter, Finset.mem_univ, true_and] at hlt_i
              by_cases hrj : r.val < j.val
              · exact Finset.mem_union_left _ (by
                  simp only [stdPrefix, Finset.mem_filter, Finset.mem_univ, true_and]; exact hrj)
              · have hrne : r.val ≠ j.val := fun heq => hjnotD (Fin.ext heq ▸ hr)
                exact Finset.mem_union_right _ (by rw [hprev]; exact Finset.mem_filter.mpr ⟨hr, by omega⟩)
            have hQeq : Q = stdPrefix k j.val ∪ D i := by
              apply Finset.Subset.antisymm
              · apply Finset.union_subset Finset.subset_union_left
                rw [hprev]; exact (Finset.filter_subset _ _).trans Finset.subset_union_right
              · exact Finset.union_subset Finset.subset_union_left hDsubQ
            have hQZ : Q ∈ Z := hQeq ▸ (hZ_ring _ (hZ_pref j.val (le_of_lt j.isLt)) _ (hD_props i).1).1
            simp only [Z, Set.mem_ofPred_eq, hhQ] at hQZ
            linarith
          · intro hjD
            by_contra hle
            push Not at hle
            have hQZ : Q ∈ Z := by
              simp only [Z, Set.mem_ofPred_eq, hhQ]
              linarith [hzero.2.2.1 Q]
            have hsub := (hD_props i).2.2.2 Q hQZ hiQ
            exact hjnotQ (hsub hjD)
        change (if chainMin F < F Q then insert j (decodeFrom F (chainMin F) s i)
          else decodeFrom F (chainMin F) s i) = _
        by_cases hjD : j ∈ D i
        · have hgt : chainMin F < F Q := hiff_j.mpr hjD
          simp only [hgt, ↓reduceIte, hprev]
          ext r
          simp only [Finset.mem_insert, Finset.mem_filter]
          constructor
          · rintro (rfl | ⟨hrD, hrge⟩)
            · exact ⟨hjD, by omega⟩
            · exact ⟨hrD, by omega⟩
          · rintro ⟨hrD, hrge⟩
            by_cases hrj : r = j
            · exact Or.inl hrj
            · right; refine ⟨hrD, ?_⟩
              have hne : r.val ≠ j.val := fun h => hrj (Fin.ext h)
              omega
        · have hng : ¬ (chainMin F < F Q) := fun h => hjD (hiff_j.mp h)
          simp only [hng, ↓reduceIte, hprev]
          ext r
          simp only [Finset.mem_filter]
          constructor
          · rintro ⟨hrD, hrge⟩; exact ⟨hrD, by omega⟩
          · rintro ⟨hrD, hrge⟩
            refine ⟨hrD, ?_⟩
            have hne : r.val ≠ j.val := fun h => hjD (Fin.ext h ▸ hrD)
            omega
      · -- Here `i = j`, so `decodeFrom F c (s + 1) i = {i}` since `i` hasn't been touched yet!
        simp only [hij, ↓reduceIte]
        have hi_eq : i.val = k - 2 - s := by dsimp [j] at hij; omega
        -- `decodeFrom F c s i = {i}` for any `i` with `i.val ≤ k - 2 - s`
        have huntouched : ∀ t : ℕ, t ≤ k - 1 → ∀ u : Fin k, u.val ≤ k - 1 - t →
            decodeFrom F (chainMin F) t u = {u} := by
          intro t
          induction t with
          | zero => intro _ u _; rfl
          | succ t iht =>
            intro ht u hu
            have hgt : k - 1 > t := by omega
            simp only [decodeFrom, hgt, ↓reduceDIte, decodeStepR]
            have hnot : ¬ (k - 2 - t < u.val) := by omega
            simp only [hnot, ↓reduceIte]
            exact iht (by omega) u (by omega)
        rw [huntouched s (by omega) i (by omega)]
        ext r
        simp only [Finset.mem_singleton, Finset.mem_filter]
        constructor
        · rintro rfl; exact ⟨(hD_props r).2.1, by omega⟩
        · rintro ⟨hrD, hrge⟩
          have hrsub := (hD_props i).2.2.1 hrD
          simp only [stdPrefix, Finset.mem_filter, Finset.mem_univ, true_and] at hrsub
          exact Fin.ext (by omega)
  have hdec_final : ∀ i : Fin k, terminalDecodeBlocks F i = D i := by
    intro i
    unfold terminalDecodeBlocks
    have h := hdec_ind (k - 1) (le_refl _) i (by omega)
    simpa [Nat.sub_self] using h
  -- Birkhoff representation of `Z`
  have hZ_birk : ∀ X : Finset (Fin k), X ∈ Z ↔ ∀ i ∈ X, D i ⊆ X := by
    intro X
    constructor
    · intro hXZ i hiX
      exact (hD_props i).2.2.2 X hXZ hiX
    · intro hclosed
      have hXeq : X = X.biUnion D := by
        ext r
        simp only [Finset.mem_biUnion]
        exact ⟨fun hr => ⟨r, hr, (hD_props r).2.1⟩, fun ⟨i, hi, hr⟩ => hclosed i hi hr⟩
      rw [hXeq]
      clear hXeq hclosed
      induction X using Finset.induction_on with
      | empty => simpa using hZ_empty
      | insert a s ha ih =>
        rw [Finset.biUnion_insert]
        exact (hZ_ring (D a) (hD_props a).1 (s.biUnion D) ih).1
  -- Endpoint restoration: passing from `Z` to true minimizers `{X | F X = chainMin F}`
  have hmin_iff : ∀ X : Finset (Fin k), IsMinimizer F X ↔
      X ∈ Z ∧ (chainMin F < F ∅ → ⟨0, hk⟩ ∈ X) ∧
      (chainMin F < F Finset.univ → ⟨k - 1, by omega⟩ ∉ X) := by
    intro X
    rw [isMinimizer_iff_eq_minVal, ← hzero.2.2.2]
    constructor
    · intro hFX
      have hXZ : X ∈ Z := by
        simp only [Z, Set.mem_ofPred_eq, endpointLowered]
        split_ifs
        · rfl
        · linarith
      refine ⟨hXZ, ?_, ?_⟩
      · intro h0gt
        by_contra h0not
        have hXne0 : X ≠ ∅ := fun h => by rw [h] at hFX; linarith
        have hXneU : X ≠ Finset.univ := fun h => h0not (h ▸ Finset.mem_univ _)
        have hk2 : 2 ≤ k := by
          by_contra hklt
          have h1 : k = 1 := by omega
          have hmem : ∀ r : Fin k, r = ⟨0, hk⟩ := fun r => Fin.ext (by omega)
          have : X = ∅ := by
            ext r; simp only [Finset.notMem_empty, iff_false]; rw [hmem r]; exact h0not
          exact hXne0 this
        have hP1_ne0 : stdPrefix k 1 ≠ ∅ := by
          intro h; have : (⟨0, hk⟩ : Fin k) ∈ stdPrefix k 1 := by simp [stdPrefix]
          rw [h] at this; exact Finset.notMem_empty _ this
        have hP1_neU : stdPrefix k 1 ≠ Finset.univ := by
          intro h; have : (⟨1, by omega⟩ : Fin k) ∈ stdPrefix k 1 := by rw [h]; exact Finset.mem_univ _
          simp [stdPrefix] at this
        have hFP1 : F (stdPrefix k 1) = chainMin F := by
          have hz1 := hZ_pref 1 (by omega)
          simp only [Z, Set.mem_ofPred_eq, endpointLowered, hP1_ne0, hP1_neU, or_self, ↓reduceIte] at hz1
          linarith
        have hinter : X ∩ stdPrefix k 1 = ∅ := by
          ext r
          simp only [Finset.mem_inter, stdPrefix, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.notMem_empty, iff_false, not_and]
          intro hrX hr1
          have hr0 : r = ⟨0, hk⟩ := Fin.ext (by show r.val = 0; omega)
          exact h0not (hr0 ▸ hrX)
        have hsm := hF X (stdPrefix k 1)
        rw [hinter, hFX, hFP1] at hsm
        linarith [hzero.2.2.1 (X ∪ stdPrefix k 1)]
      · intro hUgt
        by_contra hk1in
        have hXneU : X ≠ Finset.univ := fun h => by rw [h] at hFX; linarith
        have hXne0 : X ≠ ∅ := fun h => Finset.notMem_empty _ (h ▸ hk1in)
        have hk2 : 2 ≤ k := by
          by_contra hklt
          have h1 : k = 1 := by omega
          have : X = Finset.univ := by
            ext r; simp only [Finset.mem_univ, iff_true]
            have hr : r = ⟨k - 1, by omega⟩ := Fin.ext (by omega)
            exact hr ▸ hk1in
          exact hXneU this
        have hPk1_ne0 : stdPrefix k (k - 1) ≠ ∅ := by
          intro h; have : (⟨0, hk⟩ : Fin k) ∈ stdPrefix k (k - 1) := by simp [stdPrefix]; omega
          rw [h] at this; exact Finset.notMem_empty _ this
        have hPk1_neU : stdPrefix k (k - 1) ≠ Finset.univ := by
          intro h; have : (⟨k - 1, by omega⟩ : Fin k) ∈ stdPrefix k (k - 1) := by rw [h]; exact Finset.mem_univ _
          simp [stdPrefix] at this
        have hFPk1 : F (stdPrefix k (k - 1)) = chainMin F := by
          have hz1 := hZ_pref (k - 1) (by omega)
          simp only [Z, Set.mem_ofPred_eq, endpointLowered, hPk1_ne0, hPk1_neU, or_self, ↓reduceIte] at hz1
          linarith
        have hun : X ∪ stdPrefix k (k - 1) = Finset.univ := by
          ext r
          simp only [Finset.mem_union, stdPrefix, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
          by_cases hr : r.val < k - 1
          · exact Or.inr hr
          · left; have heq : r = ⟨k - 1, by omega⟩ := Fin.ext (by show r.val = k - 1; omega); exact heq ▸ hk1in
        have hsm := hF X (stdPrefix k (k - 1))
        rw [hun, hFX, hFPk1] at hsm
        linarith [hzero.2.2.1 (X ∩ stdPrefix k (k - 1))]
    · rintro ⟨hXZ, h0, hU⟩
      by_cases hX0 : X = ∅
      · subst hX0
        have hng : ¬ (chainMin F < F ∅) := fun hgt => Finset.notMem_empty _ (h0 hgt)
        linarith [hzero.2.2.1 ∅]
      · by_cases hXU : X = Finset.univ
        · subst hXU
          have hng : ¬ (chainMin F < F Finset.univ) := fun hgt => hU hgt (Finset.mem_univ _)
          linarith [hzero.2.2.1 Finset.univ]
        · simp only [Z, Set.mem_ofPred_eq, endpointLowered, hX0, hXU, or_self, ↓reduceIte] at hXZ
          linarith
  exact ⟨hZ_ring, fun i => ⟨(hD_props i).1, (hD_props i).2.1, (hD_props i).2.2.1⟩,
    hdec_final, hZ_birk, hmin_iff⟩

/-- Helper: `findBlock P u` returns the unique block `r` containing `u`. -/
lemma findBlock_eq_some {n k : ℕ} (P : BlockPartition n k) (u : Fin n) (r : Fin k)
    (hu : u ∈ P.block r) : findBlock P u = some r := by
  unfold findBlock
  cases h : (List.finRange k).find? (fun x => decide (u ∈ P.block x)) with
  | none =>
    exfalso
    have hfalse := List.find?_eq_none.mp h r (List.mem_finRange r)
    simp [hu] at hfalse
  | some r' =>
    congr 1
    have hdec := List.find?_some h
    have hmem : u ∈ P.block r' := of_decide_eq_true hdec
    by_contra hne
    exact Finset.disjoint_left.mp (P.disjoint r' r hne) hmem hu

/-! ### Genuine Coupled Parallel Oracle Semantics & Decoder Exactness (P0-1 & P0-2) -/

/-- Oracle-coupling congruence: if two oracles `f₁, f₂` agree on every subset actually queried
during the execution `alg.run f₁`, then `alg.run f₁ = alg.run f₂` (same output AND same trace). -/
theorem parallelOracleAlg_run_congr {n : ℕ} {α : Type} (alg : ParallelOracleAlg n α)
    (f₁ f₂ : Finset (Fin n) → ℝ)
    (hagree : ∀ b ∈ (alg.run f₁).2.batches, ∀ S ∈ b, f₁ S = f₂ S) :
    alg.run f₁ = alg.run f₂ := by
  induction alg with
  | done out => rfl
  | query batch next ih =>
    simp only [ParallelOracleAlg.run] at hagree ⊢
    have hmap : batch.map f₁ = batch.map f₂ :=
      List.map_congr_left fun S hS => hagree batch (List.mem_cons_self ..) S hS
    rw [hmap]
    have hrest : (next (batch.map f₂)).run f₁ = (next (batch.map f₂)).run f₂ := by
      rw [← hmap]
      exact ih (batch.map f₁) (fun b hb S hS => hagree b (List.mem_cons_of_mem _ hb) S hS)
    rw [hrest]

lemma parallelOracleAlg_run_map {n : ℕ} {α β : Type} (g : α → β)
    (alg : ParallelOracleAlg n α) (f : Finset (Fin n) → ℝ) :
    (alg.map g).run f = (g (alg.run f).1, (alg.run f).2) := by
  induction alg with
  | done out => rfl
  | query batch next ih =>
    simp only [ParallelOracleAlg.map, ParallelOracleAlg.run, ih]

private lemma list_range_filter_gt (m j : ℕ) :
    (List.range m).filter (fun a => decide (j < a)) =
      (List.range (m - (j + 1))).map (fun t => j + 1 + t) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.filter_append, ih]
    by_cases hjm : j < m
    · have hsub : m + 1 - (j + 1) = (m - (j + 1)) + 1 := by omega
      rw [hsub, List.range_succ, List.map_append, List.map_singleton]
      simp only [List.filter_cons, hjm, decide_true, List.filter_nil]
      congr 1
      have : j + 1 + (m - (j + 1)) = m := by omega
      simp [this]
    · have hsub1 : m + 1 - (j + 1) = 0 := by omega
      have hsub0 : m - (j + 1) = 0 := by omega
      rw [hsub1, hsub0]
      simp [hjm]

private lemma list_map_val_finRange (k : ℕ) :
    (List.finRange k).map Fin.val = List.range k := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp

private lemma list_range_succ_cons (m : ℕ) :
    List.range (m + 1) = 0 :: (List.range m).map (· + 1) := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    cases i with
    | zero => simp
    | succ j => simp

private lemma activeFin_map_val {k : ℕ} (j : Fin k) :
    ((List.finRange k).filter (fun i => decide (j.val < i.val))).map Fin.val =
      (List.range (k - 1 - j.val)).map (fun t => j.val + 1 + t) := by
  have h1 : ∀ ls : List (Fin k),
      (ls.filter (fun i => decide (j.val < i.val))).map Fin.val =
        (ls.map Fin.val).filter (fun a => decide (j.val < a)) := by
    intro ls
    induction ls with
    | nil => rfl
    | cons a tl ih =>
      simp only [List.filter_cons, List.map_cons]
      by_cases h : j.val < a.val
      · simp only [h, decide_true, ↓reduceIte, List.map_cons, ih]
      · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte, ih]
  rw [h1 (List.finRange k), list_map_val_finRange, list_range_filter_gt]
  congr 2; omega

private lemma decoderBatch_length {n k : ℕ} (P : BlockPartition n k) (j : Fin k)
    (R : Fin k → Finset (Fin k)) :
    (decoderBatch P j R).length = k - 1 - j.val := by
  unfold decoderBatch
  have hlen := congrArg List.length (activeFin_map_val j)
  simp only [List.length_map, List.length_range] at hlen ⊢
  exact hlen

private lemma decodeUpdateFromReplies_eq_decodeStepR {n k : ℕ} (P : BlockPartition n k)
    (f : Finset (Fin n) → ℝ) (c : ℝ) (j : Fin k) (R : Fin k → Finset (Fin k)) :
    decodeUpdateFromReplies c j R ((decoderBatch P j R).map f) =
      decodeStepR (blockFn P f) c j R := by
  funext i
  unfold decodeUpdateFromReplies decodeStepR
  by_cases hij : j.val < i.val
  · simp only [hij, ↓reduceIte]
    let act := (List.finRange k).filter (fun r => decide (j.val < r.val))
    let pos := i.val - (j.val + 1)
    have hact_len : act.length = k - 1 - j.val := by
      have hlen := congrArg List.length (activeFin_map_val j)
      simpa [act] using hlen
    have hpos_lt : pos < act.length := by rw [hact_len]; omega
    have hact_get : act[pos]'hpos_lt = i := by
      have hval : (act.map Fin.val)[pos]? =
          ((List.range (k - 1 - j.val)).map (fun t => j.val + 1 + t))[pos]? :=
        congrArg (fun l => l[pos]?) (activeFin_map_val j)
      have hpos_lt2 : pos < (List.range (k - 1 - j.val)).length := by simp; omega
      rw [List.getElem?_map, List.getElem?_map, List.getElem?_eq_getElem hpos_lt,
        List.getElem?_eq_getElem hpos_lt2, List.getElem_range] at hval
      simp only [Option.map_some, Option.some.injEq] at hval
      have hpos_def : pos = i.val - (j.val + 1) := rfl
      exact Fin.ext (by omega)
    have hbatch_eq : (decoderBatch P j R).map f =
        act.map (fun r => f (expandBlocks P (stdPrefix k j.val ∪ R r))) := by
      simp [decoderBatch, act, List.map_map, Function.comp_def]
    rw [hbatch_eq, List.getElem?_map, List.getElem?_eq_getElem hpos_lt, hact_get]
    simp only [Option.map_some, Option.getD_some, blockFn]
    rfl
  · simp only [hij, ↓reduceIte]

/-- Exact coupled execution of `decodeAlgLoop`: outputs `terminalBirkhoffRep` and records the
exact sequence of `rem` batches with strictly increasing widths `(k - rem), ..., (k - 1)`! -/
private lemma decodeAlgLoop_run_exact {n k : ℕ} (hk : 1 ≤ k) (P : BlockPartition n k)
    (f : Finset (Fin n) → ℝ) :
    ∀ (rem : ℕ), rem ≤ k - 1 →
      let F := blockFn P f
      let c := chainMin F
      let res := (decodeAlgLoop hk P c (F ∅) (F Finset.univ) rem (decodeFrom F c (k - 1 - rem))).run f
      res.1 = terminalBirkhoffRep hk P F ∧
      res.2.batches.map List.length =
        (List.range rem).map (fun t => k - rem + t) := by
  intro rem
  induction rem with
  | zero =>
    intro _
    simp only [decodeAlgLoop, ParallelOracleAlg.run, Nat.sub_zero, List.map_nil, List.range_zero,
      and_true]
    rfl
  | succ rem ih =>
    intro hrem
    have hlt_k : rem < k := by omega
    let F := blockFn P f
    let c := chainMin F
    let j : Fin k := ⟨rem, hlt_k⟩
    let R := decodeFrom F c (k - 1 - (rem + 1))
    have hupd : decodeUpdateFromReplies c j R ((decoderBatch P j R).map f) =
        decodeFrom F c (k - 1 - rem) := by
      rw [decodeUpdateFromReplies_eq_decodeStepR P f c j R]
      have hs_eq : k - 1 - rem = (k - 1 - (rem + 1)) + 1 := by omega
      rw [hs_eq]
      unfold decodeFrom
      have hgt : k - 1 > k - 1 - (rem + 1) := by omega
      simp only [hgt, ↓reduceDIte]
      have hj_eq : (⟨k - 2 - (k - 1 - (rem + 1)), by omega⟩ : Fin k) = j :=
        Fin.ext (by dsimp [j]; omega)
      rw [hj_eq]
    have hih := ih (by omega)
    dsimp only at hih ⊢
    unfold decodeAlgLoop
    simp only [hlt_k, ↓reduceDIte, ParallelOracleAlg.run]
    change (let res := (decodeAlgLoop hk P c (F ∅) (F Finset.univ) rem
        (decodeUpdateFromReplies c j R ((decoderBatch P j R).map f))).run f
      res.1 = terminalBirkhoffRep hk P F ∧
      (decoderBatch P j R).length :: res.2.batches.map List.length =
        (List.range (rem + 1)).map (fun t => k - (rem + 1) + t))
    rw [hupd]
    refine ⟨hih.1, ?_⟩
    rw [decoderBatch_length P j R, hih.2, list_range_succ_cons, List.map_cons]
    congr 1
    · dsimp [j]; omega
    · rw [List.map_map]
      refine List.map_congr_left fun t _ => ?_
      dsimp only [Function.comp_apply]
      omega

private lemma foldl_max_list_range_succ (m : ℕ) :
    ((List.range m).map (fun s => s + 1)).foldl max 0 = m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, List.foldl_append, ih]
    simp

private lemma foldl_add_list_range_succ (m : ℕ) :
    ((List.range m).map (fun s => s + 1)).foldl (· + ·) 0 = (m + 1) * m / 2 := by
  have hsum : ∀ (ls : List ℕ) (acc : ℕ), ls.foldl (· + ·) acc = acc + ls.sum := by
    intro ls
    induction ls with
    | nil => intro acc; simp
    | cons a tl ih => intro acc; simp only [List.foldl_cons, List.sum_cons, ih]; omega
  rw [hsum, zero_add]
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton,
      List.sum_singleton, ih]
    have heven : 2 ∣ (m + 1) * m := by
      rcases Nat.even_or_odd m with ⟨r, rfl⟩ | ⟨r, rfl⟩
      · exact ⟨(r + r + 1) * r, by ring⟩
      · exact ⟨(r + 1) * (2 * r + 1), by ring⟩
    have hdiv : (m + 1) * m / 2 + (m + 1) = ((m + 1) * m + 2 * (m + 1)) / 2 := by omega
    rw [hdiv]; congr 1; ring

private lemma trace_maxWidth_eq_foldl_map {n : ℕ} (tr : ParallelOracleTrace n) :
    tr.maxWidth = (tr.batches.map List.length).foldl max 0 := by
  unfold ParallelOracleTrace.maxWidth
  have h : ∀ (ls : List (List (Finset (Fin n)))) (acc : ℕ),
      ls.foldl (fun a b => max a b.length) acc = (ls.map List.length).foldl max acc := by
    intro ls
    induction ls with
    | nil => intro acc; rfl
    | cons x xs ih => intro acc; simp only [List.foldl_cons, List.map_cons]; exact ih _
  exact h tr.batches 0

private lemma trace_totalQueries_eq_foldl_map {n : ℕ} (tr : ParallelOracleTrace n) :
    tr.totalQueries = (tr.batches.map List.length).foldl (· + ·) 0 := by
  unfold ParallelOracleTrace.totalQueries
  have h : ∀ (ls : List (List (Finset (Fin n)))) (acc : ℕ),
      ls.foldl (fun a b => a + b.length) acc = (ls.map List.length).foldl (· + ·) acc := by
    intro ls
    induction ls with
    | nil => intro acc; rfl
    | cons x xs ih => intro acc; simp only [List.foldl_cons, List.map_cons]; exact ih _
  exact h tr.batches 0

/-- Proposition 17 (`prop:decode`): Full ground-set exactness and genuine coupled parallel
execution of `terminalDecodeAlg` (outputting `(L, U, Req)` in `k - 1` rounds with exact
increasing batch widths `1, 2, ..., k - 1`, `maxWidth = k - 1`, `totalQueries = k(k-1)/2`). -/
theorem prop_decode {n k : ℕ} (hk : 1 ≤ k) (P : BlockPartition n k)
    {f : Finset (Fin n) → ℝ} (hf : IsSubmodular f)
    (hconst : ∀ S : Finset (Fin n), IsMinimizer f S → ConstOnBlocks P S)
    (hS : totalPrefixExcess (blockFn P f) = 0) :
    let F := blockFn P f
    let res := (terminalDecodeAlg hk P (chainMin F) (F ∅) (F Finset.univ)).run f
    res.1 = terminalBirkhoffRep hk P F ∧
    (∀ S : Finset (Fin n), IsMinimizer f S ↔ SatisfiesBirkhoff res.1 S) ∧
    res.2.rounds = k - 1 ∧
    res.2.batches.map List.length = (List.range (k - 1)).map (fun s => s + 1) ∧
    res.2.maxWidth = k - 1 ∧
    res.2.totalQueries = k * (k - 1) / 2 := by
  intro F res
  have hrun := decodeAlgLoop_run_exact hk P f (k - 1) (le_refl _)
  have hsub0 : k - 1 - (k - 1) = 0 := Nat.sub_self _
  have hres1 : res.1 = terminalBirkhoffRep hk P F := by
    simpa [res, terminalDecodeAlg, hsub0, decodeFrom] using hrun.1
  have hwidths : res.2.batches.map List.length = (List.range (k - 1)).map (fun s => s + 1) := by
    have hw := hrun.2
    simp only [hsub0, decodeFrom] at hw
    dsimp only [res, terminalDecodeAlg, F]
    rw [hw]
    refine List.map_congr_left fun s _ => by omega
  have hF : IsSubmodular F := blockFn_submodular P hf
  have hblk := prop_decode_block_exact hk hF hS
  have hbij := blockFn_minimizers_bijection P hconst
  have hbirk : ∀ S : Finset (Fin n), IsMinimizer f S ↔ SatisfiesBirkhoff (terminalBirkhoffRep hk P F) S := by
    intro S
    let B := terminalBirkhoffRep hk P F
    constructor
    · intro hSmin
      rcases hbij.2.2 S hSmin with ⟨X, ⟨hXmin, hXeq⟩, _⟩
      rcases (hblk.2.2.2.2 X).mp hXmin with ⟨hXZ, h0, hU⟩
      refine ⟨?_, ?_, ?_⟩
      · dsimp only [B, terminalBirkhoffRep]
        split_ifs with hgt
        · rw [← hXeq]; exact Finset.subset_biUnion_of_mem P.block (h0 hgt)
        · exact Finset.empty_subset S
      · dsimp only [B, terminalBirkhoffRep]
        split_ifs with hgt
        · intro u hu
          rw [Finset.mem_sdiff]
          refine ⟨Finset.mem_univ u, fun hmem => ?_⟩
          rw [← hXeq] at hu
          rcases Finset.mem_biUnion.mp hu with ⟨r, hrX, hur⟩
          have hr_eq : r = ⟨k - 1, by omega⟩ := by
            by_contra hne
            exact Finset.disjoint_left.mp (P.disjoint r ⟨k - 1, by omega⟩ hne) hur hmem
          exact hU hgt (hr_eq ▸ hrX)
        · exact Finset.subset_univ S
      · intro u hu
        rw [← hXeq] at hu ⊢
        rcases Finset.mem_biUnion.mp hu with ⟨r, hrX, hur⟩
        dsimp only [B, terminalBirkhoffRep]
        rw [findBlock_eq_some P u r hur]
        dsimp only
        rw [show terminalDecodeBlocks (blockFn P f) r = _ from hblk.2.2.1 r]
        have hDsub : _ ⊆ X := (hblk.2.2.2.1 X).mp hXZ r hrX
        exact Finset.biUnion_subset_biUnion_of_subset_left P.block hDsub
    · intro hB
      rcases hB with ⟨hL, hU, hReq⟩
      let X : Finset (Fin k) := Finset.univ.filter (fun r : Fin k => P.rep r ∈ S)
      have hS_eq : S = expandBlocks P X := by
        ext u
        simp only [expandBlocks, X, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro hu
          rcases P.cover u with ⟨r, hur⟩
          have hreq_u := hReq u hu
          dsimp only [B, terminalBirkhoffRep] at hreq_u
          rw [findBlock_eq_some P u r hur] at hreq_u
          dsimp only at hreq_u
          rw [show terminalDecodeBlocks (blockFn P f) r = _ from hblk.2.2.1 r] at hreq_u
          have hrinD : r ∈ _ := (hblk.2.1 r).2.1
          have hrep_in : P.rep r ∈ expandBlocks P _ :=
            Finset.mem_biUnion.mpr ⟨r, hrinD, P.rep_mem r⟩
          exact ⟨r, hreq_u hrep_in, hur⟩
        · rintro ⟨r, hrep, hur⟩
          have hreq_rep := hReq (P.rep r) hrep
          dsimp only [B, terminalBirkhoffRep] at hreq_rep
          rw [findBlock_eq_some P (P.rep r) r (P.rep_mem r)] at hreq_rep
          dsimp only at hreq_rep
          rw [show terminalDecodeBlocks (blockFn P f) r = _ from hblk.2.2.1 r] at hreq_rep
          have hrinD : r ∈ _ := (hblk.2.1 r).2.1
          exact hreq_rep (Finset.mem_biUnion.mpr ⟨r, hrinD, hur⟩)
      rw [hS_eq]
      rw [← hbij.2.1 X, hblk.2.2.2.2 X]
      refine ⟨?_, ?_, ?_⟩
      · rw [hblk.2.2.2.1 X]
        intro r hrX
        have hrep : P.rep r ∈ S := (Finset.mem_filter.mp hrX).2
        have hreq_rep := hReq (P.rep r) hrep
        dsimp only [B, terminalBirkhoffRep] at hreq_rep
        rw [findBlock_eq_some P (P.rep r) r (P.rep_mem r)] at hreq_rep
        dsimp only at hreq_rep
        rw [show terminalDecodeBlocks (blockFn P f) r = _ from hblk.2.2.1 r] at hreq_rep
        intro q hqD
        have hrepq : P.rep q ∈ S := hreq_rep (Finset.mem_biUnion.mpr ⟨q, hqD, P.rep_mem q⟩)
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ q, hrepq⟩
      · intro hgt
        dsimp only [B, terminalBirkhoffRep, F] at hL hgt
        simp only [hgt, ↓reduceIte] at hL
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hL (P.rep_mem ⟨0, hk⟩)⟩
      · intro hgt hmem
        dsimp only [B, terminalBirkhoffRep, F] at hU hgt
        simp only [hgt, ↓reduceIte] at hU
        have hrep : P.rep ⟨k - 1, by omega⟩ ∈ S := (Finset.mem_filter.mp hmem).2
        have hdiff := hU hrep
        rw [Finset.mem_sdiff] at hdiff
        exact hdiff.2 (P.rep_mem ⟨k - 1, by omega⟩)
  refine ⟨hres1, fun S => hres1 ▸ hbirk S, ?_, hwidths, ?_, ?_⟩
  · unfold ParallelOracleTrace.rounds
    have hlen := congrArg List.length hwidths
    simpa using hlen
  · rw [trace_maxWidth_eq_foldl_map, hwidths, foldl_max_list_range_succ]
  · rw [trace_totalQueries_eq_foldl_map, hwidths, foldl_add_list_range_succ]
    rw [show k - 1 + 1 = k by omega]

/-! ### Helper: Reordering Blocks by Decreasing Coordinate of `x` -/

/-- Given `x : Fin n → ℝ` separating distinct representatives of `P` by `≥ δ`,
there exists a reordered `BlockPartition n k` with the same blocks and representatives
such that consecutive representatives satisfy `x (rep j) - x (rep (j+1)) ≥ δ`. -/
lemma reorder_blocks_decreasing {n k : ℕ} (P : BlockPartition n k) (x : Fin n → ℝ) {δ : ℝ}
    (hsep : ∀ r₁ r₂ : Fin k, r₁ ≠ r₂ → δ ≤ |x (P.rep r₁) - x (P.rep r₂)|) :
    ∃ π : Equiv.Perm (Fin k),
      let P' : BlockPartition n k :=
        { block := fun j => P.block (π j)
          rep := fun j => P.rep (π j)
          rep_mem := fun j => P.rep_mem (π j)
          disjoint := fun j₁ j₂ h => P.disjoint (π j₁) (π j₂) (fun heq => h (π.injective heq))
          cover := fun i => let ⟨r, hr⟩ := P.cover i; ⟨π.symm r, by simpa using hr⟩ }
      ∀ j : Fin (k - 1),
        δ ≤ x (P'.rep ⟨j.val, by omega⟩) - x (P'.rep ⟨j.val + 1, by omega⟩) := by
  classical
  let key : Fin k → (ℝ)ᵒᵈ := fun r => OrderDual.toDual (x (P.rep r))
  let π : Equiv.Perm (Fin k) := Tuple.sort key
  refine ⟨π, fun j => ?_⟩
  have hmono : Monotone (key ∘ π) := Tuple.monotone_sort key
  have hle_fin : (⟨j.val, by omega⟩ : Fin k) ≤ ⟨j.val + 1, by omega⟩ := by
    change j.val ≤ j.val + 1; omega
  have hord : x (P.rep (π ⟨j.val + 1, by omega⟩)) ≤ x (P.rep (π ⟨j.val, by omega⟩)) :=
    hmono hle_fin
  have hne : π ⟨j.val, by omega⟩ ≠ π ⟨j.val + 1, by omega⟩ := by
    intro h
    have := congrArg Fin.val (π.injective h)
    simp at this
  have habs := hsep _ _ hne
  rw [abs_of_nonneg (sub_nonneg.mpr hord)] at habs
  exact habs

/-! ### Helper: Appending Parallel Oracle Traces & Pure Reply-Only Calculations -/

lemma trace_append_stats {n : ℕ} (t1 t2 : ParallelOracleTrace n) :
    let t : ParallelOracleTrace n := ⟨t1.batches ++ t2.batches⟩
    t.rounds = t1.rounds + t2.rounds ∧
    t.maxWidth = max t1.maxWidth t2.maxWidth ∧
    t.totalQueries = t1.totalQueries + t2.totalQueries := by
  intro t
  have hfold_max : ∀ (ls : List (List (Finset (Fin n)))) (a b : ℕ),
      ls.foldl (fun acc x => max acc x.length) (max a b) =
        max a (ls.foldl (fun acc x => max acc x.length) b) := by
    intro ls
    induction ls with
    | nil => intro a b; rfl
    | cons x xs ih =>
      intro a b
      simp only [List.foldl_cons, max_assoc]
      exact ih a (max b x.length)
  have hfold_add : ∀ (ls : List (List (Finset (Fin n)))) (a : ℕ),
      ls.foldl (fun acc x => acc + x.length) a =
        a + ls.foldl (fun acc x => acc + x.length) 0 := by
    intro ls
    induction ls with
    | nil => intro a; simp
    | cons x xs ih =>
      intro a
      simp only [List.foldl_cons, zero_add]
      rw [ih (a + x.length), ih x.length, add_assoc]
  refine ⟨List.length_append .., ?_, ?_⟩
  · unfold ParallelOracleTrace.maxWidth
    dsimp only [t]
    rw [List.foldl_append]
    have := hfold_max t2.batches t1.maxWidth 0
    simpa [ParallelOracleTrace.maxWidth] using this
  · unfold ParallelOracleTrace.totalQueries
    dsimp only [t]
    rw [List.foldl_append]
    exact hfold_add t2.batches _

/-- Minimum of a reply list `vals : List ℝ` (computed purely from oracle replies). -/
noncomputable def listMinR : List ℝ → ℝ
  | [] => 0
  | v :: vs => vs.foldl min v

/-- Index `j ≤ k` of the first reply attaining `listMinR vals` (computed purely from replies). -/
noncomputable def argMinIdx (k : ℕ) (vals : List ℝ) : ℕ :=
  open Classical in
  let c := listMinR vals
  ((List.range (k + 1)).find? (fun j => decide ((vals[j]?).getD 0 = c))).getD 0

/-- Proper-prefix excess sum computed purely from reply list `vals`. -/
noncomputable def totalExcessFromVals (k : ℕ) (vals : List ℝ) : ℝ :=
  let c := listMinR vals
  ∑ j : Fin (k - 1), ((vals[j.val + 1]?).getD 0 - c)

/-- Rounded short cut vector computed purely from `(P, vals, T)` (zero oracle access). -/
noncomputable def roundedCutFromVals {n k : ℕ} (P : BlockPartition n k)
    (vals : List ℝ) (T : ℕ) : Fin n → ℝ :=
  let c := listMinR vals
  let S := totalExcessFromVals k vals
  fun r => (1 / 2 : ℝ) * ∑ j : Fin (k - 1),
    ((Int.floor ((T : ℝ) * ((vals[j.val + 1]?).getD 0 - c) / S) : ℝ) / (T : ℝ)) *
      ((Pi.single (P.rep ⟨j.val, by omega⟩) (1 : ℝ) : Fin n → ℝ) r -
       (Pi.single (P.rep ⟨j.val + 1, by omega⟩) (1 : ℝ) : Fin n → ℝ) r)

private lemma foldl_min_le_all : ∀ (vs : List ℝ) (acc : ℝ),
    vs.foldl min acc ≤ acc ∧ ∀ v ∈ vs, vs.foldl min acc ≤ v := by
  intro vs
  induction vs with
  | nil => intro acc; exact ⟨le_refl _, fun _ h => by simp at h⟩
  | cons a tl ih =>
    intro acc
    simp only [List.foldl_cons]
    have h := ih (min acc a)
    refine ⟨le_trans h.1 (min_le_left _ _), fun v hv => ?_⟩
    rcases List.mem_cons.mp hv with rfl | htl
    · exact le_trans h.1 (min_le_right _ _)
    · exact h.2 v htl

private lemma foldl_min_mem : ∀ (vs : List ℝ) (acc : ℝ),
    vs.foldl min acc = acc ∨ vs.foldl min acc ∈ vs := by
  intro vs
  induction vs with
  | nil => intro acc; exact Or.inl rfl
  | cons a tl ih =>
    intro acc
    simp only [List.foldl_cons]
    rcases ih (min acc a) with h | h
    · rw [h]
      rcases min_cases acc a with ⟨heq, _⟩ | ⟨heq, _⟩
      · exact Or.inl heq
      · rw [heq]; exact Or.inr List.mem_cons_self
    · exact Or.inr (List.mem_cons_of_mem _ h)

private lemma prefixExcess_proper_eq {k : ℕ} (F : Finset (Fin k) → ℝ) (j : Fin (k - 1)) :
    prefixExcess F (j.val + 1) = F (stdPrefix k (j.val + 1)) - chainMin F := by
  have hj := j.isLt
  unfold prefixExcess endpointLowered
  have hne0 : stdPrefix k (j.val + 1) ≠ ∅ := by
    intro h
    have hmem : (⟨0, by omega⟩ : Fin k) ∈ stdPrefix k (j.val + 1) := by simp [stdPrefix]
    rw [h] at hmem; exact Finset.notMem_empty _ hmem
  have hneU : stdPrefix k (j.val + 1) ≠ Finset.univ := by
    intro h
    have hmem : (⟨k - 1, by omega⟩ : Fin k) ∈ stdPrefix k (j.val + 1) := by
      rw [h]; exact Finset.mem_univ _
    simp only [stdPrefix, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
    omega
  simp only [hne0, hneU, or_self, ↓reduceIte]

private lemma prefixBatch_replies_props {n k : ℕ} (P : BlockPartition n k)
    (f : Finset (Fin n) → ℝ) :
    let F := blockFn P f
    let prefBatch : List (Finset (Fin n)) :=
      (List.range (k + 1)).map fun j => expandBlocks P (stdPrefix k j)
    let vals := prefBatch.map f
    (∀ j : ℕ, j ≤ k → (vals[j]?).getD 0 = F (stdPrefix k j)) ∧
    listMinR vals = chainMin F ∧
    (argMinIdx k vals ≤ k ∧ F (stdPrefix k (argMinIdx k vals)) = chainMin F) ∧
    totalExcessFromVals k vals = totalPrefixExcess F ∧
    (∀ T : ℕ, roundedCutFromVals P vals T = roundedCut P F T) := by
  intro F prefBatch vals
  have hval_eq : vals = (List.range (k + 1)).map (fun j => F (stdPrefix k j)) := by
    simp [vals, prefBatch, F, blockFn, List.map_map, Function.comp_def]
  have hget : ∀ j : ℕ, j ≤ k → (vals[j]?).getD 0 = F (stdPrefix k j) := by
    intro j hj
    rw [hval_eq, List.getElem?_map, List.getElem?_range (by omega)]
    rfl
  have hmin_eq : listMinR vals = chainMin F := by
    have hcons : vals = F (stdPrefix k 0) :: ((List.range k).map fun t => F (stdPrefix k (t + 1))) := by
      rw [hval_eq, list_range_succ_cons, List.map_cons, List.map_map]
      rfl
    rw [hcons]
    dsimp only [listMinR]
    apply le_antisymm
    · rcases exists_prefix_eq_chainMin F with ⟨j, hj, hFj⟩
      rw [← hFj]
      cases j with
      | zero => exact (foldl_min_le_all _ _).1
      | succ j' =>
        exact (foldl_min_le_all _ _).2 _ (List.mem_map.mpr ⟨j', List.mem_range.mpr (by omega), rfl⟩)
    · rcases foldl_min_mem ((List.range k).map fun t => F (stdPrefix k (t + 1))) (F (stdPrefix k 0)) with h | h
      · rw [h]; exact chainMin_le_prefix F 0 (Nat.zero_le k)
      · rcases List.mem_map.mp h with ⟨t, ht, heq⟩
        rw [← heq]
        exact chainMin_le_prefix F (t + 1) (by have := List.mem_range.mp ht; omega)
  have harg : argMinIdx k vals ≤ k ∧ F (stdPrefix k (argMinIdx k vals)) = chainMin F := by
    unfold argMinIdx
    dsimp only
    cases hfind : (List.range (k + 1)).find? (fun j => @decide ((vals[j]?).getD 0 = listMinR vals) (Classical.propDecidable _)) with
    | none =>
      exfalso
      rcases exists_prefix_eq_chainMin F with ⟨j0, hj0, hFj0⟩
      have hfalse := List.find?_eq_none.mp hfind j0 (List.mem_range.mpr (by omega))
      rw [hget j0 hj0, hmin_eq, hFj0] at hfalse
      simp at hfalse
    | some jStar =>
      have hmem : jStar ∈ List.range (k + 1) := List.mem_of_find?_eq_some hfind
      have hjle : jStar ≤ k := by have := List.mem_range.mp hmem; omega
      have hdec := List.find?_some hfind
      have heq : (vals[jStar]?).getD 0 = listMinR vals := of_decide_eq_true hdec
      rw [hget jStar hjle, hmin_eq] at heq
      exact ⟨hjle, heq⟩
  have htot : totalExcessFromVals k vals = totalPrefixExcess F := by
    rw [totalPrefixExcess_eq_sum_fin]
    unfold totalExcessFromVals
    rw [hmin_eq]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hget (j.val + 1) (by omega), prefixExcess_proper_eq F j]
  have hcut : ∀ T : ℕ, roundedCutFromVals P vals T = roundedCut P F T := by
    intro T
    funext r
    unfold roundedCutFromVals roundedCut
    rw [hmin_eq, htot]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hget (j.val + 1) (by omega), prefixExcess_proper_eq F j]
  exact ⟨hget, hmin_eq, harg, htot, hcut⟩

/-! ### Theorem 1 (`thm:main`): Genuine Deterministic Adaptive Parallel SFM Algorithm -/

/-- Pure oracle-independent separation + decreasing block reordering (depends ONLY on `(K, z, P)`). -/
noncomputable def sepReorderPure {n m k : ℕ} (hn : 2 ≤ n) (K : Polytope n m) (z : Fin n → ℝ)
    (hz : IsCertifiedCenter K z) (P : BlockPartition n k)
    (hnomerge : ∀ r₁ r₂ : Fin k, r₁ ≠ r₂ →
      1 / (16 * (outerB m) ^ 2) ≤
        invMetricSq K z ((Pi.single (P.rep r₁) (1 : ℝ) : Fin n → ℝ) -
          Pi.single (P.rep r₂) (1 : ℝ))) :
    (Fin n → ℝ) × BlockPartition n k :=
  let hsep_ex := prop_sep hn hz P.rep (blockPartition_rep_injective P) hnomerge
  let x := Classical.choose hsep_ex
  let hx_spec := Classical.choose_spec hsep_ex
  let hord_ex := reorder_blocks_decreasing P x hx_spec.2.2
  let π := Classical.choose hord_ex
  let Pord : BlockPartition n k :=
    { block := fun j => P.block (π j)
      rep := fun j => P.rep (π j)
      rep_mem := fun j => P.rep_mem (π j)
      disjoint := fun j₁ j₂ h => P.disjoint (π j₁) (π j₂) (fun heq => h (π.injective heq))
      cover := fun i => let ⟨r, hr⟩ := P.cover i; ⟨π.symm r, by simpa using hr⟩ }
  (x, Pord)

private lemma sepReorderPure_spec {n m k : ℕ} (hn : 2 ≤ n) (K : Polytope n m) (z : Fin n → ℝ)
    (hz : IsCertifiedCenter K z) (P : BlockPartition n k)
    (hnomerge : ∀ r₁ r₂ : Fin k, r₁ ≠ r₂ →
      1 / (16 * (outerB m) ^ 2) ≤
        invMetricSq K z ((Pi.single (P.rep r₁) (1 : ℝ) : Fin n → ℝ) -
          Pi.single (P.rep r₂) (1 : ℝ))) :
    let res := sepReorderPure hn K z hz P hnomerge
    let x := res.1
    let Pord := res.2
    InIntPolytope K x ∧
    metricNorm K z (x - z) ≤ eta ∧
    (∀ j : Fin (k - 1),
      sepDelta n m ≤ x (Pord.rep ⟨j.val, by omega⟩) - x (Pord.rep ⟨j.val + 1, by omega⟩)) ∧
    (∀ {f : Finset (Fin n) → ℝ}, InvMin K P f → InvMin K Pord f) := by
  dsimp only [sepReorderPure]
  set hsep_ex := prop_sep hn hz P.rep (blockPartition_rep_injective P) hnomerge
  set x := Classical.choose hsep_ex
  have hx_spec := Classical.choose_spec hsep_ex
  set hord_ex := reorder_blocks_decreasing P x hx_spec.2.2
  set π := Classical.choose hord_ex
  have hgap := Classical.choose_spec hord_ex
  refine ⟨hx_spec.1, hx_spec.2.1, hgap, fun hinv S hS => ⟨(hinv S hS).1, fun j => (hinv S hS).2 (π j)⟩⟩

/-- Pure oracle-independent recentering operator (depends ONLY on `(K, z, b, ρ, u)`). -/
noncomputable def recenterPure {n m : ℕ} (K : Polytope n m) (b : Fin n → ℝ) (ρ u : ℝ)
    (hρ : 0 < ρ) (hb : ∑ r : Fin n, |b r| ≤ 1) (z : Fin n → ℝ)
    (hz : IsCertifiedCenter K z) (hu : 0 < u) (hρeq : ρ = dotProduct b z + u)
    (hrle : Real.sqrt (invMetricSq K z b) / u ≤ 1 / 4) : Fin n → ℝ :=
  let Kplus := insertRow K b ρ hρ hb
  let N : ℕ := Nat.ceil ((65536 : ℝ) * (1 + outerB m) * ((m + 1 : ℕ) : ℝ) ^ 2 /
    (tau * rhoMin Kplus (Nat.succ_pos m)))
  have hN : (65536 : ℝ) * (1 + outerB m) * ((m + 1 : ℕ) : ℝ) ^ 2 /
      (tau * rhoMin Kplus (Nat.succ_pos m)) ≤ (N : ℝ) := Nat.le_ceil _
  let hrec_ex := prop_recenter hρ hb hz hu hρeq hrle hN
  let steps := Classical.choose hrec_ex
  let traj := Classical.choose (Classical.choose_spec hrec_ex)
  traj (Fin.last steps)

lemma recenterPure_certified {n m : ℕ} (K : Polytope n m) (b : Fin n → ℝ) (ρ u : ℝ)
    (hρ : 0 < ρ) (hb : ∑ r : Fin n, |b r| ≤ 1) (z : Fin n → ℝ)
    (hz : IsCertifiedCenter K z) (hu : 0 < u) (hρeq : ρ = dotProduct b z + u)
    (hrle : Real.sqrt (invMetricSq K z b) / u ≤ 1 / 4) :
    IsCertifiedCenter (insertRow K b ρ hρ hb)
      (recenterPure K b ρ u hρ hb z hz hu hρeq hrle) := by
  dsimp only [recenterPure]
  let Kplus := insertRow K b ρ hρ hb
  let N : ℕ := Nat.ceil ((65536 : ℝ) * (1 + outerB m) * ((m + 1 : ℕ) : ℝ) ^ 2 /
    (tau * rhoMin Kplus (Nat.succ_pos m)))
  have hN : (65536 : ℝ) * (1 + outerB m) * ((m + 1 : ℕ) : ℝ) ^ 2 /
      (tau * rhoMin Kplus (Nat.succ_pos m)) ≤ (N : ℝ) := Nat.le_ceil _
  exact (Classical.choose_spec (Classical.choose_spec (prop_recenter hρ hb hz hu hρeq hrle hN))).2.2.1

/-- Genuine deterministic adaptive parallel value-oracle SFM algorithm loop (P0-1):
fixed purely by `(n, fuel, k', k, K, z, P)` with ZERO access to the submodular oracle `f`
except through the parallel replies to submitted query batches. -/
noncomputable def sfmAlgLoop {n : ℕ} (hn : 2 ≤ n) :
    ℕ → ∀ (k' k : ℕ), 1 ≤ k → ∀ (K : Polytope n (2 * n + k'))
      (z : Fin n → ℝ), IsCertifiedCenter K z → BlockPartition n k →
      ParallelOracleAlg n (ℝ × Finset (Fin n) × BirkhoffRep n)
  | 0, _, _, _, _, _, _, _ =>
    .done (0, ∅, ⟨∅, ∅, fun u => {u}⟩)
  | fuel + 1, k', _k, hk, K, z, hz, P =>
    let m := 2 * n + k'
    let merged := mergePassPure K z hk P
    let k1 := merged.1
    let P1 := merged.2
    have hmspec := mergePassPure_spec K z hk P
    have hk1_pos : 1 ≤ k1 := hmspec.1
    have hnomerge := hmspec.2.2.2.1
    if k1 = 1 then
      let prefBatch : List (Finset (Fin n)) :=
        (List.range (k1 + 1)).map fun j => expandBlocks P1 (stdPrefix k1 j)
      .query prefBatch fun vals =>
        let c := listMinR vals
        let jStar := argMinIdx k1 vals
        let Sstar := expandBlocks P1 (stdPrefix k1 jStar)
        (terminalDecodeAlg hk1_pos P1 c ((vals[0]?).getD 0) ((vals[k1]?).getD 0)).map
          (fun B => (c, Sstar, B))
    else
      let Pord := (sepReorderPure hn K z hz P1 hnomerge).2
      let prefBatch : List (Finset (Fin n)) :=
        (List.range (k1 + 1)).map fun j => expandBlocks Pord (stdPrefix k1 j)
      .query prefBatch fun vals =>
        open Classical in
        let c := listMinR vals
        let S := totalExcessFromVals k1 vals
        if S ≤ 0 then
          let jStar := argMinIdx k1 vals
          let Sstar := expandBlocks Pord (stdPrefix k1 jStar)
          (terminalDecodeAlg hk1_pos Pord c ((vals[0]?).getD 0) ((vals[k1]?).getD 0)).map
            (fun B => (c, Sstar, B))
        else
          let T : ℕ := Nat.ceil (16 * (n : ℝ) / sepDelta n m)
          let b := roundedCutFromVals Pord vals T
          let J : ℕ := Nat.ceil (16 * (outerB m + 1) / sepDelta n m)
          let jOff := offsetIndex K z b J
          let u : ℝ := (jOff : ℝ) / (J : ℝ)
          let ρ : ℝ := dotProduct b z + u
          if hcond : 0 < ρ ∧ (∑ r : Fin n, |b r| ≤ 1) ∧ 0 < u ∧
              Real.sqrt (invMetricSq K z b) / u ≤ 1 / 4 then
            let Kplus := insertRow K b ρ hcond.1 hcond.2.1
            let zNext := recenterPure K b ρ u hcond.1 hcond.2.1 z hz hcond.2.2.1 rfl hcond.2.2.2
            let hzNext := recenterPure_certified K b ρ u hcond.1 hcond.2.1 z hz hcond.2.2.1 rfl hcond.2.2.2
            sfmAlgLoop hn fuel (k' + 1) k1 hk1_pos Kplus zNext hzNext Pord
          else
            .done (0, ∅, ⟨∅, ∅, fun u => {u}⟩)

/-- Top-level deterministic adaptive parallel SFM strategy fixed solely by dimension `n ≥ 2`
BEFORE any submodular oracle `f` is given (Theorem 1). -/
noncomputable def sfmAlg {n : ℕ} (hn : 2 ≤ n) :
    ParallelOracleAlg n (ℝ × Finset (Fin n) × BirkhoffRep n) :=
  let Kcap : ℕ := Nat.floor (120000 * (n : ℝ) * Real.log ((n : ℝ) + 2)) + 1
  sfmAlgLoop hn Kcap 0 n (by omega) (cubePolytope n) 0 (cube_zero_certified n).2.2.2.2
    (singletonPartition n)

/-- Theorem 1 (`thm:main`): For every `n ≥ 2`, there exists ONE fixed deterministic adaptive
parallel value-oracle algorithm `alg = sfmAlg hn` (fixed prior to quantifying over oracles `f`)
such that for EVERY submodular function `f : 2^{Fin n} → ℝ`, its coupled execution `alg.run f`
returns `((c, Sstar, B), tr)` satisfying exact optimality, complete Birkhoff recovery of all
minimizers, adaptive depth `≤ 120002 * n * log(n + 2)`, width `≤ n + 1`, and total queries
`≤ (n + 1) * tr.rounds`! -/
theorem thm_main {n : ℕ} (hn : 2 ≤ n) :
    ∃ alg : ParallelOracleAlg n (ℝ × Finset (Fin n) × BirkhoffRep n),
      ∀ {f : Finset (Fin n) → ℝ}, IsSubmodular f →
        let res := alg.run f
        let c := res.1.1
        let Sstar := res.1.2.1
        let B := res.1.2.2
        let tr := res.2
        c = minVal f ∧
        IsMinimizer f Sstar ∧
        f Sstar = c ∧
        (∀ S : Finset (Fin n), IsMinimizer f S ↔ SatisfiesBirkhoff B S) ∧
        (tr.rounds : ℝ) ≤ 120002 * (n : ℝ) * Real.log ((n : ℝ) + 2) ∧
        tr.maxWidth ≤ n + 1 ∧
        tr.totalQueries ≤ (n + 1) * tr.rounds := by
  refine ⟨sfmAlg hn, ?_⟩
  intro f hf
  let Kcap : ℕ := Nat.floor (120000 * (n : ℝ) * Real.log ((n : ℝ) + 2)) + 1
  have hloop : ∀ (fuel k' k : ℕ) (hk : 1 ≤ k)
      (K : Polytope n (2 * n + k')) (z : Fin n → ℝ) (hz : IsCertifiedCenter K z)
      (P : BlockPartition n k),
      k' + fuel = Kcap →
      InvMin K P f →
      (∀ i : Fin (2 * n + k'), sepDelta n (2 * n + k') / 4 ≤ K.rho i) →
      ((n : ℝ) / 2) * Real.log 2 + (k' : ℝ) / 1024 ≤ phiMin K →
      let res := (sfmAlgLoop hn fuel k' k hk K z hz P).run f
      res.1.1 = minVal f ∧
      IsMinimizer f res.1.2.1 ∧
      f res.1.2.1 = res.1.1 ∧
      (∀ S : Finset (Fin n), IsMinimizer f S ↔ SatisfiesBirkhoff res.1.2.2 S) ∧
      res.2.rounds ≤ fuel + n ∧
      res.2.maxWidth ≤ n + 1 ∧
      res.2.totalQueries ≤ (n + 1) * res.2.rounds := by
    intro fuel
    induction fuel with
    | zero =>
      intro k' k hk K z _ P hsum _ hrho hphi
      exfalso
      have hk'_eq : k' = Kcap := by omega
      have hpsi0 := (psi_zero_upper (by omega : 1 ≤ n) K hrho).2
      have hphi_le : phiMin K ≤ psi K 0 := phiMin_le (zero_inIntPolytope K)
      have hbound := thm_rounds_bound hn (le_trans hphi (le_trans hphi_le hpsi0))
      have hlt : 120000 * (n : ℝ) * Real.log ((n : ℝ) + 2) < (Kcap : ℝ) := by
        dsimp only [Kcap]; push_cast; exact Nat.lt_floor_add_one _
      rw [hk'_eq] at hbound
      linarith
    | succ fuel ih =>
      intro k' k hk K z hz P hsum hinv hrho hphi
      let m := 2 * n + k'
      let merged := mergePassPure K z hk P
      let k1 := merged.1
      let P1 := merged.2
      have hmspec := mergePassPure_spec K z hk P
      have hk1_pos : 1 ≤ k1 := hmspec.1
      have hnomerge := hmspec.2.2.2.1
      have hinv1 : InvMin K P1 f := hmspec.2.2.2.2 hz hinv
      have hk1_le_n : k1 ≤ n := blockPartition_card_le P1
      -- Helper for closing a terminal prefix batch followed by coupled `terminalDecodeAlg`
      have hterm_close : ∀ (Pord : BlockPartition n k1),
          InvMin K Pord f →
          totalPrefixExcess (blockFn Pord f) = 0 →
          let prefBatch : List (Finset (Fin n)) :=
            (List.range (k1 + 1)).map fun j => expandBlocks Pord (stdPrefix k1 j)
          let vals := prefBatch.map f
          let c := listMinR vals
          let jStar := argMinIdx k1 vals
          let Sstar := expandBlocks Pord (stdPrefix k1 jStar)
          let decRes := (terminalDecodeAlg hk1_pos Pord c ((vals[0]?).getD 0) ((vals[k1]?).getD 0)).run f
          let trAll : ParallelOracleTrace n := ⟨prefBatch :: decRes.2.batches⟩
          c = minVal f ∧ IsMinimizer f Sstar ∧ f Sstar = c ∧
          (∀ S : Finset (Fin n), IsMinimizer f S ↔ SatisfiesBirkhoff decRes.1 S) ∧
          trAll.rounds ≤ fuel + 1 + n ∧ trAll.maxWidth ≤ n + 1 ∧
          trAll.totalQueries ≤ (n + 1) * trAll.rounds := by
        intro Pord hinvOrd hS0 prefBatch vals c jStar Sstar decRes trAll
        let F := blockFn Pord f
        have hF := blockFn_submodular Pord hf
        have hrep := prefixBatch_replies_props Pord f
        have hget := hrep.1
        have hc_eq_chain : c = chainMin F := hrep.2.1
        have harg := hrep.2.2.1
        have hv0 : (vals[0]?).getD 0 = F ∅ := by
          rw [hget 0 (Nat.zero_le k1)]
          congr 1; ext r; simp [stdPrefix]
        have hvU : (vals[k1]?).getD 0 = F Finset.univ := by
          rw [hget k1 (le_refl k1)]
          congr 1; ext r; simp [stdPrefix]
        have hzero := zero_excess_certifies_optimal hF hS0
        have hbij := blockFn_minimizers_bijection Pord (fun S hS => (hinvOrd S hS).2)
        have hc_eq : c = minVal f := hc_eq_chain.trans (hzero.2.2.2.trans hbij.1)
        have hSstar_val : f Sstar = c := by
          change F (stdPrefix k1 jStar) = c
          exact harg.2.trans hc_eq_chain.symm
        have hSstar_min : IsMinimizer f Sstar :=
          (isMinimizer_iff_eq_minVal f Sstar).mpr (hSstar_val.trans hc_eq)
        have hdec := prop_decode hk1_pos Pord hf (fun S hS => (hinvOrd S hS).2) hS0
        have hdec_eq : decRes = (terminalDecodeAlg hk1_pos Pord (chainMin F) (F ∅) (F Finset.univ)).run f := by
          dsimp only [decRes]; rw [hc_eq_chain, hv0, hvU]
        have htr_eq : trAll = ⟨[prefBatch] ++ ((terminalDecodeAlg hk1_pos Pord (chainMin F) (F ∅) (F Finset.univ)).run f).2.batches⟩ := by
          dsimp only [trAll]; rw [hdec_eq]; rfl
        have hst := trace_append_stats ⟨[prefBatch]⟩
          ((terminalDecodeAlg hk1_pos Pord (chainMin F) (F ∅) (F Finset.univ)).run f).2
        have hPrefW : (⟨[prefBatch]⟩ : ParallelOracleTrace n).maxWidth = k1 + 1 := by
          simp [ParallelOracleTrace.maxWidth, prefBatch]
        have hPrefQ : (⟨[prefBatch]⟩ : ParallelOracleTrace n).totalQueries = k1 + 1 := by
          simp [ParallelOracleTrace.totalQueries, prefBatch]
        have hPrefR : (⟨[prefBatch]⟩ : ParallelOracleTrace n).rounds = 1 := rfl
        refine ⟨hc_eq, hSstar_min, hSstar_val, fun S => hdec_eq ▸ hdec.2.1 S, ?_, ?_, ?_⟩
        · rw [htr_eq, hst.1, hPrefR, hdec.2.2.1]; omega
        · rw [htr_eq, hst.2.1, hPrefW, hdec.2.2.2.2.1]; exact max_le (by omega) (by omega)
        · rw [htr_eq, hst.2.2, hst.1, hPrefR, hPrefQ, hdec.2.2.1, hdec.2.2.2.2.2]
          have h1 : k1 * (k1 - 1) / 2 ≤ (k1 - 1) * (n + 1) := by
            have hle : k1 * (k1 - 1) ≤ 2 * ((k1 - 1) * (n + 1)) := by
              have : k1 ≤ 2 * (n + 1) := by omega
              nlinarith
            exact Nat.div_le_of_le_mul hle
          nlinarith
      -- Unfold one step of `sfmAlgLoop`
      dsimp only
      rw [sfmAlgLoop]
      split_ifs with hk1_eq1
      · simp only [ParallelOracleAlg.run, parallelOracleAlg_run_map]
        have hk1_one : k1 = 1 := hk1_eq1
        have hS0 : totalPrefixExcess (blockFn P1 f) = 0 := by
          rw [totalPrefixExcess_eq_sum_fin]
          exact Finset.sum_eq_zero fun j _ => absurd j.isLt (by omega)
        exact hterm_close P1 hinv1 hS0
      · simp only [ParallelOracleAlg.run]
        let sepRes := sepReorderPure hn K z hz P1 hnomerge
        let x := sepRes.1
        let Pord := sepRes.2
        have hsepSpec := sepReorderPure_spec hn K z hz P1 hnomerge
        have hx_norm : metricNorm K z (x - z) ≤ eta := hsepSpec.2.1
        have hgap := hsepSpec.2.2.1
        have hinvOrd : InvMin K Pord f := hsepSpec.2.2.2 hinv1
        let F := blockFn Pord f
        let prefBatch : List (Finset (Fin n)) :=
          (List.range (k1 + 1)).map fun j => expandBlocks Pord (stdPrefix k1 j)
        let vals := prefBatch.map f
        have hrep := prefixBatch_replies_props Pord f
        have htot_eq : totalExcessFromVals k1 vals = totalPrefixExcess F := hrep.2.2.2.1
        have hS_nn : 0 ≤ totalPrefixExcess F := by
          rw [totalPrefixExcess_eq_sum_fin]
          exact Finset.sum_nonneg fun j _ => prefixExcess_nonneg F (j.val + 1) (by omega)
        classical
        by_cases hS0 : totalExcessFromVals k1 vals ≤ 0
        · have hbranch0 : (if totalExcessFromVals k1 vals ≤ 0 then
                (terminalDecodeAlg hk1_pos Pord (listMinR vals) ((vals[0]?).getD 0) ((vals[k1]?).getD 0)).map
                  (fun B => (listMinR vals, expandBlocks Pord (stdPrefix k1 (argMinIdx k1 vals)), B))
              else
                let T : ℕ := Nat.ceil (16 * (n : ℝ) / sepDelta n m)
                let b := roundedCutFromVals Pord vals T
                let J : ℕ := Nat.ceil (16 * (outerB m + 1) / sepDelta n m)
                let jOff := offsetIndex K z b J
                let u : ℝ := (jOff : ℝ) / (J : ℝ)
                let ρ : ℝ := dotProduct b z + u
                if hcond' : 0 < ρ ∧ (∑ r : Fin n, |b r| ≤ 1) ∧ 0 < u ∧
                    Real.sqrt (invMetricSq K z b) / u ≤ 1 / 4 then
                  sfmAlgLoop hn fuel (k' + 1) k1 hk1_pos (insertRow K b ρ hcond'.1 hcond'.2.1)
                    (recenterPure K b ρ u hcond'.1 hcond'.2.1 z hz hcond'.2.2.1 rfl hcond'.2.2.2)
                    (recenterPure_certified K b ρ u hcond'.1 hcond'.2.1 z hz hcond'.2.2.1 rfl hcond'.2.2.2) Pord
                else .done (0, ∅, ⟨∅, ∅, fun u => {u}⟩)) =
              (terminalDecodeAlg hk1_pos Pord (listMinR vals) ((vals[0]?).getD 0) ((vals[k1]?).getD 0)).map
                (fun B => (listMinR vals, expandBlocks Pord (stdPrefix k1 (argMinIdx k1 vals)), B)) := by
            simp only [hS0, ↓reduceIte]
          change (let r := (if totalExcessFromVals k1 vals ≤ 0 then
                (terminalDecodeAlg hk1_pos Pord (listMinR vals) ((vals[0]?).getD 0) ((vals[k1]?).getD 0)).map
                  (fun B => (listMinR vals, expandBlocks Pord (stdPrefix k1 (argMinIdx k1 vals)), B))
              else
                let T : ℕ := Nat.ceil (16 * (n : ℝ) / sepDelta n m)
                let b := roundedCutFromVals Pord vals T
                let J : ℕ := Nat.ceil (16 * (outerB m + 1) / sepDelta n m)
                let jOff := offsetIndex K z b J
                let u : ℝ := (jOff : ℝ) / (J : ℝ)
                let ρ : ℝ := dotProduct b z + u
                if hcond' : 0 < ρ ∧ (∑ r : Fin n, |b r| ≤ 1) ∧ 0 < u ∧
                    Real.sqrt (invMetricSq K z b) / u ≤ 1 / 4 then
                  sfmAlgLoop hn fuel (k' + 1) k1 hk1_pos (insertRow K b ρ hcond'.1 hcond'.2.1)
                    (recenterPure K b ρ u hcond'.1 hcond'.2.1 z hz hcond'.2.2.1 rfl hcond'.2.2.2)
                    (recenterPure_certified K b ρ u hcond'.1 hcond'.2.1 z hz hcond'.2.2.1 rfl hcond'.2.2.2) Pord
                else .done (0, ∅, ⟨∅, ∅, fun u => {u}⟩)).run f;
            let trAll : ParallelOracleTrace n := ⟨prefBatch :: r.2.batches⟩;
            r.1.1 = minVal f ∧ IsMinimizer f r.1.2.1 ∧ f r.1.2.1 = r.1.1 ∧
            (∀ S : Finset (Fin n), IsMinimizer f S ↔ SatisfiesBirkhoff r.1.2.2 S) ∧
            trAll.rounds ≤ fuel + 1 + n ∧ trAll.maxWidth ≤ n + 1 ∧
            trAll.totalQueries ≤ (n + 1) * trAll.rounds)
          rw [hbranch0, parallelOracleAlg_run_map]
          have hS_zero : totalPrefixExcess F = 0 := le_antisymm (htot_eq ▸ hS0) hS_nn
          exact hterm_close Pord hinvOrd hS_zero
        · have hSpos : 0 < totalPrefixExcess F := by linarith [htot_eq]
          have hm_pos : 1 ≤ m := by omega
          have hδ0 : 0 < sepDelta n m := sepDelta_pos (by omega) hm_pos
          have hδ1 : sepDelta n m ≤ 1 := le_of_lt (sepDelta_lt_one (by omega) hm_pos)
          let T : ℕ := Nat.ceil (16 * (n : ℝ) / sepDelta n m)
          have hT : 16 * (n : ℝ) / sepDelta n m ≤ (T : ℝ) := Nat.le_ceil _
          have hb_eq : roundedCutFromVals Pord vals T = roundedCut Pord F T := hrep.2.2.2.2 T
          rcases lem_cut Pord hf (fun S hS => (hinvOrd S hS).2) hSpos hδ0 hδ1 hgap hT with
            ⟨hb_l1_F, _, hbx_F, hb_min_F⟩
          let b := roundedCutFromVals Pord vals T
          have hb_l1 : ∑ r : Fin n, |b r| ≤ 1 := by dsimp only [b]; rw [hb_eq]; exact hb_l1_F
          have hbx : sepDelta n m / 3 ≤ dotProduct b x := by dsimp only [b]; rw [hb_eq]; exact hbx_F
          have hb_min : ∀ S : Finset (Fin n), IsMinimizer f S → dotProduct b (chi S) ≤ sepDelta n m / 32 := by
            intro S hS; dsimp only [b]; rw [hb_eq]; exact hb_min_F S hS
          let J : ℕ := Nat.ceil (16 * (outerB m + 1) / sepDelta n m)
          have hJ : 16 * (outerB m + 1) / sepDelta n m ≤ (J : ℝ) := Nat.le_ceil _
          have hoff := lem_offset hz hinvOrd hx_norm hδ0 hb_l1 hbx hb_min hJ
          let jOff := offsetIndex K z b J
          let u : ℝ := (jOff : ℝ) / (J : ℝ)
          let ρ : ℝ := dotProduct b z + u
          have hu_pos : 0 < u := hoff.2.2.1
          have hρ_pos : 0 < ρ := hoff.2.2.2.1
          have hr_ge : (1 / 5 : ℝ) ≤ Real.sqrt (invMetricSq K z b) / u := hoff.2.2.2.2.2.2.1
          have hr_le : Real.sqrt (invMetricSq K z b) / u ≤ 1 / 4 := hoff.2.2.2.2.2.2.2.1
          have hρ_ge : sepDelta n m / 3 ≤ ρ := hoff.2.2.2.2.2.2.2.2.1
          have hρ_div_u : 1 - eta * (Real.sqrt (invMetricSq K z b) / u) ≤ ρ / u :=
            hoff.2.2.2.2.2.2.2.2.2.2.1
          have hcond : 0 < ρ ∧ (∑ r : Fin n, |b r| ≤ 1) ∧ 0 < u ∧
              Real.sqrt (invMetricSq K z b) / u ≤ 1 / 4 :=
            ⟨hρ_pos, hb_l1, hu_pos, hr_le⟩
          have hinvPlus : InvMin (insertRow K b ρ hcond.1 hcond.2.1) Pord f :=
            (hoff.2.2.2.2.2.2.2.2.2.2.2 hcond.1).1
          let Kplus := insertRow K b ρ hcond.1 hcond.2.1
          have hprog := prop_progress hcond.1 hcond.2.1 hz hu_pos rfl hr_ge hr_le hρ_div_u
          let zNext := recenterPure K b ρ u hcond.1 hcond.2.1 z hz hcond.2.2.1 rfl hcond.2.2.2
          let hzNext := recenterPure_certified K b ρ u hcond.1 hcond.2.1 z hz hcond.2.2.1 rfl hcond.2.2.2
          have hδ_dec : sepDelta n (m + 1) ≤ sepDelta n m := by
            unfold sepDelta outerB eta
            apply div_le_div_of_nonneg_left (by norm_num) (by
              have := sepD_pos (by omega : 1 ≤ n); positivity)
            have hmle : (m : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ m
            have hsq : (64 * (m : ℝ)) ^ 2 ≤ (64 * ((m + 1 : ℕ) : ℝ)) ^ 2 :=
              pow_le_pow_left₀ (by positivity) (by linarith) 2
            have hDpos : 0 ≤ (sepD n : ℝ) ^ 2 := sq_nonneg _
            have hn_nn : (0 : ℝ) ≤ 32 * (n : ℝ) := by positivity
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq hn_nn) hDpos
          have hδ_dec' : sepDelta n (2 * n + (k' + 1)) ≤ sepDelta n (2 * n + k') := hδ_dec
          have hrhoNext : ∀ i : Fin (2 * n + k' + 1),
              sepDelta n (2 * n + (k' + 1)) / 4 ≤ Kplus.rho i := by
            intro i
            refine Fin.lastCases ?_ ?_ i
            · simp only [Kplus, insertRow, Fin.snoc_last]
              have hρ_ge' : sepDelta n (2 * n + k') / 3 ≤ ρ := hρ_ge
              linarith [hδ_dec']
            · intro j0
              simp only [Kplus, insertRow, Fin.snoc_castSucc]
              linarith [hrho j0, hδ_dec']
          have hphiNext : ((n : ℝ) / 2) * Real.log 2 + ((k' + 1 : ℕ) : ℝ) / 1024 ≤ phiMin Kplus := by
            push_cast; linarith [hprog.2.2]
          have hrest := ih (k' + 1) k1 hk1_pos Kplus zNext hzNext Pord (by omega) hinvPlus hrhoNext hphiNext
          let restRes := (sfmAlgLoop hn fuel (k' + 1) k1 hk1_pos Kplus zNext hzNext Pord).run f
          have hrestR : restRes.2.rounds ≤ fuel + n := hrest.2.2.2.2.1
          have hst := trace_append_stats ⟨[prefBatch]⟩ restRes.2
          have hPrefR : (⟨[prefBatch]⟩ : ParallelOracleTrace n).rounds = 1 := rfl
          have hPrefW : (⟨[prefBatch]⟩ : ParallelOracleTrace n).maxWidth = k1 + 1 := by
            simp [ParallelOracleTrace.maxWidth, prefBatch]
          have hPrefQ : (⟨[prefBatch]⟩ : ParallelOracleTrace n).totalQueries = k1 + 1 := by
            simp [ParallelOracleTrace.totalQueries, prefBatch]
          have hbranch : (if totalExcessFromVals k1 vals ≤ 0 then
                (terminalDecodeAlg hk1_pos Pord (listMinR vals) ((vals[0]?).getD 0) ((vals[k1]?).getD 0)).map
                  (fun B => (listMinR vals, expandBlocks Pord (stdPrefix k1 (argMinIdx k1 vals)), B))
              else if hcond' : 0 < ρ ∧ (∑ r : Fin n, |b r| ≤ 1) ∧ 0 < u ∧
                  Real.sqrt (invMetricSq K z b) / u ≤ 1 / 4 then
                sfmAlgLoop hn fuel (k' + 1) k1 hk1_pos (insertRow K b ρ hcond'.1 hcond'.2.1)
                  (recenterPure K b ρ u hcond'.1 hcond'.2.1 z hz hcond'.2.2.1 rfl hcond'.2.2.2)
                  (recenterPure_certified K b ρ u hcond'.1 hcond'.2.1 z hz hcond'.2.2.1 rfl hcond'.2.2.2) Pord
              else .done (0, ∅, ⟨∅, ∅, fun u => {u}⟩)) =
              sfmAlgLoop hn fuel (k' + 1) k1 hk1_pos Kplus zNext hzNext Pord := by
            simp only [hS0, ↓reduceIte, hcond]
            rfl
          change (let r := (if totalExcessFromVals k1 vals ≤ 0 then
                (terminalDecodeAlg hk1_pos Pord (listMinR vals) ((vals[0]?).getD 0) ((vals[k1]?).getD 0)).map
                  (fun B => (listMinR vals, expandBlocks Pord (stdPrefix k1 (argMinIdx k1 vals)), B))
              else if hcond' : 0 < ρ ∧ (∑ r : Fin n, |b r| ≤ 1) ∧ 0 < u ∧
                  Real.sqrt (invMetricSq K z b) / u ≤ 1 / 4 then
                sfmAlgLoop hn fuel (k' + 1) k1 hk1_pos (insertRow K b ρ hcond'.1 hcond'.2.1)
                  (recenterPure K b ρ u hcond'.1 hcond'.2.1 z hz hcond'.2.2.1 rfl hcond'.2.2.2)
                  (recenterPure_certified K b ρ u hcond'.1 hcond'.2.1 z hz hcond'.2.2.1 rfl hcond'.2.2.2) Pord
              else .done (0, ∅, ⟨∅, ∅, fun u => {u}⟩)).run f;
            let trAll : ParallelOracleTrace n := ⟨prefBatch :: r.2.batches⟩;
            r.1.1 = minVal f ∧ IsMinimizer f r.1.2.1 ∧ f r.1.2.1 = r.1.1 ∧
            (∀ S : Finset (Fin n), IsMinimizer f S ↔ SatisfiesBirkhoff r.1.2.2 S) ∧
            trAll.rounds ≤ fuel + 1 + n ∧ trAll.maxWidth ≤ n + 1 ∧
            trAll.totalQueries ≤ (n + 1) * trAll.rounds)
          rw [hbranch]
          refine ⟨hrest.1, hrest.2.1, hrest.2.2.1, hrest.2.2.2.1, ?_, ?_, ?_⟩
          · change (⟨[prefBatch] ++ restRes.2.batches⟩ : ParallelOracleTrace n).rounds ≤ fuel + 1 + n
            rw [hst.1, hPrefR]; omega
          · change (⟨[prefBatch] ++ restRes.2.batches⟩ : ParallelOracleTrace n).maxWidth ≤ n + 1
            rw [hst.2.1, hPrefW]; exact max_le (by omega) hrest.2.2.2.2.2.1
          · change (⟨[prefBatch] ++ restRes.2.batches⟩ : ParallelOracleTrace n).totalQueries ≤
              (n + 1) * (⟨[prefBatch] ++ restRes.2.batches⟩ : ParallelOracleTrace n).rounds
            rw [hst.2.2, hst.1, hPrefR, hPrefQ]
            have : k1 + 1 ≤ n + 1 := by omega
            nlinarith [hrest.2.2.2.2.2.2]
  -- Launch from the initial cube `[-1, 1]^n`, `z = 0`, `singletonPartition n`!
  have hcube := cube_zero_certified n
  have hinv0 : InvMin (cubePolytope n) (singletonPartition n) f := by
    intro S _
    refine ⟨?_, fun r => ?_⟩
    · intro i
      dsimp only [cubePolytope]
      split_ifs
      · rw [dotProduct_single_const, one_mul]; unfold chi; split_ifs <;> norm_num
      · rw [dotProduct_single_const]; unfold chi; split_ifs <;> norm_num
    · by_cases hr : r ∈ S
      · right; ext x; simp [singletonPartition, hr]
      · left; ext x; simp [singletonPartition, hr]
  have hrho0 : ∀ i : Fin (2 * n + 0), sepDelta n (2 * n + 0) / 4 ≤ (cubePolytope n).rho i := by
    intro i
    have hlt1 := sepDelta_lt_one (by omega : 1 ≤ n) (by omega : 1 ≤ 2 * n)
    change sepDelta n (2 * n) / 4 ≤ 1
    linarith
  have hphi0 : ((n : ℝ) / 2) * Real.log 2 + (0 : ℕ) / 1024 ≤ phiMin (cubePolytope n) := by
    simp only [Nat.cast_zero, zero_div, add_zero]
    apply le_phiMin
    intro y hy
    have hsc := psi_strict_convex_lower hcube.1 hy
    rw [hcube.2.2.1, zero_dotProduct, zero_add, hcube.2.2.2.1] at hsc
    have hnn : 0 ≤ lam * ∑ r : Fin n, (y r - (0 : Fin n → ℝ) r) ^ 2 := by
      unfold lam; positivity
    linarith
  have hres := hloop Kcap 0 n (by omega) (cubePolytope n) 0 hcube.2.2.2.2 (singletonPartition n)
    (by omega) hinv0 hrho0 hphi0
  refine ⟨hres.1, hres.2.1, hres.2.2.1, hres.2.2.2.1, ?_, hres.2.2.2.2.2.1, hres.2.2.2.2.2.2⟩
  have hone_le_log : 1 ≤ Real.log ((n : ℝ) + 2) := by
    have he : Real.exp 1 < 4 := by have := Real.exp_one_lt_d9; linarith
    have h4 : (4 : ℝ) ≤ (n : ℝ) + 2 := by exact_mod_cast (by omega : 4 ≤ n + 2)
    have h := Real.log_le_log (Real.exp_pos 1) (le_trans (le_of_lt he) h4)
    rwa [Real.log_exp] at h
  have hKcap_le : (Kcap : ℝ) ≤ 120000 * (n : ℝ) * Real.log ((n : ℝ) + 2) + 1 := by
    dsimp only [Kcap]
    push_cast
    have := Nat.floor_le (by positivity : (0 : ℝ) ≤ 120000 * (n : ℝ) * Real.log ((n : ℝ) + 2))
    linarith
  have htrR : (((sfmAlg hn).run f).2.rounds : ℝ) ≤ (Kcap : ℝ) + (n : ℝ) := by
    exact_mod_cast hres.2.2.2.2.1
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  nlinarith

end StronglyPolySFM
