module

public import StronglyPolySFM.PotentialProgress
public import StronglyPolySFM.Submodular
public import StronglyPolySFM.SpecDefs
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# StronglyPolySFM.BitLengthAndShortcuts

Sections 8, 9, and 10 of the manuscript (including all v1.1.0 refinements):
- Section 8–9 (v1.1.0) Joint Row-Slack Denominator Clearing:
  * `p_i = 2^{q_i} s_i(z) ∈ ℤ_{>0}`, `c_i = 2^{q_i} a_i ∈ ℤ^n`, `D_H = ∏_i p_i^2 ∈ ℤ_{>0}`;
  * Exact integer metric clearing `D_H · H(z) = H̃ ∈ ℤ^{n × n}`, symmetry & `det(H̃) > 0`;
  * Exact inverse clearing `det(H̃) · H(z)⁻¹ = D_H · adj(H̃) ∈ ℤ^{n × n}`;
  * Entry magnitude bound `|H̃_{r,s}| ≤ m · Pmax^{2 m} · Cmax^2` and Leibniz determinant/minor
    bound `|det(H̃)| ≤ n! · Hmax^n` (establishing polynomial bit length `O(n m log(n + m))`);
  * Section 9 Newton projection & Hessian clearing: `p_i p_j ∣ D_H` for all `i, j`,
    so `(det H̃) · Π_{i,j} ∈ ℤ` and `16 · D_H · (det H̃)^2 · ∇²Ψ(z) ∈ ℤ^{n × n}`!
- Lemma 19 (`lem:certgap`): Certified optimality gap `0 ≤ Ψ(w) - Φ ≤ τ² / λ`;
- Proposition 20 (`prop:shortcut`): Soundness of certified shortcut insertions
  (`32 Q_{K_+}(w) ≥ 33 Q_K(z) → Φ_+ ≥ Φ + 1/1024`);
- Proposition 21 (`prop:harvey`): Harvey's `Ω(n² / log n)` deterministic AND bounded-error
  randomized query lower bound for recovering all minimizers;
- Complete formal verification of all rational constant checks from `verify.py`.
-/

namespace StronglyPolySFM

open scoped BigOperators Matrix
open StronglyPolySFM.SpecDefs

/-! ### Section 8–9 (v1.1.0): Joint Row-Slack Denominator Clearing & Bit-Length Bounds -/

theorem clearedDenom_pos {n m : ℕ} {K : Polytope n m} {z : Fin n → ℝ}
    (cd : JointClearingData K z) : 0 < clearedDenom cd :=
  Finset.prod_pos fun i _ => pow_pos (cd.p_pos i) 2

/-- Exact joint row-slack clearing identity (v1.1.0 Section 8):
`D_H • H(z) = H̃` where `H̃ = clearedIntH cd` is an exact symmetric integer matrix,
with `0 < det H̃` and `det(H̃) • H(z)⁻¹ = D_H • adj(H̃)`. -/
theorem joint_row_slack_clearing {n m : ℕ} {K : Polytope n m} {z : Fin n → ℝ}
    (hz : InIntPolytope K z) (cd : JointClearingData K z) :
    0 < clearedDenom cd ∧
    (clearedIntH cd)ᵀ = clearedIntH cd ∧
    ((clearedDenom cd : ℝ) • metricH K z = (clearedIntH cd).map (Int.cast : ℤ → ℝ)) ∧
    0 < (clearedIntH cd).det ∧
    (((clearedIntH cd).det : ℝ) • (metricH K z)⁻¹ =
      (clearedDenom cd : ℝ) • ((Matrix.adjugate (clearedIntH cd)).map (Int.cast : ℤ → ℝ))) := by
  have hDH_pos : 0 < clearedDenom cd := clearedDenom_pos cd
  have hDH_posR : (0 : ℝ) < (clearedDenom cd : ℝ) := by exact_mod_cast hDH_pos
  have hsym : (clearedIntH cd)ᵀ = clearedIntH cd := by
    ext r s
    simp only [Matrix.transpose_apply, clearedIntH]
    refine Finset.sum_congr rfl fun i _ => by ring
  have hclear : (clearedDenom cd : ℝ) • metricH K z = (clearedIntH cd).map (Int.cast : ℤ → ℝ) := by
    ext r s
    simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, metricH, Matrix.mul_apply,
      Matrix.transpose_apply, scaledA, clearedIntH, Int.cast_sum, Int.cast_mul, Int.cast_prod,
      Int.cast_pow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hpi_ne : (cd.p i : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt (cd.p_pos i))
    have hsi_ne : slack K z i ≠ 0 := ne_of_gt (slack_pos hz i)
    have h2q_ne : (2 : ℝ) ^ (cd.q i) ≠ 0 := by positivity
    have hratio : K.a i r / slack K z i * (K.a i s / slack K z i) =
        (cd.c i r : ℝ) * (cd.c i s : ℝ) / (cd.p i : ℝ) ^ 2 := by
      rw [cd.c_eq i r, cd.c_eq i s, cd.p_eq i]
      field_simp [hsi_ne, h2q_ne]
    rw [hratio]
    have hDH_split : (clearedDenom cd : ℝ) =
        (cd.p i : ℝ) ^ 2 * ∏ j ∈ Finset.univ.erase i, (cd.p j : ℝ) ^ 2 := by
      unfold clearedDenom
      rw [← Finset.mul_prod_erase Finset.univ (fun j => (cd.p j) ^ 2) (Finset.mem_univ i)]
      push_cast; rfl
    rw [hDH_split]
    field_simp [hpi_ne]
  have hdet_eq : ((clearedIntH cd).det : ℝ) = (clearedDenom cd : ℝ) ^ n * (metricH K z).det := by
    have h1 : ((clearedIntH cd).map (Int.cast : ℤ → ℝ)).det = ((clearedIntH cd).det : ℝ) := by
      simpa using (RingHom.map_det (Int.castRingHom ℝ) (clearedIntH cd)).symm
    rw [← h1, ← hclear, Matrix.det_smul, Fintype.card_fin]
  have hdet_pos : 0 < (clearedIntH cd).det := by
    have hposR : (0 : ℝ) < ((clearedIntH cd).det : ℝ) := by
      rw [hdet_eq]; exact mul_pos (pow_pos hDH_posR n) (metricH_det_pos hz)
    exact_mod_cast hposR
  have hinv_clear : ((clearedIntH cd).det : ℝ) • (metricH K z)⁻¹ =
      (clearedDenom cd : ℝ) • ((Matrix.adjugate (clearedIntH cd)).map (Int.cast : ℤ → ℝ)) := by
    have hdet_ne : ((clearedIntH cd).det : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hdet_pos)
    have hH_mul : ((clearedIntH cd).map (Int.cast : ℤ → ℝ)) *
        ((Matrix.adjugate (clearedIntH cd)).map (Int.cast : ℤ → ℝ)) =
        ((clearedIntH cd).det : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
      have hint : clearedIntH cd * Matrix.adjugate (clearedIntH cd) =
          (clearedIntH cd).det • (1 : Matrix (Fin n) (Fin n) ℤ) := Matrix.mul_adjugate _
      ext r s
      have hent := congrArg (fun M => (M r s : ℝ)) hint
      simpa [Matrix.mul_apply, Matrix.one_apply, Int.cast_sum, Int.cast_mul] using hent
    -- Multiply on the left by `(metricH K z)⁻¹`
    have hstep := congrArg ((metricH K z)⁻¹ * ·) hH_mul
    rw [← hclear, ← Matrix.mul_assoc, Matrix.mul_smul,
      Matrix.nonsing_inv_mul _ (metricH_isUnit_det hz), Matrix.smul_mul, Matrix.one_mul,
      Matrix.mul_smul, Matrix.mul_one] at hstep
    exact hstep.symm
  exact ⟨hDH_pos, hsym, hclear, hdet_pos, hinv_clear⟩

/-- Entry and Leibniz determinant/minor magnitude bounds for the cleared integer metric matrix `H̃`
(Section 8 bit-length bound: `|H̃_{r,s}| ≤ m · P^{2 m} · C²` and `|det(H̃)| ≤ n! · Hmax^n`). -/
theorem clearedIntH_entry_and_det_bounds {n m : ℕ} {K : Polytope n m} {z : Fin n → ℝ}
    (cd : JointClearingData K z) {Pmax Cmax : ℕ}
    (hP : ∀ i : Fin m, (cd.p i).natAbs ≤ Pmax)
    (hC : ∀ i : Fin m, ∀ r : Fin n, (cd.c i r).natAbs ≤ Cmax) :
    (∀ r s : Fin n,
      (clearedIntH cd r s).natAbs ≤ m * Pmax ^ (2 * (m - 1)) * Cmax ^ 2) ∧
    (clearedIntH cd).det.natAbs ≤
      Nat.factorial n * (m * Pmax ^ (2 * (m - 1)) * Cmax ^ 2) ^ n := by
  let Hmax := m * Pmax ^ (2 * (m - 1)) * Cmax ^ 2
  have hentry : ∀ r s : Fin n, (clearedIntH cd r s).natAbs ≤ Hmax := by
    intro r s
    unfold clearedIntH
    calc
      (∑ i : Fin m, (∏ j ∈ Finset.univ.erase i, (cd.p j) ^ 2) * cd.c i r * cd.c i s).natAbs
        ≤ ∑ i : Fin m, ((∏ j ∈ Finset.univ.erase i, (cd.p j) ^ 2) * cd.c i r * cd.c i s).natAbs :=
          Int.natAbs_sum_le ..
      _ ≤ ∑ _i : Fin m, Pmax ^ (2 * (m - 1)) * Cmax ^ 2 := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [Int.natAbs_mul, Int.natAbs_mul]
          have hprod : (∏ j ∈ Finset.univ.erase i, (cd.p j) ^ 2).natAbs ≤ Pmax ^ (2 * (m - 1)) := by
            have h1 : (∏ j ∈ Finset.univ.erase i, (cd.p j) ^ 2).natAbs =
                ∏ j ∈ Finset.univ.erase i, ((cd.p j) ^ 2).natAbs := by
              clear hP hC
              induction (Finset.univ.erase i) using Finset.induction_on with
              | empty => simp
              | insert a s ha ih => rw [Finset.prod_insert ha, Finset.prod_insert ha, Int.natAbs_mul, ih]
            rw [h1]
            have hle : ∏ j ∈ Finset.univ.erase i, ((cd.p j) ^ 2).natAbs ≤
                ∏ _j ∈ Finset.univ.erase i, Pmax ^ 2 := by
              refine Finset.prod_le_prod fun j _ => ?_
              rw [Int.natAbs_pow]; exact Nat.pow_le_pow_left (hP j) 2
            rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i),
              Finset.card_univ, Fintype.card_fin, ← pow_mul] at hle
            exact hle
          have hcr : (cd.c i r).natAbs ≤ Cmax := hC i r
          have hcs : (cd.c i s).natAbs ≤ Cmax := hC i s
          calc
            (∏ j ∈ Finset.univ.erase i, (cd.p j) ^ 2).natAbs * (cd.c i r).natAbs * (cd.c i s).natAbs
              ≤ Pmax ^ (2 * (m - 1)) * Cmax * Cmax :=
                Nat.mul_le_mul (Nat.mul_le_mul hprod hcr) hcs
            _ = Pmax ^ (2 * (m - 1)) * Cmax ^ 2 := by ring
      _ = Hmax := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
          dsimp only [Hmax]; ring
  refine ⟨hentry, ?_⟩
  -- Leibniz determinant bound: `|det H̃| ≤ ∑_{σ ∈ S_n} ∏_i |H̃_{σ i, i}| ≤ n! * Hmax^n`
  rw [Matrix.det_apply]
  calc
    (∑ σ : Equiv.Perm (Fin n), Equiv.Perm.sign σ • ∏ i : Fin n, clearedIntH cd (σ i) i).natAbs
      ≤ ∑ σ : Equiv.Perm (Fin n), (Equiv.Perm.sign σ • ∏ i : Fin n, clearedIntH cd (σ i) i).natAbs :=
        Int.natAbs_sum_le ..
    _ ≤ ∑ _σ : Equiv.Perm (Fin n), Hmax ^ n := by
        refine Finset.sum_le_sum fun σ _ => ?_
        have hsign : (Equiv.Perm.sign σ • ∏ i : Fin n, clearedIntH cd (σ i) i).natAbs =
            (∏ i : Fin n, clearedIntH cd (σ i) i).natAbs := by
          rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
        rw [hsign]
        have hprod_abs : (∏ i : Fin n, clearedIntH cd (σ i) i).natAbs =
            ∏ i : Fin n, (clearedIntH cd (σ i) i).natAbs := by
          clear hentry
          induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
          | empty => simp
          | insert a s ha ih => rw [Finset.prod_insert ha, Finset.prod_insert ha, Int.natAbs_mul, ih]
        rw [hprod_abs]
        calc
          ∏ i : Fin n, (clearedIntH cd (σ i) i).natAbs
            ≤ ∏ _i : Fin n, Hmax := Finset.prod_le_prod fun i _ => hentry (σ i) i
          _ = Hmax ^ n := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    _ = Nat.factorial n * Hmax ^ n := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, smul_eq_mul]

/-- Section 9 (v1.1.0) divisibility & Newton projection/Hessian integer clearing:
for every `i, j : Fin m`, `p_i * p_j ∣ D_H`, hence `(det H̃) · Π_{i,j} ∈ ℤ` for all `i, j`,
and `16 · D_H · (det H̃)^2 · ∇²Ψ(z)` is an exact integer matrix! -/
theorem section9_newton_clearing {n m : ℕ} {K : Polytope n m} {z : Fin n → ℝ}
    (hz : InIntPolytope K z) (cd : JointClearingData K z) :
    (∀ i j : Fin m, cd.p i * cd.p j ∣ clearedDenom cd) ∧
    (∀ i j : Fin m, ∃ zPi : ℤ,
      ((clearedIntH cd).det : ℝ) * projPi K z i j = (zPi : ℝ)) ∧
    ∃ HhessInt : Matrix (Fin n) (Fin n) ℤ,
      ∀ r s : Fin n,
        16 * (clearedDenom cd : ℝ) * ((clearedIntH cd).det : ℝ) ^ 2 *
          (∑ i : Fin m, (3 * lev K z i + lam) * scaledA K z i r * scaledA K z i s -
           2 * ∑ i : Fin m, ∑ j : Fin m, (projPi K z i j) ^ 2 * scaledA K z i r * scaledA K z j s) =
          (HhessInt r s : ℝ) := by
  have hdiv : ∀ i j : Fin m, cd.p i * cd.p j ∣ clearedDenom cd := by
    intro i j
    unfold clearedDenom
    by_cases hij : i = j
    · subst hij
      rw [← sq]
      exact Finset.dvd_prod_of_mem (fun k => (cd.p k) ^ 2) (Finset.mem_univ i)
    · have h1 : (cd.p i) ^ 2 * (cd.p j) ^ 2 ∣ ∏ k : Fin m, (cd.p k) ^ 2 := by
        rw [← Finset.mul_prod_erase Finset.univ (fun k => (cd.p k) ^ 2) (Finset.mem_univ i)]
        have hjmem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩
        rw [← Finset.mul_prod_erase (Finset.univ.erase i) (fun k => (cd.p k) ^ 2) hjmem, ← mul_assoc]
        exact dvd_mul_right _ _
      exact dvd_trans ⟨cd.p i * cd.p j, by ring⟩ h1
  have hclr := joint_row_slack_clearing hz cd
  -- For each `i, j`, `(det H̃) * Π_{i,j} = (D_H / (p_i p_j)) * c_iᵀ adj(H̃) c_j ∈ ℤ`
  have hPi_int : ∀ i j : Fin m, ∃ zPi : ℤ,
      ((clearedIntH cd).det : ℝ) * projPi K z i j = (zPi : ℝ) := by
    intro i j
    rcases hdiv i j with ⟨qij, hqij⟩
    let quadInt : ℤ := ∑ r : Fin n, ∑ s : Fin n, cd.c i r * Matrix.adjugate (clearedIntH cd) r s * cd.c j s
    refine ⟨qij * quadInt, ?_⟩
    have hA_eq : ∀ k : Fin m, ∀ r : Fin n, scaledA K z k r = (cd.c k r : ℝ) / (cd.p k : ℝ) := by
      intro k r
      unfold scaledA
      have h2q : (2 : ℝ) ^ (cd.q k) ≠ 0 := by positivity
      have hs : slack K z k ≠ 0 := ne_of_gt (slack_pos hz k)
      rw [cd.c_eq k r, cd.p_eq k]
      field_simp [h2q, hs]
    have hPi_exp : projPi K z i j =
        ∑ r : Fin n, ∑ s : Fin n, scaledA K z i r * (metricH K z)⁻¹ r s * scaledA K z j s := by
      simp only [projPi, Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
    rw [hPi_exp, Finset.mul_sum]
    have hinv_entry : ∀ r s : Fin n, ((clearedIntH cd).det : ℝ) * (metricH K z)⁻¹ r s =
        (clearedDenom cd : ℝ) * ((Matrix.adjugate (clearedIntH cd) r s : ℤ) : ℝ) := fun r s => by
      have := congrFun (congrFun hclr.2.2.2.2 r) s
      simpa [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul] using this
    have hpi_ne : (cd.p i : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt (cd.p_pos i))
    have hpj_ne : (cd.p j : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt (cd.p_pos j))
    have hDH_eq : (clearedDenom cd : ℝ) = (cd.p i : ℝ) * (cd.p j : ℝ) * (qij : ℝ) := by
      exact_mod_cast hqij
    calc
      ∑ r : Fin n, ((clearedIntH cd).det : ℝ) *
          ∑ s : Fin n, scaledA K z i r * (metricH K z)⁻¹ r s * scaledA K z j s
        = ∑ r : Fin n, ∑ s : Fin n,
            (qij : ℝ) * ((cd.c i r : ℝ) * ((Matrix.adjugate (clearedIntH cd) r s : ℤ) : ℝ) * (cd.c j s : ℝ)) := by
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [hA_eq i r, hA_eq j s]
          have hmove : ((clearedIntH cd).det : ℝ) *
              ((cd.c i r : ℝ) / (cd.p i : ℝ) * (metricH K z)⁻¹ r s * ((cd.c j s : ℝ) / (cd.p j : ℝ))) =
              ((cd.c i r : ℝ) * (((clearedIntH cd).det : ℝ) * (metricH K z)⁻¹ r s) * (cd.c j s : ℝ)) /
                ((cd.p i : ℝ) * (cd.p j : ℝ)) := by field_simp [hpi_ne, hpj_ne]
          rw [hmove, hinv_entry r s, hDH_eq]
          field_simp [hpi_ne, hpj_ne]
      _ = ((qij * quadInt : ℤ) : ℝ) := by
          dsimp only [quadInt]; push_cast; simp_rw [Finset.mul_sum]
  refine ⟨hdiv, hPi_int, ?_⟩
  -- Choose `zPi i j` cleanly via `Classical.choose` to assemble `HhessInt`
  let zPi : Fin m → Fin m → ℤ := fun i j => Classical.choose (hPi_int i j)
  have hzPi : ∀ i j : Fin m, ((clearedIntH cd).det : ℝ) * projPi K z i j = (zPi i j : ℝ) :=
    fun i j => Classical.choose_spec (hPi_int i j)
  let qDiv : Fin m → Fin m → ℤ := fun i j => Classical.choose (hdiv i j)
  have hqDiv : ∀ i j : Fin m, clearedDenom cd = cd.p i * cd.p j * qDiv i j :=
    fun i j => Classical.choose_spec (hdiv i j)
  let dInt : ℤ := (clearedIntH cd).det
  let HhessInt : Matrix (Fin n) (Fin n) ℤ := fun r s =>
    (∑ i : Fin m, (48 * zPi i i * dInt + dInt ^ 2) * qDiv i i * cd.c i r * cd.c i s) -
    32 * ∑ i : Fin m, ∑ j : Fin m, (zPi i j) ^ 2 * qDiv i j * cd.c i r * cd.c j s
  refine ⟨HhessInt, fun r s => ?_⟩
  have hA_eq : ∀ k : Fin m, ∀ t : Fin n, scaledA K z k t = (cd.c k t : ℝ) / (cd.p k : ℝ) := by
    intro k t
    unfold scaledA
    have h2q : (2 : ℝ) ^ (cd.q k) ≠ 0 := by positivity
    have hs : slack K z k ≠ 0 := ne_of_gt (slack_pos hz k)
    rw [cd.c_eq k t, cd.p_eq k]
    field_simp [h2q, hs]
  have hterm1 : 16 * (clearedDenom cd : ℝ) * (dInt : ℝ) ^ 2 *
      ∑ i : Fin m, (3 * lev K z i + lam) * scaledA K z i r * scaledA K z i s =
      ((∑ i : Fin m, (48 * zPi i i * dInt + dInt ^ 2) * qDiv i i * cd.c i r * cd.c i s : ℤ) : ℝ) := by
    rw [Finset.mul_sum]; push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    have hpi_ne : (cd.p i : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt (cd.p_pos i))
    have hDH : (clearedDenom cd : ℝ) = (cd.p i : ℝ) * (cd.p i : ℝ) * (qDiv i i : ℝ) := by
      exact_mod_cast hqDiv i i
    have hlev : (dInt : ℝ) * lev K z i = (zPi i i : ℝ) := hzPi i i
    rw [hA_eq i r, hA_eq i s, hDH]
    unfold lam
    have hmul : 16 * ((cd.p i : ℝ) * (cd.p i : ℝ) * (qDiv i i : ℝ)) * (dInt : ℝ) ^ 2 *
        ((3 * lev K z i + 1 / 16) * ((cd.c i r : ℝ) / (cd.p i : ℝ)) * ((cd.c i s : ℝ) / (cd.p i : ℝ))) =
        (48 * ((dInt : ℝ) * lev K z i) * (dInt : ℝ) + (dInt : ℝ) ^ 2) *
          (qDiv i i : ℝ) * (cd.c i r : ℝ) * (cd.c i s : ℝ) := by
      field_simp [hpi_ne]; ring
    rw [hmul, hlev]
  have hterm2 : 16 * (clearedDenom cd : ℝ) * (dInt : ℝ) ^ 2 *
      (2 * ∑ i : Fin m, ∑ j : Fin m, (projPi K z i j) ^ 2 * scaledA K z i r * scaledA K z j s) =
      ((32 * ∑ i : Fin m, ∑ j : Fin m, (zPi i j) ^ 2 * qDiv i j * cd.c i r * cd.c j s : ℤ) : ℝ) := by
    rw [← mul_assoc]; push_cast
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hpi_ne : (cd.p i : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt (cd.p_pos i))
    have hpj_ne : (cd.p j : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt (cd.p_pos j))
    have hDH : (clearedDenom cd : ℝ) = (cd.p i : ℝ) * (cd.p j : ℝ) * (qDiv i j : ℝ) := by
      exact_mod_cast hqDiv i j
    have hpi := hzPi i j
    rw [hA_eq i r, hA_eq j s, hDH]
    have hmul : 16 * ((cd.p i : ℝ) * (cd.p j : ℝ) * (qDiv i j : ℝ)) * (dInt : ℝ) ^ 2 * 2 *
        (projPi K z i j ^ 2 * ((cd.c i r : ℝ) / (cd.p i : ℝ)) * ((cd.c j s : ℝ) / (cd.p j : ℝ))) =
        32 * (((dInt : ℝ) * projPi K z i j) ^ 2 * (qDiv i j : ℝ) * (cd.c i r : ℝ) * (cd.c j s : ℝ)) := by
      field_simp [hpi_ne, hpj_ne]; ring
    rw [hmul, hpi]
  dsimp only [HhessInt]
  rw [mul_sub, hterm1, hterm2]
  push_cast
  rfl

/-! ### Lemma 19 (`lem:certgap`) & Proposition 20 (`prop:shortcut`) -/

/-- Auxiliary lower bound `L(t) ≥ t² / 4` on `t ∈ [0, 1]`. -/
lemma LAux_ge_quarter_sq {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    t ^ 2 / 4 ≤ LAux t := by
  let f : ℝ → ℝ := fun s => LAux s - s ^ 2 / 4
  have hf_deriv : ∀ s ∈ Set.Icc (0 : ℝ) t, HasDerivAt f (s * (1 - s) / (2 * (1 + s))) s := by
    intro s hs
    have h1s : 0 < 1 + s := by linarith [hs.1]
    have hdL : HasDerivAt LAux (s / (1 + s)) s := by
      have hlog : HasDerivAt (fun x : ℝ => Real.log (1 + x)) (1 / (1 + s)) s := by
        simpa using ((hasDerivAt_id' s).const_add 1).log (ne_of_gt h1s)
      have heq : LAux = fun u => u - Real.log (1 + u) := rfl
      rw [heq]
      convert (hasDerivAt_id' s).fun_sub hlog using 1
      field_simp [ne_of_gt h1s]; ring
    have hdq : HasDerivAt (fun x => x ^ 2 / 4) (s / 2) s := by
      convert (hasDerivAt_pow 2 s).div_const 4 using 1; ring
    convert hdL.fun_sub hdq using 1
    field_simp [ne_of_gt h1s]; ring
  have h0 : f 0 = 0 := by simp [f, LAux]
  by_cases ht : t = 0
  · subst ht; simp [LAux]
  · have htpos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm ht)
    have hcont : ContinuousOn f (Set.Icc 0 t) :=
      fun s hs => (hf_deriv s hs).continuousAt.continuousWithinAt
    have hdiff : DifferentiableOn ℝ f (Set.Ioo 0 t) :=
      fun s hs => (hf_deriv s ⟨le_of_lt hs.1, le_of_lt hs.2⟩).differentiableAt.differentiableWithinAt
    rcases exists_deriv_eq_slope f htpos hcont hdiff with ⟨c, hc, hslope⟩
    rw [(hf_deriv c ⟨le_of_lt hc.1, le_of_lt hc.2⟩).deriv] at hslope
    have hnn : 0 ≤ c * (1 - c) / (2 * (1 + c)) := by
      have hc0 : 0 < c := hc.1
      have h1 : 0 ≤ 1 - c := by linarith [hc.2]
      have h2 : 0 < 2 * (1 + c) := by linarith [hc.1]
      positivity
    rw [hslope, h0, sub_zero, sub_zero] at hnn
    rcases div_nonneg_iff.mp hnn with ⟨h1, _⟩ | ⟨_, h2⟩
    · dsimp only [f] at h1; linarith
    · linarith

/-- Lemma 19 (`lem:certgap`): At any certified center `w ∈ int(K)`,
`0 ≤ Ψ(w) - Φ ≤ τ² / λ`. -/
theorem lem_certgap {n m : ℕ} {K : Polytope n m} {w : Fin n → ℝ}
    (hw : IsCertifiedCenter K w) :
    0 ≤ psi K w - phiMin K ∧ psi K w - phiMin K ≤ tau ^ 2 / lam := by
  refine ⟨sub_nonneg.mpr (phiMin_le hw.1), ?_⟩
  suffices hlb : ∀ y : Fin n → ℝ, InIntPolytope K y → psi K w - tau ^ 2 / lam ≤ psi K y by
    have := le_phiMin hlb
    linarith
  intro y hy
  have hold := lem_oldbar hw hy
  let p := (scaledA K w).mulVec (y - w)
  let t := metricNorm K w (y - w)
  have ht_nn : 0 ≤ t := Real.sqrt_nonneg _
  have hL_le : LAux t ≤ ∑ i : Fin m, phiAux (p i) := by
    by_cases hm0 : m = 0
    · subst hm0; simpa using hold.2.2 0 (le_refl 0) (fun i => Fin.elim0 i) (Or.inl rfl)
    · have hne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, Nat.pos_of_ne_zero hm0⟩, Finset.mem_univ _⟩
      rcases Finset.exists_max_image Finset.univ p hne with ⟨i0, _, hi0⟩
      by_cases hpos : 0 ≤ p i0
      · have h := hold.2.2 (p i0) hpos (fun i => hi0 i (Finset.mem_univ i)) (Or.inr ⟨i0, rfl⟩)
        have hqnn : 0 ≤ (p i0) ^ 3 / 3 + (p i0) ^ 4 / 4 := by positivity
        linarith
      · simpa using hold.2.2 0 (le_refl 0) (fun i => le_trans (hi0 i (Finset.mem_univ i)) (by linarith)) (Or.inl rfl)
  have hlam_pos : (0 : ℝ) < lam := by unfold lam; norm_num
  have hbase : lam * LAux t - tau * t ≤ psi K y - psi K w := by
    have := mul_le_mul_of_nonneg_left hL_le (le_of_lt hlam_pos)
    linarith [hold.2.1]
  have hmin_ge : -(tau ^ 2 / lam) ≤ lam * LAux t - tau * t := by
    by_cases ht1 : t ≤ 1
    · have hq := LAux_ge_quarter_sq ht_nn ht1
      have h1 : (lam / 4) * t ^ 2 - tau * t ≤ lam * LAux t - tau * t := by nlinarith
      have hsq : 0 ≤ (lam / 4) * (t - 2 * tau / lam) ^ 2 := by positivity
      have hexp : (lam / 4) * t ^ 2 - tau * t = (lam / 4) * (t - 2 * tau / lam) ^ 2 - tau ^ 2 / lam := by
        field_simp [ne_of_gt hlam_pos]; ring
      linarith
    · push Not at ht1
      -- On `t ≥ 1`, `g(s) = λ L(s) - τ s` has `g'(s) = λ s / (1 + s) - τ ≥ λ / 2 - τ > 0`
      let g : ℝ → ℝ := fun s => lam * LAux s - tau * s
      have hg_deriv : ∀ s : ℝ, 1 ≤ s → HasDerivAt g (lam * (s / (1 + s)) - tau) s := by
        intro s hs
        have h1s : 0 < 1 + s := by linarith
        have hdL : HasDerivAt LAux (s / (1 + s)) s := by
          have hlog : HasDerivAt (fun x : ℝ => Real.log (1 + x)) (1 / (1 + s)) s := by
            simpa using ((hasDerivAt_id' s).const_add 1).log (ne_of_gt h1s)
          have heq : LAux = fun u => u - Real.log (1 + u) := rfl
          rw [heq]
          convert (hasDerivAt_id' s).fun_sub hlog using 1
          field_simp [ne_of_gt h1s]; ring
        have hd2 : HasDerivAt (fun x : ℝ => tau * x) tau s := by simpa using (hasDerivAt_id' s).const_mul tau
        exact (hdL.const_mul lam).fun_sub hd2
      have hcont : ContinuousOn g (Set.Icc 1 t) :=
        fun s hs => (hg_deriv s hs.1).continuousAt.continuousWithinAt
      have hdiff : DifferentiableOn ℝ g (Set.Ioo 1 t) :=
        fun s hs => (hg_deriv s (le_of_lt hs.1)).differentiableAt.differentiableWithinAt
      rcases exists_deriv_eq_slope g ht1 hcont hdiff with ⟨c, hc, hslope⟩
      rw [(hg_deriv c (le_of_lt hc.1)).deriv] at hslope
      have hpos_d : 0 ≤ lam * (c / (1 + c)) - tau := by
        have h12 : (1 / 2 : ℝ) ≤ c / (1 + c) := by
          rw [div_le_div_iff₀ (by norm_num) (by linarith [hc.1])]; linarith [hc.1]
        unfold lam tau; linarith
      rw [hslope] at hpos_d
      have hgt : g 1 ≤ g t := by
        rcases div_nonneg_iff.mp hpos_d with ⟨h1, _⟩ | ⟨_, h2⟩
        · linarith
        · linarith
      have hg1 : -(tau ^ 2 / lam) ≤ g 1 := by
        dsimp only [g]
        have h1 := LAux_ge_quarter_sq (by norm_num : (0 : ℝ) ≤ 1) (le_refl 1)
        unfold lam tau; linarith
      exact le_trans hg1 hgt
  linarith

/-- Proposition 20 (`prop:shortcut`): Soundness of certified shortcut insertions.
If `ρ ∈ [δ/4, 6]` preserves (I1)–(I2) and a certified center `w ∈ int(K_+)` satisfies
`32 * Q_{K_+}(w) ≥ 33 * Q_K(z)`, then `Φ_+ ≥ Φ + 1 / 1024`. -/
theorem prop_shortcut {n m k : ℕ} {K : Polytope n m} {P : BlockPartition n k}
    {f : Finset (Fin n) → ℝ} {z w b : Fin n → ℝ} {δ ρ : ℝ}
    (hz : IsCertifiedCenter K z) (hinv : InvMin K P f)
    (hδ0 : 0 < δ) (hρ_ge : δ / 4 ≤ ρ)
    (hb_l1 : ∑ r : Fin n, |b r| ≤ 1)
    (hb_min : ∀ S : Finset (Fin n), IsMinimizer f S → dotProduct b (chi S) ≤ δ / 32)
    (hw : IsCertifiedCenter (insertRow K b ρ (by linarith) hb_l1) w)
    (hQ : 33 * scoreQ K z ≤ 32 * scoreQ (insertRow K b ρ (by linarith) hb_l1) w) :
    let Kplus := insertRow K b ρ (by linarith) hb_l1
    InvMin Kplus P f ∧ phiMin K + 1 / 1024 ≤ phiMin Kplus := by
  intro Kplus
  have hinvPlus : InvMin Kplus P f := by
    intro S hS
    refine ⟨?_, (hinv S hS).2⟩
    intro i
    refine Fin.lastCases ?_ ?_ i
    · simp only [Kplus, insertRow, Fin.snoc_last]; linarith [hb_min S hS]
    · intro j; simp only [Kplus, insertRow, Fin.snoc_castSucc]; exact (hinv S hS).1 j
  refine ⟨hinvPlus, ?_⟩
  have hQz := scoreQ_pos hz.1
  have hQw := scoreQ_pos hw.1
  have hrat : (1 + 1 / 32 : ℝ) ≤ scoreQ Kplus w / scoreQ K z := by
    rw [le_div_iff₀ hQz]; linarith
  have hlog_ge : (1 / 33 : ℝ) ≤ Real.log (scoreQ Kplus w / scoreQ K z) := by
    have h1 := log_one_add_ge_div (by norm_num : (0 : ℝ) ≤ 1 / 32)
    have h2 := Real.log_le_log (by norm_num) hrat
    norm_num at h1; linarith
  rw [Real.log_div (ne_of_gt hQw) (ne_of_gt hQz), log_scoreQ_eq hw.1, log_scoreQ_eq hz.1] at hlog_ge
  have hgap := (lem_certgap hw).2
  have hphi_z : phiMin K ≤ psi K z := phiMin_le hz.1
  unfold lam tau at hgap
  linarith

/-! ### Proposition 21 (`prop:harvey`): Harvey's `Ω(n² / log n)` Lower Bound for All Minimizers -/

lemma harveyCut_submodular (n : ℕ) (E : Finset (Fin (n / 2) × Fin (n - n / 2))) :
    IsSubmodular (harveyCut n E) := by
  intro A B
  unfold harveyCut harveyCutNat
  -- Sum of indicator functions `1_{u ∈ S, v ∉ S}` over `e ∈ E`
  have hcard : ∀ S : Finset (Fin n),
      ((E.filter (fun e => (⟨e.1.val, by omega⟩ : Fin n) ∈ S ∧
        (⟨n / 2 + e.2.val, by omega⟩ : Fin n) ∉ S)).card : ℝ) =
      ∑ e ∈ E, (if (⟨e.1.val, by omega⟩ : Fin n) ∈ S ∧
        (⟨n / 2 + e.2.val, by omega⟩ : Fin n) ∉ S then (1 : ℝ) else 0) := by
    intro S; rw [Finset.sum_boole]
  rw [hcard, hcard, hcard, hcard, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun e _ => ?_
  by_cases huA : (⟨e.1.val, by omega⟩ : Fin n) ∈ A <;>
  by_cases hvA : (⟨n / 2 + e.2.val, by omega⟩ : Fin n) ∈ A <;>
  by_cases huB : (⟨e.1.val, by omega⟩ : Fin n) ∈ B <;>
  by_cases hvB : (⟨n / 2 + e.2.val, by omega⟩ : Fin n) ∈ B <;>
  simp [huA, hvA, huB, hvB, Finset.mem_union, Finset.mem_inter]

/-- Injectivity of the minimizing family map `E ↦ {S | IsMinimizer (harveyCut n E) S}`! -/
theorem harveyCut_minimizers_injective (n : ℕ) :
    Function.Injective (fun E : Finset (Fin (n / 2) × Fin (n - n / 2)) =>
      Finset.univ.filter (fun S : Finset (Fin n) => harveyCutNat n E S = 0)) := by
  intro E₁ E₂ hEq
  ext ⟨u, v⟩
  let uFin : Fin n := ⟨u.val, by omega⟩
  let vFin : Fin n := ⟨n / 2 + v.val, by omega⟩
  -- For any `E`, `(u, v) ∈ E` iff EVERY `S` with `harveyCutNat n E S = 0` and `uFin ∈ S` satisfies `vFin ∈ S`!
  have hchar : ∀ (E : Finset (Fin (n / 2) × Fin (n - n / 2))),
      (u, v) ∈ E ↔
        ∀ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => harveyCutNat n E S = 0),
          uFin ∈ S → vFin ∈ S := by
    intro E
    constructor
    · intro huv S hS huS
      have h0 : harveyCutNat n E S = 0 := (Finset.mem_filter.mp hS).2
      by_contra hvnot
      have hmem : (u, v) ∈ E.filter (fun e =>
          (⟨e.1.val, by omega⟩ : Fin n) ∈ S ∧ (⟨n / 2 + e.2.val, by omega⟩ : Fin n) ∉ S) :=
        Finset.mem_filter.mpr ⟨huv, huS, hvnot⟩
      have hpos : 0 < harveyCutNat n E S := Finset.card_pos.mpr ⟨(u, v), hmem⟩
      omega
    · intro hall
      -- Test `S = {uFin} ∪ {⟨n/2 + w.val, _⟩ | (u, w) ∈ E}`
      let S : Finset (Fin n) := insert uFin ((E.filter (fun e => e.1 = u)).image
        (fun e => (⟨n / 2 + e.2.val, by omega⟩ : Fin n)))
      have hS0 : harveyCutNat n E S = 0 := by
        unfold harveyCutNat
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro e he
        rintro ⟨he1, he2⟩
        have he1_eq : e.1 = u := by
          simp only [S, Finset.mem_insert, Finset.mem_image, Finset.mem_filter] at he1
          rcases he1 with h1 | ⟨e', _, h2⟩
          · exact Fin.ext (by have := congrArg Fin.val h1; dsimp [uFin] at this; omega)
          · exfalso; have := congrArg Fin.val h2; dsimp at this; omega
        apply he2
        exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr ⟨he, he1_eq⟩, rfl⟩)
      have hvS : vFin ∈ S := hall S (Finset.mem_filter.mpr ⟨Finset.mem_univ S, hS0⟩) (Finset.mem_insert_self ..)
      simp only [S, Finset.mem_insert, Finset.mem_image, Finset.mem_filter] at hvS
      rcases hvS with h1 | ⟨e', ⟨he'E, he'1⟩, h2⟩
      · exfalso; have := congrArg Fin.val h1; dsimp [uFin, vFin] at this; omega
      · have he'2 : e'.2 = v := Fin.ext (by have := congrArg Fin.val h2; dsimp [vFin] at this; omega)
        have : e' = (u, v) := Prod.ext he'1 he'2
        exact this ▸ he'E
  dsimp only at hEq
  rw [hchar E₁, hchar E₂, hEq]

lemma oracleDecisionTree_outputs_card_le {n V : ℕ} {α : Type} [DecidableEq α] :
    ∀ {d : ℕ} (T : OracleDecisionTree n V α d), T.outputs.card ≤ V ^ d
  | 0, .leaf _ => by simp [OracleDecisionTree.outputs]
  | d + 1, .branch _ next => by
    simp only [OracleDecisionTree.outputs]
    calc
      (Finset.univ.biUnion fun v : Fin V => (next v).outputs).card
        ≤ ∑ v : Fin V, (next v).outputs.card := Finset.card_biUnion_le
      _ ≤ ∑ _v : Fin V, V ^ d := Finset.sum_le_sum fun v _ => oracleDecisionTree_outputs_card_le (next v)
      _ = V ^ (d + 1) := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, pow_succ']

lemma oracleDecisionTree_eval_mem_outputs {n V : ℕ} {α : Type} [DecidableEq α] :
    ∀ {d : ℕ} (T : OracleDecisionTree n V α d) (O : Finset (Fin n) → Fin V),
      T.eval O ∈ T.outputs
  | 0, .leaf out, _ => Finset.mem_singleton_self out
  | _d + 1, .branch q next, O =>
    Finset.mem_biUnion.mpr ⟨O q, Finset.mem_univ _, oracleDecisionTree_eval_mem_outputs (next (O q)) O⟩

/-- Proposition 21 (`prop:harvey`): Harvey's query lower bound for recovering ALL minimizers
of an `n`-element submodular function (`p = ⌊n/2⌋ · ⌈n/2⌉ = ⌊n²/4⌋`):
1. Every deterministic depth-`d` decision tree recovering the minimizing family of all `harveyCut n E`
   satisfies `2^p ≤ (p + 1)^d`;
2. Every finite probability distribution over depth-`d` decision trees succeeding with probability
   `≥ 2/3` on every `harveyCut n E` satisfies `(2/3) * 2^p ≤ (p + 1)^d`! -/
theorem prop_harvey (n d : ℕ) :
    let p := (n / 2) * (n - n / 2)
    let oracleOf (E : Finset (Fin (n / 2) × Fin (n - n / 2))) : Finset (Fin n) → Fin (p + 1) :=
      fun S => ⟨harveyCutNat n E S, Nat.lt_succ_of_le (by
        unfold harveyCutNat
        calc (E.filter _).card ≤ E.card := Finset.card_filter_le ..
          _ ≤ (Finset.univ : Finset (Fin (n / 2) × Fin (n - n / 2))).card := Finset.card_le_card (Finset.subset_univ E)
          _ = p := by simp [p])⟩
    let minFam (E : Finset (Fin (n / 2) × Fin (n - n / 2))) : Finset (Finset (Fin n)) :=
      Finset.univ.filter (fun S => harveyCutNat n E S = 0)
    (∀ E, IsSubmodular (harveyCut n E) ∧ minVal (harveyCut n E) = 0 ∧
      ∀ S, IsMinimizer (harveyCut n E) S ↔ S ∈ minFam E) ∧
    (∀ T : OracleDecisionTree n (p + 1) (Finset (Finset (Fin n))) d,
      (∀ E, T.eval (oracleOf E) = minFam E) → 2 ^ p ≤ (p + 1) ^ d) ∧
    (∀ (k : ℕ) (w : Fin k → ℝ) (trees : Fin k → OracleDecisionTree n (p + 1) (Finset (Finset (Fin n))) d),
      (∀ i, 0 ≤ w i) → (∑ i : Fin k, w i = 1) →
      (∀ E, (2 / 3 : ℝ) ≤ ∑ i : Fin k, if (trees i).eval (oracleOf E) = minFam E then w i else 0) →
      (2 / 3 : ℝ) * (2 : ℝ) ^ p ≤ ((p + 1 : ℕ) : ℝ) ^ d) := by
  intro p oracleOf minFam
  -- Number of edge sets `E` is `2^p`
  have hcardE : Fintype.card (Finset (Fin (n / 2) × Fin (n - n / 2))) = 2 ^ p := by
    rw [Fintype.card_finset, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  -- Each single deterministic tree answers correctly on at most `(p + 1)^d` edge sets `E`!
  have hsingle_tree : ∀ T : OracleDecisionTree n (p + 1) (Finset (Finset (Fin n))) d,
      (Finset.univ.filter (fun E => T.eval (oracleOf E) = minFam E)).card ≤ (p + 1) ^ d := by
    intro T
    let good := Finset.univ.filter (fun E => T.eval (oracleOf E) = minFam E)
    have himg : good.image minFam ⊆ T.outputs := by
      intro Y hY
      rcases Finset.mem_image.mp hY with ⟨E, hE, rfl⟩
      rw [← (Finset.mem_filter.mp hE).2]
      exact oracleDecisionTree_eval_mem_outputs T (oracleOf E)
    calc
      good.card = (good.image minFam).card :=
        (Finset.card_image_of_injective good (harveyCut_minimizers_injective n)).symm
      _ ≤ T.outputs.card := Finset.card_le_card himg
      _ ≤ (p + 1) ^ d := oracleDecisionTree_outputs_card_le T
  refine ⟨?_, ?_, ?_⟩
  · intro E
    have hsm := harveyCut_submodular n E
    have h0 : harveyCut n E ∅ = 0 := by simp [harveyCut, harveyCutNat]
    have hnn : ∀ S, 0 ≤ harveyCut n E S := fun S => Nat.cast_nonneg _
    have hmin0 : minVal (harveyCut n E) = 0 := by
      apply le_antisymm
      · exact h0 ▸ minVal_le (harveyCut n E) ∅
      · rcases exists_minimizer (harveyCut n E) with ⟨S, _, hS⟩
        exact hS ▸ hnn S
    refine ⟨hsm, hmin0, fun S => ?_⟩
    rw [isMinimizer_iff_eq_minVal, hmin0]
    simp [minFam, harveyCut]
  · intro T hTall
    have hgood : Finset.univ.filter (fun E => T.eval (oracleOf E) = minFam E) = Finset.univ := by
      ext E; simp [hTall E]
    have hle := hsingle_tree T
    rw [hgood, Finset.card_univ, hcardE] at hle
    exact hle
  · intro k w trees hw_nn hw_sum hsucc
    -- Double-count `∑_E ∑_i 1_{tree_i succeeds on E} w_i`!
    have hL : (2 / 3 : ℝ) * (2 : ℝ) ^ p ≤
        ∑ E : Finset (Fin (n / 2) × Fin (n - n / 2)),
          ∑ i : Fin k, if (trees i).eval (oracleOf E) = minFam E then w i else 0 := by
      calc
        (2 / 3 : ℝ) * (2 : ℝ) ^ p
          = ∑ _E : Finset (Fin (n / 2) × Fin (n - n / 2)), (2 / 3 : ℝ) := by
            rw [Finset.sum_const, Finset.card_univ, hcardE, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, mul_comm]
        _ ≤ ∑ E : Finset (Fin (n / 2) × Fin (n - n / 2)),
            ∑ i : Fin k, if (trees i).eval (oracleOf E) = minFam E then w i else 0 :=
            Finset.sum_le_sum fun E _ => hsucc E
    have hR : (∑ E : Finset (Fin (n / 2) × Fin (n - n / 2)),
          ∑ i : Fin k, (if (trees i).eval (oracleOf E) = minFam E then w i else 0)) ≤
        ((p + 1 : ℕ) : ℝ) ^ d := by
      rw [Finset.sum_comm]
      calc
        ∑ i : Fin k, ∑ E : Finset (Fin (n / 2) × Fin (n - n / 2)),
            (if (trees i).eval (oracleOf E) = minFam E then w i else 0)
          = ∑ i : Fin k, ((Finset.univ.filter (fun E => (trees i).eval (oracleOf E) = minFam E)).card : ℝ) * w i := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ i : Fin k, (((p + 1 : ℕ) : ℝ) ^ d) * w i := by
            refine Finset.sum_le_sum fun i _ => ?_
            have hleR : ((Finset.univ.filter (fun E => (trees i).eval (oracleOf E) = minFam E)).card : ℝ) ≤
                ((p + 1 : ℕ) : ℝ) ^ d := by exact_mod_cast hsingle_tree (trees i)
            exact mul_le_mul_of_nonneg_right hleR (hw_nn i)
        _ = ((p + 1 : ℕ) : ℝ) ^ d * ∑ i : Fin k, w i := (Finset.mul_sum ..).symm
        _ = ((p + 1 : ℕ) : ℝ) ^ d := by rw [hw_sum, mul_one]
    exact le_trans hL hR

/-! ### Exact Rational Constant Inequalities from `verify.py` (`constants()`) -/

/-- All exact rational constant bounds checked in `verify.py`'s `constants()`,
proved algebraically over `ℚ` (matching Lemmas 6, 12, 13, 14, 20 and v1.1.0 progress checks). -/
theorem verify_py_exact_constants :
    let exp4 : ℚ → ℚ := fun x => 1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24
    let pen : ℚ := tauQ + lamQ * etaQ / 2
    let b1 : ℚ := lamQ * (3 / 4 - 7 / 10) - pen
    let b2 : ℚ := lamQ * (-(38 / 1000) + 1 / 24 + 1 / 64) - pen
    let b3 : ℚ := 1 / 290 - lamQ * (38 / 1000) - pen
    (2 < exp4 (7 / 10)) ∧
    (4 / 3 < exp4 (288 / 1000)) ∧
    (1 / 1024 < min b1 (min b2 b3)) ∧
    (64 / 63 < 1 + 16 * min b1 (min b2 b3)) ∧
    (1 / 2 < 3 * (3 / 4 - tauQ / lamQ) - 14 / 10) ∧
    (3 * tauQ / lamQ + 1 / 2 + 3 / 4 < 2) ∧
    ((5 + lamQ) * (64 / 49) ≤ 8) ∧
    ((1 / 2 : ℚ) < 15 / 16 - 4 * (17 / 16) ^ 2 / 16) ∧
    (1 / 1024 < 1 / 528 - 2 * tauQ ^ 2 / lamQ) ∧
    (2 * (1 / 2 + lamQ) < 64 * (lamQ - tauQ)) := by
  intro exp4 pen b1 b2 b3
  dsimp only [exp4, pen, b1, b2, b3, lamQ, tauQ, etaQ]
  norm_num

/-! ### Auxiliary Arithmetic Operation Envelopes (Section 8 & Remark 18) -/

/-- Section 8 dense algebra & Remark 18 fast-matrix-multiplication operation envelopes:
if `k' ≤ C * n * log(n + 2)` and `m = 2n + k' ≤ (2 + C) * n * log(n + 2)` (for `n ≥ 2`),
then `(k' + 1) * (m * n^2) ≤ (C + 1) * (C + 2) * n^4 * (log(n + 2))^2`, and for any
matrix-multiplication exponent `ω' ≥ 2`,
`(k' + 1) * (m * n^{ω' - 1}) ≤ (C + 1) * (C + 2) * n^{ω' + 1} * (log(n + 2))^2`. -/
theorem arithmetic_operation_envelopes {n k' : ℕ} (hn : 2 ≤ n) {C : ℝ} (hC : 0 ≤ C)
    (hk' : (k' : ℝ) ≤ C * (n : ℝ) * Real.log ((n : ℝ) + 2)) :
    let m : ℝ := (2 * n + k' : ℕ)
    ((k' : ℝ) + 1) * (m * (n : ℝ) ^ 2) ≤
      (C + 1) * (C + 2) * (n : ℝ) ^ 4 * (Real.log ((n : ℝ) + 2)) ^ 2 ∧
    ∀ ω' : ℝ, 2 ≤ ω' →
      ((k' : ℝ) + 1) * (m * (n : ℝ) ^ (ω' - 1)) ≤
        (C + 1) * (C + 2) * (n : ℝ) ^ (ω' + 1) * (Real.log ((n : ℝ) + 2)) ^ 2 := by
  intro m
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hone_le_log : 1 ≤ Real.log ((n : ℝ) + 2) := by
    have he : Real.exp 1 < 4 := by have := Real.exp_one_lt_d9; linarith
    have h4 : (4 : ℝ) ≤ (n : ℝ) + 2 := by exact_mod_cast (by omega : 4 ≤ n + 2)
    have h := Real.log_le_log (Real.exp_pos 1) (le_trans (le_of_lt he) h4)
    rwa [Real.log_exp] at h
  have hk1 : (k' : ℝ) + 1 ≤ (C + 1) * (n : ℝ) * Real.log ((n : ℝ) + 2) := by nlinarith
  have hm_le : m ≤ (C + 2) * (n : ℝ) * Real.log ((n : ℝ) + 2) := by
    dsimp only [m]; push_cast; nlinarith
  have hprod : ((k' : ℝ) + 1) * m ≤
      (C + 1) * (C + 2) * (n : ℝ) ^ 2 * (Real.log ((n : ℝ) + 2)) ^ 2 := by
    have h1 := mul_le_mul hk1 hm_le (by dsimp only [m]; positivity) (by positivity)
    linarith [show ((C + 1) * (n : ℝ) * Real.log ((n : ℝ) + 2)) *
        ((C + 2) * (n : ℝ) * Real.log ((n : ℝ) + 2)) =
        (C + 1) * (C + 2) * (n : ℝ) ^ 2 * (Real.log ((n : ℝ) + 2)) ^ 2 by ring]
  refine ⟨?_, fun ω' _ => ?_⟩
  · have := mul_le_mul_of_nonneg_right hprod (sq_nonneg (n : ℝ))
    linarith [show (C + 1) * (C + 2) * (n : ℝ) ^ 2 * (Real.log ((n : ℝ) + 2)) ^ 2 * (n : ℝ) ^ 2 =
        (C + 1) * (C + 2) * (n : ℝ) ^ 4 * (Real.log ((n : ℝ) + 2)) ^ 2 by ring]
  · have hmul := mul_le_mul_of_nonneg_right hprod (Real.rpow_nonneg (le_of_lt hn_pos) (ω' - 1))
    have hrpow : (n : ℝ) ^ 2 * (n : ℝ) ^ (ω' - 1) = (n : ℝ) ^ (ω' + 1) := by
      rw [← Real.rpow_natCast (n : ℝ) 2, ← Real.rpow_add hn_pos]
      congr 1; norm_num; ring
    have heq : (C + 1) * (C + 2) * (n : ℝ) ^ 2 * (Real.log ((n : ℝ) + 2)) ^ 2 * (n : ℝ) ^ (ω' - 1) =
        (C + 1) * (C + 2) * (n : ℝ) ^ (ω' + 1) * (Real.log ((n : ℝ) + 2)) ^ 2 := by
      rw [← hrpow]; ring
    linarith

end StronglyPolySFM
