module

public import StronglyPolySFM.PotentialProgress
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# StronglyPolySFM.RationalRecentering

Section 6 of the manuscript:
- Lemma 13 (`lem:sublevel`): v1.1.0 concavity tangent line at `t = 1`
  (`log(1 + t) ≤ t / 2 + log 2 - 1/2 < t / 2 + 1/2`), sublevel bound eq. (17),
  initial barrier gap `Ψ_+(z) - Φ_+ < λ = 1/16`, sublevel localization `t < 3`,
  and uniform slack lower bound `s_i(y) > s_min = ρ_min / (32 (1 + B))` for all rows
  (both old rows and the new row);
- Proposition 14 (`prop:recenter`): rounding-error norm bound `‖e‖_M < τ / 512 ≤ d_0 / 16`,
  segment feasibility and `7/8` slack floor, local Hessian upper bound
  `∇²Ψ_+(y(θ)) ⪯ (324 / 49) M ⪯ 8 M`, second-order Taylor descent
  `Ψ_+(y + d + e) - Ψ_+(y) ≤ -(1/2) a d_0 ≤ -τ² / 64`, v1.1.0 exact rational descent
  inequality `1 - τ² / 4 < exp(-τ² / 4)`, and induction proving termination with a
  certified dyadic center in strictly fewer than `4 / τ²` non-halting steps.
-/

namespace StronglyPolySFM

open scoped BigOperators Matrix

/-! ### Lemma 13 (`lem:sublevel`): Sublevel-Set Localization & Slack Lower Bound -/

/-- v1.1.0 Section 6 concavity tangent line at `t = 1`:
`log(1 + t) ≤ t / 2 + log 2 - 1 / 2 < t / 2 + 1 / 2` for all `t ≥ 0`. -/
theorem log_one_add_le_tangent_one {t : ℝ} (ht : 0 ≤ t) :
    Real.log (1 + t) ≤ t / 2 + Real.log 2 - 1 / 2 ∧
    Real.log (1 + t) < t / 2 + 1 / 2 := by
  have h1 : Real.log ((1 + t) / 2) ≤ (1 + t) / 2 - 1 :=
    Real.log_le_sub_one_of_pos (by linarith)
  rw [Real.log_div (by linarith) (by norm_num)] at h1
  have hlt : Real.log 2 < 7 / 10 := log_two_lt_seven_tenths
  exact ⟨by linarith, by linarith⟩

/-- Auxiliary bound `exp (-3) > 1 / 32` (equivalently `exp 3 < 32`, from `log 2 > 3 / 5` or `exp 1 < 3`). -/
lemma one_div_32_lt_exp_neg_three : (1 / 32 : ℝ) < Real.exp (-3) := by
  have he : Real.exp 1 < 3 := by
    have h := Real.exp_one_lt_d9
    linarith
  have h3 : Real.exp 3 < 27 := by
    have heq : Real.exp 3 = (Real.exp 1) ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
    rw [heq]
    have hpos : 0 ≤ Real.exp 1 := le_of_lt (Real.exp_pos 1)
    have hpow : Real.exp 1 ^ 3 < (3 : ℝ) ^ 3 := pow_lt_pow_left₀ he hpos (by norm_num)
    exact lt_of_lt_of_eq hpow (by norm_num)
  have h32 : Real.exp 3 < 32 := by linarith
  rw [Real.exp_neg, one_div]
  exact inv_strictAnti₀ (Real.exp_pos 3) h32

/-- Lemma 13 (`lem:sublevel`): Initial barrier gap `< λ = 1/16`, sublevel radius `t < 3`,
and uniform slack lower bound `s_i(y) > ρ_min / (32 (1 + B))` across all `m + 1` rows of `K_+`. -/
theorem lem_sublevel {n m : ℕ} {K : Polytope n m} {b : Fin n → ℝ} {ρ u : ℝ}
    (hρ : 0 < ρ) (hb : ∑ r : Fin n, |b r| ≤ 1)
    {z : Fin n → ℝ} (hz : IsCertifiedCenter K z)
    (hu_pos : 0 < u) (hρ_eq : ρ = dotProduct b z + u)
    (hr_le : Real.sqrt (invMetricSq K z b) / u ≤ 1 / 4) :
    let Kplus := insertRow K b ρ hρ hb
    let r := Real.sqrt (invMetricSq K z b) / u
    let smin : ℝ := rhoMin Kplus (Nat.succ_pos m) / (32 * (1 + outerB m))
    (∀ y : Fin n → ℝ, InIntPolytope Kplus y →
      let p := (scaledA K z).mulVec (y - z)
      let t := metricNorm K z (y - z);
      -tau * t + lam * ∑ i : Fin m, phiAux (p i) - 1 / 32 - lam * r * t ≤
        psi Kplus y - psi Kplus z ∧
      lam * ((3 / 4 - tau / lam) * t - Real.log (1 + t) - 1 / 2) ≤
        psi Kplus y - psi Kplus z) ∧
    (psi Kplus z - phiMin Kplus < lam) ∧
    (∀ y : Fin n → ℝ, InIntPolytope Kplus y → psi Kplus y ≤ psi Kplus z →
      metricNorm K z (y - z) < 3 ∧
      ∀ i : Fin (m + 1), smin < slack Kplus y i) := by
  intro Kplus r smin
  have hlam_pos : (0 : ℝ) < lam := by unfold lam; norm_num
  have hz_int_plus : InIntPolytope Kplus z := by
    intro i
    refine Fin.lastCases ?_ ?_ i
    · simp only [Kplus, insertRow, Fin.snoc_last, hρ_eq]; linarith
    · intro j; simp only [Kplus, insertRow, Fin.snoc_castSucc]; exact hz.1 j
  have hsplus_z : slack Kplus z (Fin.last m) = u := by
    simp only [slack, Kplus, insertRow, Fin.snoc_last, hρ_eq]; ring
  have h17 : ∀ y : Fin n → ℝ, InIntPolytope Kplus y →
      let p := (scaledA K z).mulVec (y - z)
      let t := metricNorm K z (y - z);
      -tau * t + lam * ∑ i : Fin m, phiAux (p i) - 1 / 32 - lam * r * t ≤
        psi Kplus y - psi Kplus z ∧
      lam * ((3 / 4 - tau / lam) * t - Real.log (1 + t) - 1 / 2) ≤
        psi Kplus y - psi Kplus z := by
    intro y hy p t
    rcases newrow_exact_identity hρ hb hy with ⟨hyK, _, hid_y⟩
    rcases newrow_exact_identity hρ hb hz_int_plus with ⟨_, _, hid_z⟩
    rw [hsplus_z] at hid_z
    let splus_y := slack Kplus y (Fin.last m)
    have hsplus_y_pos : 0 < splus_y := slack_pos hy (Fin.last m)
    -- At `z`, `(1/2) log(1 + r^2) ≤ r^2 / 2 ≤ 1 / 32`
    have hlog_z_le : (1 / 2 : ℝ) * Real.log (1 + invMetricSq K z b / u ^ 2) ≤ 1 / 32 := by
      have hr2 : invMetricSq K z b / u ^ 2 = r ^ 2 := by
        dsimp only [r]; rw [div_pow, Real.sq_sqrt (invMetricSq_nonneg hz.1 b)]
      rw [hr2]
      have h1 := log_one_add_le (sq_nonneg r)
      have hr_nn : 0 ≤ r := div_nonneg (Real.sqrt_nonneg _) (le_of_lt hu_pos)
      have hr2_le : r ^ 2 ≤ 1 / 16 := by nlinarith
      linarith
    -- At `y`, `(1/2) log(1 + bᵀ H(y)⁻¹ b / s_+(y)^2) ≥ 0`
    have hlog_y_nn : 0 ≤ (1 / 2 : ℝ) * Real.log (1 + invMetricSq K y b / splus_y ^ 2) := by
      have hnn : 0 ≤ invMetricSq K y b / splus_y ^ 2 :=
        div_nonneg (invMetricSq_nonneg hyK b) (sq_nonneg _)
      exact mul_nonneg (by norm_num) (Real.log_nonneg (by linarith))
    -- `s_+(y) ≤ u (1 + r t)` gives `log(u / s_+(y)) ≥ -r t`
    have hsplus_le : splus_y ≤ u * (1 + r * t) := by
      have hcs := metric_cauchy_schwarz hz.1 (y - z) b
      have h1 : splus_y = u - dotProduct (y - z) b := by
        simp only [splus_y, slack, Kplus, insertRow, Fin.snoc_last, hρ_eq]
        rw [dotProduct_comm (y - z) b, dotProduct_sub]; ring
      have h2 : -dotProduct (y - z) b ≤ t * Real.sqrt (invMetricSq K z b) :=
        le_trans (neg_le_abs _) hcs
      have h3 : t * Real.sqrt (invMetricSq K z b) = u * (r * t) := by
        dsimp only [r]; field_simp [ne_of_gt hu_pos]
      linarith
    have hlog_us : -(r * t) ≤ Real.log (u / splus_y) := by
      have h1 : Real.log (splus_y / u) ≤ r * t := by
        have hr_nn : 0 ≤ r := div_nonneg (Real.sqrt_nonneg _) (le_of_lt hu_pos)
        have ht_nn : 0 ≤ t := Real.sqrt_nonneg _
        calc Real.log (splus_y / u) ≤ Real.log (1 + r * t) :=
              Real.log_le_log (div_pos hsplus_y_pos hu_pos) ((div_le_iff₀ hu_pos).mpr (by linarith))
          _ ≤ r * t := log_one_add_le (mul_nonneg hr_nn ht_nn)
      have hflip : Real.log (u / splus_y) = -Real.log (splus_y / u) := by
        rw [Real.log_div (ne_of_gt hu_pos) (ne_of_gt hsplus_y_pos),
          Real.log_div (ne_of_gt hsplus_y_pos) (ne_of_gt hu_pos)]
        ring
      linarith
    -- Cancel `ρ` between `hid_y` and `hid_z`
    have hlog_cancel : Real.log (ρ / splus_y) - Real.log (ρ / u) = Real.log (u / splus_y) := by
      rw [Real.log_div (ne_of_gt hρ) (ne_of_gt hsplus_y_pos),
        Real.log_div (ne_of_gt hρ) (ne_of_gt hu_pos),
        Real.log_div (ne_of_gt hu_pos) (ne_of_gt hsplus_y_pos)]
      ring
    have hdiff_new : -(1 / 32 : ℝ) - lam * r * t ≤
        (psi Kplus y - psi K y) - (psi Kplus z - psi K z) := by
      change psi Kplus y - psi K y =
        (1 / 2 : ℝ) * Real.log (1 + invMetricSq K y b / splus_y ^ 2) +
          lam * Real.log (ρ / splus_y) at hid_y
      rw [hid_y, hid_z]
      have hmul : -(lam * r * t) ≤ lam * Real.log (u / splus_y) := by
        have := mul_le_mul_of_nonneg_left hlog_us (le_of_lt hlam_pos)
        linarith
      have hlam_cancel : lam * Real.log (ρ / splus_y) - lam * Real.log (ρ / u) =
          lam * Real.log (u / splus_y) := by
        rw [← mul_sub, hlog_cancel]
      linarith [hlam_cancel]
    have hold := lem_oldbar hz hyK
    have hfirst : -tau * t + lam * ∑ i : Fin m, phiAux (p i) - 1 / 32 - lam * r * t ≤
        psi Kplus y - psi Kplus z := by
      linarith [hold.2.1, hdiff_new]
    -- Apply `∑ φ(p_i) ≥ L(t)` (taking `q = 0` or `max_i p_i` in Lemma 10)
    have hL_le : LAux t ≤ ∑ i : Fin m, phiAux (p i) := by
      by_cases hm0 : m = 0
      · subst hm0
        have := hold.2.2 0 (le_refl 0) (fun i => Fin.elim0 i) (Or.inl rfl)
        simpa using this
      · have hne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, Nat.pos_of_ne_zero hm0⟩, Finset.mem_univ _⟩
        rcases Finset.exists_max_image Finset.univ p hne with ⟨i0, _, hi0⟩
        by_cases hpos : 0 ≤ p i0
        · have h := hold.2.2 (p i0) hpos (fun i => hi0 i (Finset.mem_univ i)) (Or.inr ⟨i0, rfl⟩)
          have hqnn : 0 ≤ (p i0) ^ 3 / 3 + (p i0) ^ 4 / 4 := by positivity
          linarith
        · have h := hold.2.2 0 (le_refl 0) (fun i => le_trans (hi0 i (Finset.mem_univ i)) (by linarith)) (Or.inl rfl)
          simpa using h
    have hsecond : lam * ((3 / 4 - tau / lam) * t - Real.log (1 + t) - 1 / 2) ≤
        psi Kplus y - psi Kplus z := by
      have ht_nn : 0 ≤ t := Real.sqrt_nonneg _
      have hr_le' : r ≤ 1 / 4 := hr_le
      have hrt0 : r * t ≤ (1 / 4 : ℝ) * t := mul_le_mul_of_nonneg_right hr_le' ht_nn
      have hrt : -(lam * (1 / 4 : ℝ) * t) ≤ -(lam * r * t) := by nlinarith
      unfold LAux at hL_le
      have hlam_eq : lam * (1 / 2 : ℝ) = 1 / 32 := by unfold lam; norm_num
      have htau_eq : lam * (tau / lam) = tau := by field_simp [ne_of_gt hlam_pos]
      nlinarith
    exact ⟨hfirst, hsecond⟩
  -- Part 2: `Ψ_+(z) - Φ_+ < λ` using v1.1.0 concavity tangent line at `t = 1`
  have hgap : psi Kplus z - phiMin Kplus < lam := by
    -- Show `psi Kplus z - lam * (7 / 10) ≤ psi Kplus y` for all `y ∈ int(K_+)`!
    have hlb : ∀ y : Fin n → ℝ, InIntPolytope Kplus y →
        psi Kplus z - lam * (7 / 10 : ℝ) ≤ psi Kplus y := by
      intro y hy
      have ht_nn : 0 ≤ metricNorm K z (y - z) := Real.sqrt_nonneg _
      have h2 := (h17 y hy).2
      have htan := (log_one_add_le_tangent_one ht_nn).1
      have hl2 := log_two_lt_seven_tenths
      have hc : (0 : ℝ) < 1 / 4 - tau / lam := by unfold lam tau; norm_num
      have hbrack : -(7 / 10 : ℝ) ≤
          (3 / 4 - tau / lam) * metricNorm K z (y - z) - Real.log (1 + metricNorm K z (y - z)) - 1 / 2 := by
        nlinarith
      have hmul := mul_le_mul_of_nonneg_left hbrack (le_of_lt hlam_pos)
      linarith
    have hphi := le_phiMin hlb
    unfold lam at hphi ⊢
    linarith
  -- Part 3: Sublevel localization `t < 3` and uniform slack lower bound `> smin`
  refine ⟨h17, hgap, ?_⟩
  intro y hy hsub
  let p := (scaledA K z).mulVec (y - z)
  let t := metricNorm K z (y - z)
  have ht_lt3 : t < 3 := by
    by_contra hge
    push Not at hge
    let g : ℝ → ℝ := fun s => (3 / 4 - tau / lam) * s - Real.log (1 + s) - 1 / 2
    have hg_deriv : ∀ s : ℝ, 3 ≤ s → HasDerivAt g ((3 / 4 - tau / lam) - 1 / (1 + s)) s := by
      intro s hs
      have h1 : HasDerivAt (fun x : ℝ => (3 / 4 - tau / lam) * x) (3 / 4 - tau / lam) s := by
        simpa using (hasDerivAt_id' s).const_mul (3 / 4 - tau / lam)
      have h2 : HasDerivAt (fun x : ℝ => Real.log (1 + x)) (1 / (1 + s)) s := by
        simpa using ((hasDerivAt_id' s).const_add 1).log (by linarith)
      exact (h1.fun_sub h2).sub_const (1 / 2)
    have hg_ge : g 3 ≤ g t := by
      by_cases heq : 3 = t
      · rw [← heq]
      · have hlt : 3 < t := lt_of_le_of_ne hge heq
        have hcont : ContinuousOn g (Set.Icc 3 t) :=
          fun s hs => (hg_deriv s hs.1).continuousAt.continuousWithinAt
        have hdiff : DifferentiableOn ℝ g (Set.Ioo 3 t) :=
          fun s hs => (hg_deriv s (le_of_lt hs.1)).differentiableAt.differentiableWithinAt
        rcases exists_deriv_eq_slope g hlt hcont hdiff with ⟨c, hc, hslope⟩
        rw [(hg_deriv c (le_of_lt hc.1)).deriv] at hslope
        have hpos_d : 0 ≤ (3 / 4 - tau / lam) - 1 / (1 + c) := by
          have h1c : 1 / (1 + c) ≤ 1 / 4 := by
            rw [div_le_div_iff₀ (by linarith [hc.1]) (by norm_num)]; linarith [hc.1]
          unfold lam tau; linarith
        rw [hslope] at hpos_d
        rcases div_nonneg_iff.mp hpos_d with ⟨h1, _⟩ | ⟨_, h2⟩
        · linarith
        · linarith
    have hg3_pos : 0 < g 3 := by
      dsimp only [g]
      have hlog4 : Real.log (1 + 3 : ℝ) = 2 * Real.log 2 := by
        rw [show (1 + 3 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; ring
      rw [hlog4]
      have hl2 := log_two_lt_seven_tenths
      unfold lam tau; linarith
    have h2 := (h17 y hy).2
    have hpos_rhs : 0 < lam * g t := mul_pos hlam_pos (lt_of_lt_of_le hg3_pos hg_ge)
    dsimp only [g] at hpos_rhs
    linarith
  refine ⟨ht_lt3, fun i => ?_⟩
  have hBpos : 0 < 1 + outerB m := by unfold outerB; positivity
  refine Fin.lastCases ?_ ?_ i
  · -- New row `Fin.last m`: `s_+(y) > u / 4 ≥ ρ / (4 (1 + B)) > smin`
    have hsplus_ge : u * (1 - r * t) ≤ slack Kplus y (Fin.last m) := by
      have hcs := metric_cauchy_schwarz hz.1 (y - z) b
      have h1 : slack Kplus y (Fin.last m) = u - dotProduct (y - z) b := by
        simp only [slack, Kplus, insertRow, Fin.snoc_last, hρ_eq]
        rw [dotProduct_comm (y - z) b, dotProduct_sub]; ring
      have h2 : dotProduct (y - z) b ≤ t * Real.sqrt (invMetricSq K z b) :=
        le_trans (le_abs_self _) hcs
      have h3 : t * Real.sqrt (invMetricSq K z b) = u * (r * t) := by
        dsimp only [r]; field_simp [ne_of_gt hu_pos]
      linarith
    have hr_nn : 0 ≤ r := div_nonneg (Real.sqrt_nonneg _) (le_of_lt hu_pos)
    have hr_le' : r ≤ 1 / 4 := hr_le
    have ht_nn : 0 ≤ t := Real.sqrt_nonneg _
    have h1rt : (1 / 4 : ℝ) < 1 - r * t := by nlinarith
    have hsu : u / 4 < slack Kplus y (Fin.last m) := by nlinarith
    -- `ρ = bᵀ z + u ≤ B σ + u ≤ (1 + B) u`
    have hρ_le : ρ ≤ (1 + outerB m) * u := by
      have hcs := metric_cauchy_schwarz hz.1 (z - 0) b
      have hz_norm : metricNorm K z (z - 0) ≤ outerB m := by
        have : z - 0 = -(0 - z) := by funext j; simp
        rw [this, metricNorm_neg]
        exact (lem_outer hz).1 0 (zero_inPolytope K)
      have hbz : dotProduct b z ≤ outerB m * Real.sqrt (invMetricSq K z b) := by
        have : dotProduct (z - 0) b = dotProduct b z := by rw [sub_zero, dotProduct_comm]
        rw [← this]
        exact le_trans (le_abs_self _) (le_trans hcs (mul_le_mul_of_nonneg_right hz_norm (Real.sqrt_nonneg _)))
      have hσ_le_u : Real.sqrt (invMetricSq K z b) ≤ u := by
        have := (div_le_iff₀ hu_pos).mp hr_le
        linarith
      have hBnn : 0 ≤ outerB m := by unfold outerB; positivity
      nlinarith
    have hρmin_le_last : rhoMin Kplus (Nat.succ_pos m) ≤ ρ := by
      unfold rhoMin
      have hle := Finset.min'_le (Finset.univ.image Kplus.rho) (Kplus.rho (Fin.last m))
        (Finset.mem_image_of_mem Kplus.rho (Finset.mem_univ (Fin.last m)))
      simpa [Kplus, insertRow] using hle
    have h1 : rhoMin Kplus (Nat.succ_pos m) / (4 * (1 + outerB m)) ≤ u / 4 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    have h2 : smin < rhoMin Kplus (Nat.succ_pos m) / (4 * (1 + outerB m)) := by
      dsimp only [smin]
      have hrm_pos : 0 < rhoMin Kplus (Nat.succ_pos m) := by
        have hmem := Finset.min'_mem (Finset.univ.image Kplus.rho) ⟨Kplus.rho ⟨0, Nat.succ_pos m⟩, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
        rcases Finset.mem_image.mp hmem with ⟨j0, _, hj0⟩
        unfold rhoMin
        rw [← hj0]; exact Kplus.rho_pos j0
      apply div_lt_div_of_pos_left hrm_pos (by positivity) (by linarith)
    linarith
  · -- Old row `Fin.castSucc j`: `∑ φ(p_i) < 2`, hence `1 - p_j > exp(-3) > 1/32`
    intro j
    have hyK : InIntPolytope K y := (newrow_exact_identity hρ hb hy).1
    have h1 := (h17 y hy).1
    have ht_nn : 0 ≤ t := Real.sqrt_nonneg _
    have hr_nn : 0 ≤ r := div_nonneg (Real.sqrt_nonneg _) (le_of_lt hu_pos)
    have hphi_sum_lt2 : ∑ i : Fin m, phiAux (p i) < 2 := by
      have hmul : lam * ∑ i : Fin m, phiAux (p i) ≤ tau * t + 1 / 32 + lam * r * t := by linarith
      unfold lam tau at hmul
      nlinarith
    have hp_lt1 := (lem_oldbar hz hyK).1
    have hphij_lt2 : phiAux (p j) < 2 := by
      have hsingle : phiAux (p j) ≤ ∑ i : Fin m, phiAux (p i) :=
        Finset.single_le_sum (fun i _ => phiAux_nonneg (hp_lt1 i)) (Finset.mem_univ j)
      linarith
    have hlog_lt3 : -Real.log (1 - p j) < 3 := by
      unfold phiAux at hphij_lt2
      linarith [hp_lt1 j]
    have h1mp : (1 / 32 : ℝ) < 1 - p j := by
      have hgt : -3 < Real.log (1 - p j) := by linarith
      have hexp := Real.exp_lt_exp.mpr hgt
      rw [Real.exp_log (by linarith [hp_lt1 j])] at hexp
      exact lt_trans one_div_32_lt_exp_neg_three hexp
    have hslack_eq : slack Kplus y (Fin.castSucc j) = (1 - p j) * slack K z j := by
      have hsc : slack Kplus y (Fin.castSucc j) = slack K y j := by simp [slack, Kplus, insertRow]
      rw [hsc]
      dsimp only [p]
      rw [scaledA_mulVec_apply]
      have hsz : K.rho j - dotProduct (K.a j) z ≠ 0 := ne_of_gt (slack_pos hz.1 j)
      unfold slack; rw [dotProduct_sub]; field_simp [hsz]; ring
    have hsz_ge : K.rho j / (1 + outerB m) ≤ slack K z j := (lem_outer hz).2 j
    have hrm_le : rhoMin Kplus (Nat.succ_pos m) ≤ K.rho j := by
      unfold rhoMin
      have hle := Finset.min'_le (Finset.univ.image Kplus.rho) (Kplus.rho (Fin.castSucc j))
        (Finset.mem_image_of_mem Kplus.rho (Finset.mem_univ (Fin.castSucc j)))
      simpa [Kplus, insertRow] using hle
    rw [hslack_eq]
    have h1' : (1 / 32 : ℝ) * (K.rho j / (1 + outerB m)) < (1 - p j) * slack K z j := by
      calc (1 / 32 : ℝ) * (K.rho j / (1 + outerB m))
          < (1 - p j) * (K.rho j / (1 + outerB m)) :=
            mul_lt_mul_of_pos_right h1mp (div_pos (K.rho_pos j) hBpos)
        _ ≤ (1 - p j) * slack K z j := mul_le_mul_of_nonneg_left hsz_ge (by linarith)
    have h2' : smin ≤ (1 / 32 : ℝ) * (K.rho j / (1 + outerB m)) := by
      dsimp only [smin]
      have heq : (1 / 32 : ℝ) * (K.rho j / (1 + outerB m)) = K.rho j / (32 * (1 + outerB m)) := by
        field_simp [ne_of_gt hBpos]
      rw [heq]
      exact div_le_div_of_nonneg_right hrm_le (by positivity)
    linarith

/-! ### Proposition 14 (`prop:recenter`): Bounded-Step Rational Descent in `O(1)` Steps -/

/-- Exact rational descent constant (v1.1.0): `1 - τ² / 4 < exp(-τ² / 4)`,
so `4 Q_+^{next} ≤ (4 - τ²) Q_+` strictly implies `Ψ_+^{next} - Ψ_+ < -τ² / 64`. -/
theorem rational_descent_check_sound {n m : ℕ} {K : Polytope n m} {y ynext : Fin n → ℝ}
    (hy : InIntPolytope K y) (hynext : InIntPolytope K ynext)
    (hQ : 4 * scoreQ K ynext ≤ (4 - tau ^ 2) * scoreQ K y) :
    psi K ynext - psi K y < -(tau ^ 2 / 64) := by
  have hQy := scoreQ_pos hy
  have hQyn := scoreQ_pos hynext
  have hrat : scoreQ K ynext / scoreQ K y ≤ 1 - tau ^ 2 / 4 := by
    rw [div_le_iff₀ hQy]; linarith
  have hexp : 1 - tau ^ 2 / 4 < Real.exp (-(tau ^ 2 / 4)) := by
    have hne : -(tau ^ 2 / 4) ≠ 0 := by unfold tau; norm_num
    have := Real.add_one_lt_exp hne
    linarith
  have hlt : scoreQ K ynext / scoreQ K y < Real.exp (-(tau ^ 2 / 4)) := lt_of_le_of_lt hrat hexp
  have hlog := Real.log_lt_log (div_pos hQyn hQy) hlt
  rw [Real.log_exp, Real.log_div (ne_of_gt hQyn) (ne_of_gt hQy),
    log_scoreQ_eq hynext, log_scoreQ_eq hy] at hlog
  linarith

/-- Single bounded-step rational descent step (Proposition 14):
given `y ∈ int(K_+)` with slacks `> s_min` and gradient norm `a = ‖g‖_{M⁻¹} > τ`,
scaling by `U ∈ [max 1 a, 2 max 1 a)`, rounding step `d = -(1 / (16 U)) M⁻¹ g` by any
error `e` with `|e_r| < 1 / N` keeps `y + d + e ∈ int(K_+)` and decreases `Ψ_+` by at least `τ² / 64`. -/
theorem recenter_single_step {n m : ℕ} {K : Polytope n m} {b : Fin n → ℝ} {ρ : ℝ}
    (hρ : 0 < ρ) (hb : ∑ r : Fin n, |b r| ≤ 1)
    {y : Fin n → ℝ} (hy : InIntPolytope (insertRow K b ρ hρ hb) y)
    (hsmin_all : ∀ i : Fin (m + 1),
      rhoMin (insertRow K b ρ hρ hb) (Nat.succ_pos m) / (32 * (1 + outerB m)) <
        slack (insertRow K b ρ hρ hb) y i)
    (ha_gt : tau < Real.sqrt (invMetricSq (insertRow K b ρ hρ hb) y (gradPsi (insertRow K b ρ hρ hb) y)))
    {U : ℝ} (hU_ge : max 1 (Real.sqrt (invMetricSq (insertRow K b ρ hρ hb) y (gradPsi (insertRow K b ρ hρ hb) y))) ≤ U)
    (hU_lt : U < 2 * max 1 (Real.sqrt (invMetricSq (insertRow K b ρ hρ hb) y (gradPsi (insertRow K b ρ hρ hb) y))))
    {N : ℝ} (hN : (65536 : ℝ) * (1 + outerB m) * ((m + 1 : ℕ) : ℝ) ^ 2 /
      (tau * rhoMin (insertRow K b ρ hρ hb) (Nat.succ_pos m)) ≤ N)
    {e : Fin n → ℝ} (he : ∀ r : Fin n, |e r| < 1 / N) :
    let Kplus := insertRow K b ρ hρ hb
    let g := gradPsi Kplus y
    let d := (-(1 / (16 * U))) • (metricH Kplus y)⁻¹.mulVec g
    InIntPolytope Kplus (y + (d + e)) ∧
    psi Kplus (y + (d + e)) - psi Kplus y ≤ -(tau ^ 2 / 64) := by
  intro Kplus g d
  let M := metricH Kplus y
  let a := Real.sqrt (invMetricSq Kplus y g)
  let d0 := a / (16 * U)
  have htau_pos : 0 < tau := by unfold tau; norm_num
  have ha_pos : 0 < a := lt_trans htau_pos ha_gt
  have hU_pos : 0 < U := lt_of_lt_of_le (lt_of_lt_of_le zero_lt_one (le_max_left 1 a)) hU_ge
  have hrm_pos : 0 < rhoMin Kplus (Nat.succ_pos m) := by
    have hmem := Finset.min'_mem (Finset.univ.image Kplus.rho)
      ⟨Kplus.rho ⟨0, Nat.succ_pos m⟩, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
    rcases Finset.mem_image.mp hmem with ⟨j0, _, hj0⟩
    unfold rhoMin
    rw [← hj0]; exact Kplus.rho_pos j0
  have hBpos : 0 < 1 + outerB m := by unfold outerB; positivity
  have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  have hN_pos : 0 < N := lt_of_lt_of_le (by positivity) hN
  -- Step 1: `τ / 32 ≤ d0 ≤ 1 / 16` and `d0 ≤ a / 16`
  have hd0_bounds : tau / 32 ≤ d0 ∧ d0 ≤ 1 / 16 ∧ d0 ≤ a / 16 := by
    dsimp only [d0]
    have h1 : a / (16 * U) ≤ a / 16 := by
      have hU1 : 1 ≤ U := le_trans (le_max_left 1 a) hU_ge
      apply div_le_div_of_nonneg_left (le_of_lt ha_pos) (by norm_num) (by linarith)
    have h2 : a / (16 * U) ≤ 1 / 16 := by
      have hUa : a ≤ U := le_trans (le_max_right 1 a) hU_ge
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    have h3 : tau / 32 ≤ a / (16 * U) := by
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      rcases le_total a 1 with ha1 | ha1
      · have hmax : max 1 a = 1 := max_eq_left ha1
        rw [hmax] at hU_lt
        nlinarith
      · have hmax : max 1 a = a := max_eq_right ha1
        rw [hmax] at hU_lt
        have htau1 : tau ≤ 1 := by unfold tau; norm_num
        nlinarith
    exact ⟨h3, h2, h1⟩
  -- Step 2: `‖d‖_M = d0` and `gᵀ d = -a * d0`
  have hHu := metricH_isUnit_det hy
  have hd_norm : metricNorm Kplus y d = d0 := by
    dsimp only [d]
    rw [metricNorm_smul, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 1 / (16 * U))]
    have hsq : metricSq Kplus y ((metricH Kplus y)⁻¹.mulVec g) = invMetricSq Kplus y g := by
      unfold metricSq invMetricSq
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hHu, Matrix.one_mulVec, dotProduct_comm]
    unfold metricNorm
    rw [hsq]
    dsimp only [d0, a]
    ring
  have hgd : dotProduct g d = -(a * d0) := by
    dsimp only [d, d0, a]
    rw [dotProduct_smul, smul_eq_mul]
    change -(1 / (16 * U)) * invMetricSq Kplus y g = -(Real.sqrt (invMetricSq Kplus y g) * (Real.sqrt (invMetricSq Kplus y g) / (16 * U)))
    have hsq : Real.sqrt (invMetricSq Kplus y g) * Real.sqrt (invMetricSq Kplus y g) = invMetricSq Kplus y g :=
      Real.mul_self_sqrt (invMetricSq_nonneg hy g)
    have : Real.sqrt (invMetricSq Kplus y g) * (Real.sqrt (invMetricSq Kplus y g) / (16 * U)) =
        (Real.sqrt (invMetricSq Kplus y g) * Real.sqrt (invMetricSq Kplus y g)) / (16 * U) := by ring
    rw [this, hsq]; ring
  -- Step 3: `‖e‖_M ≤ d0 / 16`
  have he_norm : metricNorm Kplus y e ≤ d0 / 16 := by
    let smin := rhoMin Kplus (Nat.succ_pos m) / (32 * (1 + outerB m))
    have hsmin_pos : 0 < smin := by dsimp only [smin]; positivity
    have hrow : ∀ i : Fin (m + 1), |((scaledA Kplus y).mulVec e i)| ≤ 1 / (N * smin) := by
      intro i
      rw [scaledA_mulVec_apply, abs_div, abs_of_pos (slack_pos hy i)]
      have hdot : |dotProduct (Kplus.a i) e| ≤ 1 / N := by
        calc
          |∑ r : Fin n, Kplus.a i r * e r| ≤ ∑ r : Fin n, |Kplus.a i r * e r| := Finset.abs_sum_le_sum_abs _ _
          _ = ∑ r : Fin n, |Kplus.a i r| * |e r| := by simp_rw [abs_mul]
          _ ≤ ∑ r : Fin n, |Kplus.a i r| * (1 / N) :=
              Finset.sum_le_sum fun r _ => mul_le_mul_of_nonneg_left (le_of_lt (he r)) (abs_nonneg _)
          _ = (∑ r : Fin n, |Kplus.a i r|) * (1 / N) := (Finset.sum_mul ..).symm
          _ ≤ 1 * (1 / N) := mul_le_mul_of_nonneg_right (Kplus.l1_le_one i) (by positivity)
          _ = 1 / N := one_mul _
      calc
        |dotProduct (Kplus.a i) e| / slack Kplus y i
          ≤ (1 / N) / slack Kplus y i := div_le_div_of_nonneg_right hdot (le_of_lt (slack_pos hy i))
        _ ≤ (1 / N) / smin := div_le_div_of_nonneg_left (by positivity) hsmin_pos (le_of_lt (hsmin_all i))
        _ = 1 / (N * smin) := by rw [div_div]
    have hsq_le : metricSq Kplus y e ≤ ((m + 1 : ℕ) : ℝ) * (1 / (N * smin)) ^ 2 := by
      rw [metricSq_eq_sum_sq]
      calc
        ∑ i : Fin (m + 1), ((scaledA Kplus y).mulVec e i) ^ 2
          ≤ ∑ _i : Fin (m + 1), (1 / (N * smin)) ^ 2 :=
            Finset.sum_le_sum fun i _ => by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hrow i) 2
        _ = ((m + 1 : ℕ) : ℝ) * (1 / (N * smin)) ^ 2 := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hnorm_le : metricNorm Kplus y e ≤ Real.sqrt ((m + 1 : ℕ) : ℝ) / (N * smin) := by
      unfold metricNorm
      calc
        Real.sqrt (metricSq Kplus y e)
          ≤ Real.sqrt (((m + 1 : ℕ) : ℝ) * (1 / (N * smin)) ^ 2) := Real.sqrt_le_sqrt hsq_le
        _ = Real.sqrt ((m + 1 : ℕ) : ℝ) * Real.sqrt ((1 / (N * smin)) ^ 2) := Real.sqrt_mul (by positivity) _
        _ = Real.sqrt ((m + 1 : ℕ) : ℝ) * (1 / (N * smin)) := by rw [Real.sqrt_sq (by positivity)]
        _ = Real.sqrt ((m + 1 : ℕ) : ℝ) / (N * smin) := by ring
    -- Bound `√(m+1) / (N * smin) ≤ τ / 512 ≤ d0 / 16`
    have hsqrt_le : Real.sqrt ((m + 1 : ℕ) : ℝ) ≤ ((m + 1 : ℕ) : ℝ) ^ 2 := by
      have hm1_ge1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
      have h1 : Real.sqrt ((m + 1 : ℕ) : ℝ) ≤ ((m + 1 : ℕ) : ℝ) :=
        Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
      nlinarith
    have hNsmin : 32 * (1 + outerB m) * ((m + 1 : ℕ) : ℝ) ^ 2 / (N * rhoMin Kplus (Nat.succ_pos m)) ≤
        tau / 2048 := by
      have h1 : (65536 : ℝ) * (1 + outerB m) * ((m + 1 : ℕ) : ℝ) ^ 2 ≤
          N * (tau * rhoMin Kplus (Nat.succ_pos m)) := (div_le_iff₀ (by positivity)).mp hN
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    have hval : Real.sqrt ((m + 1 : ℕ) : ℝ) / (N * smin) ≤ tau / 512 := by
      have heq : Real.sqrt ((m + 1 : ℕ) : ℝ) / (N * smin) =
          32 * (1 + outerB m) * Real.sqrt ((m + 1 : ℕ) : ℝ) / (N * rhoMin Kplus (Nat.succ_pos m)) := by
        dsimp only [smin]; field_simp [ne_of_gt hN_pos, ne_of_gt hrm_pos, ne_of_gt hBpos]
      rw [heq]
      have h1 : 32 * (1 + outerB m) * Real.sqrt ((m + 1 : ℕ) : ℝ) / (N * rhoMin Kplus (Nat.succ_pos m)) ≤
          32 * (1 + outerB m) * ((m + 1 : ℕ) : ℝ) ^ 2 / (N * rhoMin Kplus (Nat.succ_pos m)) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsqrt_le (by positivity)) (by positivity)
      linarith
    linarith [hd0_bounds.1]
  -- Step 4: Total step norm `‖d + e‖_M ≤ (17 / 16) d0 ≤ 17 / 256 < 1 / 8`
  let v := d + e
  have hv_norm : metricNorm Kplus y v ≤ (17 / 16 : ℝ) * d0 := by
    calc metricNorm Kplus y (d + e) ≤ metricNorm Kplus y d + metricNorm Kplus y e := metricNorm_add_le Kplus y d e
      _ ≤ d0 + d0 / 16 := add_le_add (le_of_eq hd_norm) he_norm
      _ = (17 / 16 : ℝ) * d0 := by ring
  have hv_lt : metricNorm Kplus y v < 1 / 8 := by linarith [hd0_bounds.2.1]
  -- Step 5: Entire segment `y + θ v` (`θ ∈ [0, 1]`) stays in `int(K_+)` with slacks `≥ (7/8) s_i(y)`
  have hseg_slack : ∀ θ ∈ Set.Icc (0 : ℝ) 1, ∀ i : Fin (m + 1),
      (7 / 8 : ℝ) * slack Kplus y i ≤ slack Kplus (y + θ • v) i := by
    intro θ hθ i
    have hrel : |dotProduct (Kplus.a i) v| / slack Kplus y i ≤ metricNorm Kplus y v := by
      have hsq : ((scaledA Kplus y).mulVec v i) ^ 2 ≤ metricSq Kplus y v := by
        rw [metricSq_eq_sum_sq]
        exact Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
      rw [scaledA_mulVec_apply] at hsq
      unfold metricNorm
      calc |dotProduct (Kplus.a i) v| / slack Kplus y i
          = |dotProduct (Kplus.a i) v / slack Kplus y i| := by
            rw [abs_div, abs_of_pos (slack_pos hy i)]
        _ = Real.sqrt ((dotProduct (Kplus.a i) v / slack Kplus y i) ^ 2) :=
            (Real.sqrt_sq_eq_abs _).symm
        _ ≤ Real.sqrt (metricSq Kplus y v) := Real.sqrt_le_sqrt hsq
    have hdot_le : |dotProduct (Kplus.a i) v| ≤ (1 / 8 : ℝ) * slack Kplus y i := by
      have := (div_le_iff₀ (slack_pos hy i)).mp (le_trans hrel (le_of_lt hv_lt))
      linarith
    have htheta_dot : θ * dotProduct (Kplus.a i) v ≤ (1 / 8 : ℝ) * slack Kplus y i := by
      have h1 : dotProduct (Kplus.a i) v ≤ (1 / 8 : ℝ) * slack Kplus y i :=
        le_trans (le_abs_self _) hdot_le
      have h2 : θ * dotProduct (Kplus.a i) v ≤ θ * ((1 / 8 : ℝ) * slack Kplus y i) :=
        mul_le_mul_of_nonneg_left h1 hθ.1
      nlinarith [hθ.2, slack_pos hy i]
    unfold slack at htheta_dot ⊢
    rw [dotProduct_add, dotProduct_smul, smul_eq_mul]
    linarith
  have hseg_int : ∀ θ ∈ Set.Icc (0 : ℝ) 1, InIntPolytope Kplus (y + θ • v) := by
    intro θ hθ i
    have hs := hseg_slack θ hθ i
    have hpos : 0 < (7 / 8 : ℝ) * slack Kplus y i := mul_pos (by norm_num) (slack_pos hy i)
    unfold slack at hs hpos
    linarith
  have hnext_int : InIntPolytope Kplus (y + v) := by
    have := hseg_int 1 ⟨by norm_num, le_refl 1⟩
    simpa using this
  -- Step 6: Second-order Taylor upper bound along `y + θ v` with `D²Ψ_+ ≤ 8 ‖v‖_M²`
  let f : ℝ → ℝ := fun θ => psi Kplus (y + θ • v)
  let df : ℝ → ℝ := fun θ => dotProduct (gradPsi Kplus (y + θ • v)) v
  have hgrad_split : ∀ θ : ℝ, df θ =
      dotProduct ((scaledA Kplus (y + θ • v))ᵀ.mulVec (lev Kplus (y + θ • v))) v +
      lam * ∑ i : Fin (m + 1), (scaledA Kplus (y + θ • v)).mulVec v i := by
    intro θ
    simp only [df, gradPsi, dotProduct_transpose_mulVec]
    simp only [dotProduct, add_mul, Finset.sum_add_distrib, Finset.mul_sum]
  have hf_deriv : ∀ θ ∈ Set.Icc (0 : ℝ) 1, HasDerivAt f (df θ) θ := by
    intro θ hθ
    have hd := psi_directional_derivs (hseg_int θ hθ)
    have hpsi_eq : f = fun s =>
        ((1 / 2 : ℝ) * Real.log (metricH Kplus (y + s • v)).det) +
        (-lam * ∑ i : Fin (m + 1), Real.log (slack Kplus (y + s • v) i / Kplus.rho i)) := by
      funext s; simp only [f, psi]; ring
    rw [hpsi_eq, hgrad_split θ]
    exact hd.1.add hd.2.1
  have hdf_deriv : ∀ θ ∈ Set.Icc (0 : ℝ) 1,
      ∃ d2 : ℝ, d2 ≤ 8 * metricSq Kplus y v ∧ HasDerivAt df d2 θ := by
    intro θ hθ
    have hint := hseg_int θ hθ
    have hd := psi_directional_derivs hint
    have hsand := hessian_sandwich hint v
    have hmet_le : metricSq Kplus (y + θ • v) v ≤ (64 / 49 : ℝ) * metricSq Kplus y v := by
      rw [metricSq_eq_sum_sq, metricSq_eq_sum_sq, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [scaledA_mulVec_apply, scaledA_mulVec_apply]
      have hsl := hseg_slack θ hθ i
      have hsy_pos : 0 < slack Kplus (y + θ • v) i := slack_pos hint i
      have hinv : (slack Kplus (y + θ • v) i)⁻¹ ≤ ((7 / 8 : ℝ) * slack Kplus y i)⁻¹ :=
        inv_anti₀ (mul_pos (by norm_num) (slack_pos hy i)) hsl
      have hsq : (slack Kplus (y + θ • v) i)⁻¹ ^ 2 ≤ ((7 / 8 : ℝ) * slack Kplus y i)⁻¹ ^ 2 :=
        pow_le_pow_left₀ (inv_nonneg.mpr (le_of_lt hsy_pos)) hinv 2
      simp only [div_eq_mul_inv, mul_pow]
      calc
        (dotProduct (Kplus.a i) v) ^ 2 * (slack Kplus (y + θ • v) i)⁻¹ ^ 2
          ≤ (dotProduct (Kplus.a i) v) ^ 2 * ((7 / 8 : ℝ) * slack Kplus y i)⁻¹ ^ 2 :=
            mul_le_mul_of_nonneg_left hsq (sq_nonneg _)
        _ = (64 / 49 : ℝ) * ((dotProduct (Kplus.a i) v) ^ 2 * (slack Kplus y i)⁻¹ ^ 2) := by
            rw [mul_inv, mul_pow]; norm_num; ring
    have hdf_eq : df = fun s =>
        dotProduct ((scaledA Kplus (y + s • v))ᵀ.mulVec (lev Kplus (y + s • v))) v +
        lam * ∑ i : Fin (m + 1), (scaledA Kplus (y + s • v)).mulVec v i := funext hgrad_split
    refine ⟨_, ?_, by rw [hdf_eq]; exact hd.2.2.1.add hd.2.2.2⟩
    have h5lam : (5 + lam) * (64 / 49 : ℝ) ≤ 8 := by unfold lam; norm_num
    have hmsq_nn : 0 ≤ metricSq Kplus y v := metricSq_nonneg v
    have h1 : (5 + lam) * metricSq Kplus (y + θ • v) v ≤ (5 + lam) * ((64 / 49 : ℝ) * metricSq Kplus y v) :=
      mul_le_mul_of_nonneg_left hmet_le (by unfold lam; norm_num)
    nlinarith [hsand.2.2.2]
  have htay := taylor_upper_of_deriv2_le hf_deriv hdf_deriv
  have hf1 : f 1 = psi Kplus (y + v) := by simp [f]
  have hf0 : f 0 = psi Kplus y := by simp [f]
  have hdf0 : df 0 = dotProduct g d + dotProduct g e := by
    simp only [df, zero_smul, add_zero, g, v, dotProduct_add]
  rw [hf1, hf0, hdf0, hgd] at htay
  -- Bound `gᵀ e ≤ a * ‖e‖_M ≤ a * d0 / 16`
  have hge : dotProduct g e ≤ a * d0 / 16 := by
    have hcs := metric_cauchy_schwarz hy e g
    rw [dotProduct_comm] at hcs
    have h1 : dotProduct g e ≤ metricNorm Kplus y e * a := le_trans (le_abs_self _) hcs
    have h2 : metricNorm Kplus y e * a ≤ (d0 / 16) * a := mul_le_mul_of_nonneg_right he_norm (le_of_lt ha_pos)
    linarith
  -- Bound `4 * ‖v‖_M² ≤ 4 * (17/16 d0)² ≤ (289 / 1024) * a * d0`
  have hv_sq : metricSq Kplus y v ≤ ((17 / 16 : ℝ) * d0) ^ 2 := by
    have h1 : metricNorm Kplus y v ^ 2 = metricSq Kplus y v := Real.sq_sqrt (metricSq_nonneg v)
    rw [← h1]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hv_norm 2
  have hd0_pos : 0 < d0 := by positivity
  have hd0_sq : d0 ^ 2 ≤ a * d0 / 16 := by
    have h1 := mul_le_mul_of_nonneg_right hd0_bounds.2.2 (le_of_lt hd0_pos)
    linarith only [h1]
  have h4v : (8 * metricSq Kplus y v) / 2 ≤ (289 / 1024 : ℝ) * (a * d0) := by
    have h1 : (8 * metricSq Kplus y v) / 2 ≤ 4 * ((17 / 16 : ℝ) ^ 2 * d0 ^ 2) := by
      have : ((17 / 16 : ℝ) * d0) ^ 2 = (17 / 16 : ℝ) ^ 2 * d0 ^ 2 := by ring
      linarith only [hv_sq, this]
    linarith only [h1, hd0_sq]
  have had_pos : 0 < a * d0 := mul_pos ha_pos hd0_pos
  have hdrop : psi Kplus (y + v) - psi Kplus y ≤ -(1 / 2 : ℝ) * (a * d0) := by
    linarith only [htay, hge, h4v, had_pos]
  have hfinal : -(1 / 2 : ℝ) * (a * d0) ≤ -(tau ^ 2 / 64) := by
    have h1 : tau * (tau / 32) ≤ a * d0 :=
      mul_le_mul (le_of_lt ha_gt) hd0_bounds.1 (by positivity) (le_of_lt ha_pos)
    linarith only [h1]
  exact ⟨hnext_int, le_trans hdrop hfinal⟩

/-- Proposition 14 (`prop:recenter`): Starting from `y^{(0)} = z`, bounded-step rational descent
produces an explicit iterate trajectory `traj : Fin (steps + 1) → Fin n → ℝ` terminating at a
certified center `traj (Fin.last steps)` in strictly fewer than `4 / τ²` steps, with immediate
`0`-step termination if `z` is already certified, every step satisfying `RecenterStep Kplus N`,
and every non-initial iterate `traj t.succ` lying on the `1 / N` grid. -/
theorem prop_recenter {n m : ℕ} {K : Polytope n m} {b : Fin n → ℝ} {ρ u : ℝ}
    (hρ : 0 < ρ) (hb : ∑ r : Fin n, |b r| ≤ 1)
    {z : Fin n → ℝ} (hz : IsCertifiedCenter K z)
    (hu_pos : 0 < u) (hρ_eq : ρ = dotProduct b z + u)
    (hr_le : Real.sqrt (invMetricSq K z b) / u ≤ 1 / 4)
    {N : ℕ} (hN : (65536 : ℝ) * (1 + outerB m) * ((m + 1 : ℕ) : ℝ) ^ 2 /
      (tau * rhoMin (insertRow K b ρ hρ hb) (Nat.succ_pos m)) ≤ (N : ℝ)) :
    let Kplus := insertRow K b ρ hρ hb
    ∃ (steps : ℕ) (traj : Fin (steps + 1) → Fin n → ℝ),
      (steps : ℝ) < 4 / tau ^ 2 ∧
      traj 0 = z ∧
      IsCertifiedCenter Kplus (traj (Fin.last steps)) ∧
      (IsCertifiedCenter Kplus z → steps = 0) ∧
      (∀ t : Fin (steps + 1), InIntPolytope Kplus (traj t) ∧ psi Kplus (traj t) ≤ psi Kplus z) ∧
      (∀ t : Fin steps, StronglyPolySFM.SpecDefs.RecenterStep Kplus N (traj t.castSucc) (traj t.succ)) ∧
      (∀ t : Fin steps, ∀ r : Fin n, ∃ q : ℤ, traj t.succ r = (q : ℝ) / (N : ℝ)) := by
  intro Kplus
  have hsub_all := lem_sublevel hρ hb hz hu_pos hρ_eq hr_le
  have hz_int_plus : InIntPolytope Kplus z := by
    intro i
    refine Fin.lastCases ?_ ?_ i
    · simp only [Kplus, insertRow, Fin.snoc_last, hρ_eq]; linarith
    · intro j; simp only [Kplus, insertRow, Fin.snoc_castSucc]; exact hz.1 j
  have hrm_pos : 0 < rhoMin Kplus (Nat.succ_pos m) := by
    have hmem := Finset.min'_mem (Finset.univ.image Kplus.rho)
      ⟨Kplus.rho ⟨0, Nat.succ_pos m⟩, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
    rcases Finset.mem_image.mp hmem with ⟨j0, _, hj0⟩
    unfold rhoMin
    rw [← hj0]; exact Kplus.rho_pos j0
  have hN_pos : (0 : ℝ) < (N : ℝ) := by
    have : 0 < (65536 : ℝ) * (1 + outerB m) * ((m + 1 : ℕ) : ℝ) ^ 2 / (tau * rhoMin Kplus (Nat.succ_pos m)) := by
      unfold outerB tau; positivity
    linarith
  let Kmax : ℕ := 4 * 65536 * 65536
  have hKmax_eq : (Kmax : ℝ) = 4 / tau ^ 2 := by
    dsimp only [Kmax]; unfold tau; norm_num
  have hloop : ∀ (fuel : ℕ) (y : Fin n → ℝ) (done : ℕ),
      InIntPolytope Kplus y →
      psi Kplus y ≤ psi Kplus z - (done : ℝ) * (tau ^ 2 / 64) →
      done + fuel = Kmax →
      ∃ (rem : ℕ) (traj : Fin (rem + 1) → Fin n → ℝ),
        done + rem < Kmax ∧
        traj 0 = y ∧
        IsCertifiedCenter Kplus (traj (Fin.last rem)) ∧
        (IsCertifiedCenter Kplus y → rem = 0) ∧
        (∀ t : Fin (rem + 1), InIntPolytope Kplus (traj t) ∧ psi Kplus (traj t) ≤ psi Kplus z) ∧
        (∀ t : Fin rem, StronglyPolySFM.SpecDefs.RecenterStep Kplus N (traj t.castSucc) (traj t.succ)) ∧
        (∀ t : Fin rem, ∀ r : Fin n, ∃ q : ℤ, traj t.succ r = (q : ℝ) / (N : ℝ)) := by
    intro fuel
    induction fuel with
    | zero =>
      intro y done hy hpsi hsum
      exfalso
      have hdone_eq : done = Kmax := by omega
      have hphi_le : phiMin Kplus ≤ psi Kplus y := phiMin_le hy
      have hgap := hsub_all.2.1
      have hdrop : (done : ℝ) * (tau ^ 2 / 64) = lam := by
        rw [hdone_eq, hKmax_eq]; unfold lam tau; norm_num
      linarith
    | succ fuel ih =>
      intro y done hy hpsi hsum
      have hsub_y : psi Kplus y ≤ psi Kplus z := by
        have hnn : 0 ≤ (done : ℝ) * (tau ^ 2 / 64) := by unfold tau; positivity
        linarith
      by_cases hcert : invMetricSq Kplus y (gradPsi Kplus y) ≤ tau ^ 2
      · refine ⟨0, fun _ => y, by omega, rfl, ⟨hy, hcert⟩, fun _ => rfl,
          fun _ => ⟨hy, hsub_y⟩, fun t => Fin.elim0 t, fun t => Fin.elim0 t⟩
      · push Not at hcert
        have hnotcert : ¬ IsCertifiedCenter Kplus y := fun h => not_lt_of_ge h.2 hcert
        have ha_gt : tau < Real.sqrt (invMetricSq Kplus y (gradPsi Kplus y)) := by
          rw [Real.lt_sqrt (by unfold tau; norm_num)]
          exact hcert
        let a := Real.sqrt (invMetricSq Kplus y (gradPsi Kplus y))
        let M := max 1 a
        have hM_ge1 : 1 ≤ M := le_max_left 1 a
        let mNat : ℕ := Nat.floor M
        have hmNat_ge1 : 1 ≤ mNat := Nat.le_floor (by simpa using hM_ge1 : ((1 : ℕ) : ℝ) ≤ M)
        let ePow : ℕ := Nat.log 2 mNat
        have h2e_le : 2 ^ ePow ≤ mNat := Nat.pow_log_le_self 2 (by omega)
        have h2e1_gt : mNat < 2 ^ (ePow + 1) := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) mNat
        let eChosen : ℕ := if M ≤ (2 : ℝ) ^ ePow then ePow else ePow + 1
        let Uval : ℝ := (2 : ℝ) ^ eChosen
        have hU_ge : M ≤ Uval := by
          dsimp only [Uval, eChosen]
          split_ifs with hle
          · exact hle
          · have hlt : M < (mNat : ℝ) + 1 := Nat.lt_floor_add_one M
            have h2 : ((mNat + 1 : ℕ) : ℝ) ≤ ((2 ^ (ePow + 1) : ℕ) : ℝ) := by exact_mod_cast h2e1_gt
            push_cast at h2; linarith
        have hU_lt : Uval < 2 * M := by
          dsimp only [Uval, eChosen]
          split_ifs with hle
          · have h1 : (2 : ℝ) ^ ePow ≤ (mNat : ℝ) := by exact_mod_cast h2e_le
            have h2 : (mNat : ℝ) ≤ M := Nat.floor_le (by linarith)
            linarith
          · push Not at hle
            have h1 : (2 : ℝ) ^ ePow < M := hle
            rw [pow_succ]
            linarith
        let d := (-(1 / (16 * Uval))) • (metricH Kplus y)⁻¹.mulVec (gradPsi Kplus y)
        let ynext : Fin n → ℝ := fun r => (Int.floor ((y r + d r) * (N : ℝ)) : ℝ) / (N : ℝ)
        let e : Fin n → ℝ := fun r => ynext r - (y r + d r)
        have he_lt : ∀ r : Fin n, |e r| < 1 / (N : ℝ) := by
          intro r
          have hfl1 := Int.floor_le ((y r + d r) * (N : ℝ))
          have hfl2 := Int.sub_one_lt_floor ((y r + d r) * (N : ℝ))
          have hyn_le : ynext r ≤ y r + d r := (div_le_iff₀ hN_pos).mpr hfl1
          have hyn_gt : y r + d r - 1 / (N : ℝ) < ynext r := by
            dsimp only [ynext]
            rw [lt_div_iff₀ hN_pos]
            have : (y r + d r - 1 / (N : ℝ)) * (N : ℝ) = (y r + d r) * (N : ℝ) - 1 := by
              field_simp [ne_of_gt hN_pos]
            linarith
          dsimp only [e]
          rw [abs_lt]
          constructor <;> linarith
        have hynext_eq : y + (d + e) = ynext := by
          funext r; simp only [Pi.add_apply, e]; ring
        have hsmin_y := (hsub_all.2.2 y hy hsub_y).2
        have hstep := recenter_single_step hρ hb hy hsmin_y ha_gt hU_ge hU_lt hN he_lt
        dsimp only at hstep
        rw [hynext_eq] at hstep
        have hrecStep : StronglyPolySFM.SpecDefs.RecenterStep Kplus N y ynext :=
          ⟨hy, hnotcert, hstep.1, by linarith [hstep.2], eChosen, hU_ge, hU_lt, rfl⟩
        have hpsi_next : psi Kplus ynext ≤ psi Kplus z - ((done + 1 : ℕ) : ℝ) * (tau ^ 2 / 64) := by
          push_cast; linarith [hstep.2]
        rcases ih ynext (done + 1) hstep.1 hpsi_next (by omega) with
          ⟨rem, trajRest, hltRest, h0Rest, hlastRest, _, hallRest, hstepsRest, hgridRest⟩
        let trajFull : Fin (rem + 1 + 1) → Fin n → ℝ := Fin.cons y trajRest
        refine ⟨rem + 1, trajFull, by omega, rfl, ?_, fun hc => absurd hc hnotcert, ?_, ?_, ?_⟩
        · dsimp only [trajFull]
          rw [show Fin.last (rem + 1) = (Fin.last rem).succ from rfl, Fin.cons_succ]
          exact hlastRest
        · intro t
          refine Fin.cases ?_ ?_ t
          · exact ⟨hy, hsub_y⟩
          · intro t'; exact hallRest t'
        · intro t
          refine Fin.cases ?_ ?_ t
          · simpa [trajFull, h0Rest] using hrecStep
          · intro t'; simpa [trajFull] using hstepsRest t'
        · intro t
          refine Fin.cases ?_ ?_ t
          · intro r; simpa [trajFull, h0Rest] using (⟨Int.floor ((y r + d r) * (N : ℝ)), rfl⟩ : ∃ q : ℤ, ynext r = (q : ℝ) / (N : ℝ))
          · intro t' r; simpa [trajFull] using hgridRest t' r
  rcases hloop Kmax z 0 hz_int_plus (by simp) (by omega) with
    ⟨steps, traj, hlt, h0, hcert, himm, hall, hsteps, hgrid⟩
  refine ⟨steps, traj, ?_, h0, hcert, himm, hall, hsteps, hgrid⟩
  rw [← hKmax_eq]
  exact_mod_cast (by omega : steps < Kmax)

end StronglyPolySFM
