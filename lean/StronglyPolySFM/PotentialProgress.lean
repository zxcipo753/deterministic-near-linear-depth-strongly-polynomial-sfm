module

public import StronglyPolySFM.HybridBarrier
public import StronglyPolySFM.SpecDefs
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# StronglyPolySFM.PotentialProgress

Section 5 of the manuscript:
- Lemma 9 (`lem:offset`): Normalized cut width `δ / (3(B + η)) ≤ σ ≤ 1`, dyadic offset
  `u = j / J ∈ [4σ, 5σ]`, `r = σ / u ∈ [1/5, 1/4]`, `ρ ∈ [δ/3, 6]`, `ρ / u ≥ 1 - η r`,
  and preservation of invariants (I1)–(I2) on `K_+`;
- Lemma 10 (`lem:oldbar`): Lower bound on the old barrier `Ψ(y) - Ψ(z) ≥ -τ t + λ ∑ φ(p_i)`
  and `∑ φ(p_i) ≥ L(t) + q^3 / 3 + q^4 / 4`;
- Lemma 11 (`lem:newrow`): Exact rank-1 determinant update via the Matrix Determinant Lemma
  and Loewner lower bound on `Ψ_+(y) - Ψ(y)`;
- Proposition 12 (`prop:progress`): Elementary rational bounds `log 2 < 7/10`,
  `log(4/3) < 288/1000`, `64/63 > exp(1/64)`, exhaustive 3-case analysis establishing
  `Φ_+ ≥ Ψ(z) + 1/1024 ≥ Φ + 1/1024`, and the v1.1.0 exact rational score check
  `63 * Q_+ ≥ 64 * Q → Ψ_+ - Ψ > 1/1024`.
-/

namespace StronglyPolySFM

open scoped BigOperators Matrix

/-! ### Elementary Logarithm & Exponential Bounds -/

lemma exp_taylor4_lt {x : ℝ} (hx : 0 < x) :
    1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 < Real.exp x := by
  have hle := Real.sum_le_exp_of_nonneg (le_of_lt hx) 6
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at hle
  norm_num [Nat.factorial] at hle
  have h5 : 0 < x ^ 5 / 120 := by positivity
  linarith

/-- Elementary rational bound `log 2 < 7 / 10` (Section 5, verified via 4th-order Taylor sum). -/
theorem log_two_lt_seven_tenths : Real.log 2 < 7 / 10 := by
  have h := exp_taylor4_lt (by norm_num : (0 : ℝ) < 7 / 10)
  have h2 : (2 : ℝ) < Real.exp (7 / 10) := by linarith
  have hlog := Real.log_lt_log (by norm_num : (0 : ℝ) < 2) h2
  rwa [Real.log_exp] at hlog

/-- Elementary rational bound `log(4 / 3) < 288 / 1000` (Section 5, 4th-order Taylor sum). -/
theorem log_four_thirds_lt : Real.log (4 / 3 : ℝ) < 288 / 1000 := by
  have h := exp_taylor4_lt (by norm_num : (0 : ℝ) < 288 / 1000)
  have h43 : (4 / 3 : ℝ) < Real.exp (288 / 1000) := by linarith
  have hlog := Real.log_lt_log (by norm_num : (0 : ℝ) < 4 / 3) h43
  rwa [Real.log_exp] at hlog

/-- v1.1.0 exact rational progress constant: `exp(1 / 64) < 64 / 63` (so `64/63 > exp(1/64)`). -/
theorem exp_one_div_64_lt_64_div_63 : Real.exp (1 / 64 : ℝ) < 64 / 63 := by
  have h1 : (63 / 64 : ℝ) < Real.exp (-(1 / 64 : ℝ)) := by
    have := Real.add_one_lt_exp (by norm_num : -(1 / 64 : ℝ) ≠ 0)
    linarith
  rw [Real.exp_neg] at h1
  have hexp_pos : 0 < Real.exp (1 / 64 : ℝ) := Real.exp_pos _
  have h2 : (63 / 64 : ℝ) * Real.exp (1 / 64 : ℝ) < 1 := by
    have := mul_lt_mul_of_pos_right h1 hexp_pos
    rwa [inv_mul_cancel₀ (ne_of_gt hexp_pos)] at this
  linarith

/-- Elementary inequality `log(1 + s) ≥ s / (1 + s)` for `s ≥ 0`. -/
lemma log_one_add_ge_div {s : ℝ} (hs : 0 ≤ s) : s / (1 + s) ≤ Real.log (1 + s) := by
  have hpos : 0 < 1 + s := by linarith
  have h1 : Real.log (1 / (1 + s)) ≤ 1 / (1 + s) - 1 :=
    Real.log_le_sub_one_of_pos (div_pos one_pos hpos)
  rw [Real.log_div one_ne_zero (ne_of_gt hpos), Real.log_one, zero_sub] at h1
  have h2 : 1 / (1 + s) - 1 = -(s / (1 + s)) := by field_simp [ne_of_gt hpos]; ring
  linarith

/-- Elementary inequality `log(1 - x) ≥ -2 x` for `x ∈ [0, 1 / 2]`. -/
lemma log_one_sub_ge_neg_two_mul {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    -2 * x ≤ Real.log (1 - x) := by
  have hpos : 0 < 1 - x := by linarith
  have h1 : Real.log (1 / (1 - x)) ≤ 1 / (1 - x) - 1 :=
    Real.log_le_sub_one_of_pos (div_pos one_pos hpos)
  rw [Real.log_div one_ne_zero (ne_of_gt hpos), Real.log_one, zero_sub] at h1
  have h2 : 1 / (1 - x) - 1 = x / (1 - x) := by field_simp [ne_of_gt hpos]; ring
  have h3 : x / (1 - x) ≤ 2 * x := by
    rw [div_le_iff₀ hpos]
    nlinarith
  linarith

/-- Elementary inequality `log(1 + x) ≤ x` for `x ≥ 0`. -/
lemma log_one_add_le {x : ℝ} (hx : 0 ≤ x) : Real.log (1 + x) ≤ x := by
  have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < 1 + x)
  linarith

/-! ### Lemma 9 (`lem:offset`): Normalized Cut Width & Dyadic Offset -/

theorem lem_offset {n m k : ℕ} {K : Polytope n m} {P : BlockPartition n k}
    {f : Finset (Fin n) → ℝ} {z x b : Fin n → ℝ} {δ : ℝ}
    (hz : IsCertifiedCenter K z) (hinv : InvMin K P f)
    (hx_norm : metricNorm K z (x - z) ≤ eta)
    (hδ0 : 0 < δ)
    (hb_l1 : ∑ r : Fin n, |b r| ≤ 1)
    (hbx : δ / 3 ≤ dotProduct b x)
    (hb_min : ∀ S : Finset (Fin n), IsMinimizer f S → dotProduct b (chi S) ≤ δ / 32)
    {J : ℕ} (hJ : 16 * (outerB m + 1) / δ ≤ (J : ℝ)) :
    let σ := Real.sqrt (invMetricSq K z b)
    let j := StronglyPolySFM.SpecDefs.offsetIndex K z b J
    let u : ℝ := (j : ℝ) / (J : ℝ)
    let ρ : ℝ := dotProduct b z + u
    let r : ℝ := σ / u
    (δ / (3 * (outerB m + eta)) ≤ σ ∧ σ ≤ 1) ∧
    j ≤ 4 * J ∧
    0 < u ∧ 0 < ρ ∧
    4 * σ ≤ u ∧ u ≤ 5 * σ ∧
    (1 / 5 : ℝ) ≤ r ∧ r ≤ 1 / 4 ∧
    δ / 3 ≤ ρ ∧ ρ ≤ 6 ∧
    1 - eta * r ≤ ρ / u ∧
    (∀ hρp : 0 < ρ,
      InvMin (insertRow K b ρ hρp hb_l1) P f ∧
      InIntPolytope (insertRow K b ρ hρp hb_l1) z ∧
      slack (insertRow K b ρ hρp hb_l1) z (Fin.last m) = u) := by
  intro σ j u ρ r
  have hBnn : 0 ≤ outerB m := by unfold outerB; positivity
  have heta_pos : 0 < eta := by unfold eta; norm_num
  have hσ_le1 : σ ≤ 1 := by
    have hinv_le := metricH_inv_le_half_I hz.1 b
    have hl2_le : ∑ r : Fin n, (b r) ^ 2 ≤ 1 := by
      have hsq : ∀ s : Finset (Fin n), ∑ r ∈ s, (b r) ^ 2 ≤ (∑ r ∈ s, |b r|) ^ 2 := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha]
          have hnn : 0 ≤ ∑ r ∈ s, |b r| := Finset.sum_nonneg fun _ _ => abs_nonneg _
          nlinarith [sq_abs (b a), abs_nonneg (b a)]
      calc ∑ r : Fin n, (b r) ^ 2 ≤ (∑ r : Fin n, |b r|) ^ 2 := hsq Finset.univ
        _ ≤ 1 ^ 2 := pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => abs_nonneg _) hb_l1 2
        _ = 1 := one_pow 2
    exact Real.sqrt_le_one.mpr (by linarith)
  have hσ_ge : δ / (3 * (outerB m + eta)) ≤ σ := by
    have hsplit : dotProduct b x = dotProduct (x - z) b + dotProduct (z - 0) b := by
      rw [dotProduct_comm b x, ← add_dotProduct]
      congr 1; funext r; simp
    have hcs1 := metric_cauchy_schwarz hz.1 (x - z) b
    have hcs2 := metric_cauchy_schwarz hz.1 (z - 0) b
    have hz_norm : metricNorm K z (z - 0) ≤ outerB m := by
      have heq : z - 0 = -(0 - z) := by funext r; simp
      rw [heq, metricNorm_neg]
      exact (lem_outer hz).1 0 (zero_inPolytope K)
    have h1 : dotProduct (x - z) b ≤ eta * σ :=
      le_trans (le_abs_self _) (le_trans hcs1 (mul_le_mul_of_nonneg_right hx_norm (Real.sqrt_nonneg _)))
    have h2 : dotProduct (z - 0) b ≤ outerB m * σ :=
      le_trans (le_abs_self _) (le_trans hcs2 (mul_le_mul_of_nonneg_right hz_norm (Real.sqrt_nonneg _)))
    have h3 : δ / 3 ≤ σ * (outerB m + eta) := by linarith
    rw [div_le_iff₀ (by linarith)]
    linarith
  have hσ_pos : 0 < σ := lt_of_lt_of_le (by positivity) hσ_ge
  have hJ_pos : (0 : ℝ) < (J : ℝ) := by
    have : (0 : ℝ) < 16 * (outerB m + 1) / δ := by positivity
    linarith
  -- Step size `1 / J < σ`
  have hstep_lt : 1 / (J : ℝ) < σ := by
    have h1 : 1 / (J : ℝ) ≤ δ / (16 * (outerB m + 1)) := by
      rw [div_le_div_iff₀ hJ_pos (by positivity)]
      have := (div_le_iff₀ hδ0).mp hJ
      linarith
    have h2 : δ / (16 * (outerB m + 1)) < δ / (3 * (outerB m + eta)) := by
      apply div_lt_div_of_pos_left hδ0 (by linarith)
      unfold eta; linarith
    linarith
  -- Choose least `j` with `((j : ℝ) / J) ≥ 4 * σ`, i.e., `j = offsetIndex K z b J = ⌈4 * σ * J⌉.toNat`
  have hceil_nn : 0 ≤ Int.ceil (4 * σ * (J : ℝ)) := Int.ceil_nonneg (by positivity)
  have hj_cast : (j : ℝ) = (Int.ceil (4 * σ * (J : ℝ)) : ℝ) := by
    dsimp only [j, StronglyPolySFM.SpecDefs.offsetIndex, σ]
    exact_mod_cast Int.toNat_of_nonneg hceil_nn
  have hj_ge : 4 * σ * (J : ℝ) ≤ (j : ℝ) := by
    rw [hj_cast]; exact Int.le_ceil _
  have hj_lt : (j : ℝ) < 4 * σ * (J : ℝ) + 1 := by
    rw [hj_cast]; exact Int.ceil_lt_add_one _
  have hj_le_4J : j ≤ 4 * J := by
    have hle : Int.ceil (4 * σ * (J : ℝ)) ≤ (4 * J : ℤ) := by
      rw [Int.ceil_le]
      push_cast
      nlinarith
    have h1 : (j : ℤ) ≤ (4 * J : ℤ) := by
      dsimp only [j, StronglyPolySFM.SpecDefs.offsetIndex, σ]
      rwa [Int.toNat_of_nonneg hceil_nn]
    exact_mod_cast h1
  have hu_ge : 4 * σ ≤ u := (le_div_iff₀ hJ_pos).mpr hj_ge
  have hu_lt : u < 4 * σ + 1 / (J : ℝ) := by
    dsimp only [u]
    rw [div_lt_iff₀ hJ_pos]
    have hsimp : (4 * σ + 1 / (J : ℝ)) * (J : ℝ) = 4 * σ * (J : ℝ) + 1 := by
      field_simp [ne_of_gt hJ_pos]
    linarith
  have hu_le5 : u ≤ 5 * σ := by linarith
  have hu_pos : 0 < u := by linarith
  have hr_ge : (1 / 5 : ℝ) ≤ r := by
    dsimp only [r]
    rw [div_le_div_iff₀ (by norm_num) hu_pos]
    linarith
  have hr_le : r ≤ 1 / 4 := by
    dsimp only [r]
    rw [div_le_div_iff₀ hu_pos (by norm_num)]
    linarith
  -- `bᵀ z = bᵀ x - bᵀ(x - z) ≥ δ/3 - η σ`
  have hbz_ge : δ / 3 - eta * σ ≤ dotProduct b z := by
    have h1 : dotProduct b x - dotProduct b z = dotProduct (x - z) b := by
      rw [dotProduct_comm (x - z) b, dotProduct_sub]
    have hcs := metric_cauchy_schwarz hz.1 (x - z) b
    have hle : dotProduct (x - z) b ≤ eta * σ :=
      le_trans (le_abs_self _) (le_trans hcs (mul_le_mul_of_nonneg_right hx_norm (Real.sqrt_nonneg _)))
    linarith
  have hρ_ge : δ / 3 ≤ ρ := by
    dsimp only [ρ]
    have heta1 : eta < 4 := by unfold eta; norm_num
    nlinarith
  have hρ_pos : 0 < ρ := by linarith
  have hbz_abs : |dotProduct b z| ≤ 1 := by
    calc
      |∑ r : Fin n, b r * z r| ≤ ∑ r : Fin n, |b r * z r| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ r : Fin n, |b r| * |z r| := by simp_rw [abs_mul]
      _ ≤ ∑ r : Fin n, |b r| * 1 :=
          Finset.sum_le_sum fun r _ =>
            mul_le_mul_of_nonneg_left (inPolytope_coord_abs_le_one (inIntPolytope_subset_inPolytope hz.1) r)
              (abs_nonneg _)
      _ = ∑ r : Fin n, |b r| := by simp
      _ ≤ 1 := hb_l1
  have hρ_le6 : ρ ≤ 6 := by
    dsimp only [ρ]
    linarith [(abs_le.mp hbz_abs).2]
  have hρ_div_u : 1 - eta * r ≤ ρ / u := by
    have h1 : u - eta * σ ≤ ρ := by dsimp only [ρ]; linarith
    have h2 : (u - eta * σ) / u ≤ ρ / u := div_le_div_of_nonneg_right h1 (le_of_lt hu_pos)
    have h3 : (u - eta * σ) / u = 1 - eta * r := by
      dsimp only [r]; field_simp [ne_of_gt hu_pos]
    linarith
  have hinv_plus : InvMin (insertRow K b ρ hρ_pos hb_l1) P f := by
    intro S hS
    refine ⟨?_, (hinv S hS).2⟩
    intro i
    refine Fin.lastCases ?_ ?_ i
    · simp only [insertRow, Fin.snoc_last]
      linarith [hb_min S hS]
    · intro j0
      simp only [insertRow, Fin.snoc_castSucc]
      exact (hinv S hS).1 j0
  have hz_int_plus : InIntPolytope (insertRow K b ρ hρ_pos hb_l1) z := by
    intro i
    refine Fin.lastCases ?_ ?_ i
    · simp only [insertRow, Fin.snoc_last, ρ]
      linarith
    · intro j0
      simp only [insertRow, Fin.snoc_castSucc]
      exact hz.1 j0
  have hslack_plus : slack (insertRow K b ρ hρ_pos hb_l1) z (Fin.last m) = u := by
    simp only [slack, insertRow, Fin.snoc_last, ρ]
    ring
  exact ⟨⟨hσ_ge, hσ_le1⟩, hj_le_4J, hu_pos, hρ_pos, hu_ge, hu_le5, hr_ge, hr_le,
    hρ_ge, hρ_le6, hρ_div_u, fun _ => ⟨hinv_plus, hz_int_plus, hslack_plus⟩⟩

/-! ### Lemma 10 (`lem:oldbar`): Scalar Auxiliary Inequalities & Old Barrier Lower Bound -/

lemma phiAux_nonneg {s : ℝ} (hs : s < 1) : 0 ≤ phiAux s := by
  unfold phiAux
  have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < 1 - s)
  linarith

lemma LAux_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ LAux t := by
  unfold LAux
  linarith [log_one_add_le ht]

lemma LAux_le_half_sq {t : ℝ} (ht : 0 ≤ t) : LAux t ≤ t ^ 2 / 2 := by
  -- `f(s) = s^2 / 2 - s + log(1 + s)` has `f(0) = 0` and `f'(s) = s^2 / (1 + s) ≥ 0`
  let f : ℝ → ℝ := fun s => s ^ 2 / 2 - LAux s
  have hf_deriv : ∀ s ∈ Set.Icc (0 : ℝ) t, HasDerivAt f (s ^ 2 / (1 + s)) s := by
    intro s hs
    have hpos : 0 < 1 + s := by linarith [hs.1]
    have h1 : HasDerivAt (fun x => x ^ 2 / 2) s s := by
      have := (hasDerivAt_pow 2 s).div_const 2
      convert this using 1; ring
    have h2 : HasDerivAt (fun x => x - Real.log (1 + x)) (1 - 1 / (1 + s)) s := by
      have hlog : HasDerivAt (fun x => Real.log (1 + x)) (1 / (1 + s)) s := by
        simpa using ((hasDerivAt_id s).const_add 1).log (ne_of_gt hpos)
      exact (hasDerivAt_id s).fun_sub hlog
    have hf_eq : f = fun x => x ^ 2 / 2 - (x - Real.log (1 + x)) := rfl
    rw [hf_eq]
    convert h1.fun_sub h2 using 1
    field_simp [ne_of_gt hpos]; ring
  have hmono : f 0 ≤ f t := by
    by_cases ht0 : t = 0
    · subst ht0; exact le_refl _
    · have htpos : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
      have hcont : ContinuousOn f (Set.Icc 0 t) :=
        fun s hs => (hf_deriv s hs).continuousAt.continuousWithinAt
      have hdiff : DifferentiableOn ℝ f (Set.Ioo 0 t) :=
        fun s hs => (hf_deriv s ⟨le_of_lt hs.1, le_of_lt hs.2⟩).differentiableAt.differentiableWithinAt
      rcases exists_deriv_eq_slope f htpos hcont hdiff with ⟨c, hc, hslope⟩
      rw [(hf_deriv c ⟨le_of_lt hc.1, le_of_lt hc.2⟩).deriv] at hslope
      have hnn : 0 ≤ c ^ 2 / (1 + c) := by
        have : 0 < 1 + c := by linarith [hc.1]
        positivity
      rw [hslope] at hnn
      rcases div_nonneg_iff.mp hnn with ⟨h1, _⟩ | ⟨_, h2⟩
      · linarith
      · linarith
  have hf0 : f 0 = 0 := by simp [f, LAux]
  dsimp only [f] at hmono hf0
  linarith

/-- For `0 ≤ a ≤ t` with `0 < t`, `a^2 * L(t) ≤ t^2 * L(a)` (equivalently `L(x) / x^2` is decreasing). -/
lemma LAux_div_sq_antitone {a t : ℝ} (ha : 0 ≤ a) (hat : a ≤ t) (ht : 0 < t) :
    (a / t) ^ 2 * LAux t ≤ LAux a := by
  by_cases ha0 : a = 0
  · subst ha0; simp [LAux]
  · have hapos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
    -- Show `g(x) = LAux x / x^2` has `g'(x) ≤ 0` on `[a, t]`
    -- First helper: `h(x) = x^2 / (1 + x) - 2 x + 2 log(1 + x) ≤ 0` for `x ≥ 0`
    have hnum_le : ∀ x : ℝ, 0 ≤ x → x ^ 2 / (1 + x) - 2 * x + 2 * Real.log (1 + x) ≤ 0 := by
      intro x hx
      let h : ℝ → ℝ := fun s => s ^ 2 / (1 + s) - 2 * s + 2 * Real.log (1 + s)
      have hh_deriv : ∀ s ∈ Set.Icc (0 : ℝ) x, HasDerivAt h (-(s ^ 2 / (1 + s) ^ 2)) s := by
        intro s hs
        have hpos : 0 < 1 + s := by linarith [hs.1]
        have hd1 : HasDerivAt (fun u => u ^ 2 / (1 + u))
            ((2 * s * (1 + s) - s ^ 2 * 1) / (1 + s) ^ 2) s := by
          have hden : HasDerivAt (fun u : ℝ => 1 + u) 1 s := by
            simpa using (hasDerivAt_id' s).const_add 1
          have := (hasDerivAt_pow 2 s).fun_div hden (ne_of_gt hpos)
          convert this using 1; norm_num
        have hd2 : HasDerivAt (fun u => 2 * u) 2 s := by simpa using (hasDerivAt_id' s).const_mul 2
        have hd3 : HasDerivAt (fun u => 2 * Real.log (1 + u)) (2 * (1 / (1 + s))) s :=
          (((hasDerivAt_id' s).const_add 1).log (ne_of_gt hpos)).const_mul 2
        convert (hd1.fun_sub hd2).fun_add hd3 using 1
        field_simp [ne_of_gt hpos]; ring
      have h0 : h 0 = 0 := by simp [h]
      by_cases hx0 : x = 0
      · subst hx0; exact le_of_eq h0
      · have hxpos : 0 < x := lt_of_le_of_ne hx (Ne.symm hx0)
        have hcont : ContinuousOn h (Set.Icc 0 x) :=
          fun s hs => (hh_deriv s hs).continuousAt.continuousWithinAt
        have hdiff : DifferentiableOn ℝ h (Set.Ioo 0 x) :=
          fun s hs => (hh_deriv s ⟨le_of_lt hs.1, le_of_lt hs.2⟩).differentiableAt.differentiableWithinAt
        rcases exists_deriv_eq_slope h hxpos hcont hdiff with ⟨c, hc, hslope⟩
        rw [(hh_deriv c ⟨le_of_lt hc.1, le_of_lt hc.2⟩).deriv] at hslope
        have hnp : -(c ^ 2 / (1 + c) ^ 2) ≤ 0 := by
          have : 0 ≤ c ^ 2 / (1 + c) ^ 2 := by positivity
          linarith
        rw [hslope, h0, sub_zero, sub_zero] at hnp
        rcases div_nonpos_iff.mp hnp with ⟨_, h2⟩ | ⟨h1, _⟩
        · linarith
        · exact h1
    let g : ℝ → ℝ := fun x => LAux x / x ^ 2
    have hg_deriv : ∀ x ∈ Set.Icc a t,
        HasDerivAt g ((x ^ 2 / (1 + x) - 2 * x + 2 * Real.log (1 + x)) / x ^ 3) x := by
      intro x hx
      have hxpos : 0 < x := lt_of_lt_of_le hapos hx.1
      have h1x : 0 < 1 + x := by linarith
      have hdL : HasDerivAt LAux (x / (1 + x)) x := by
        have hlog : HasDerivAt (fun u : ℝ => Real.log (1 + u)) (1 / (1 + x)) x := by
          simpa using ((hasDerivAt_id' x).const_add 1).log (ne_of_gt h1x)
        have heq : LAux = fun u => u - Real.log (1 + u) := rfl
        rw [heq]
        convert (hasDerivAt_id' x).fun_sub hlog using 1
        field_simp [ne_of_gt h1x]; ring
      have hdg := hdL.fun_div (hasDerivAt_pow 2 x) (ne_of_gt (pow_pos hxpos 2))
      convert hdg using 1
      unfold LAux
      field_simp [ne_of_gt hxpos, ne_of_gt h1x]; ring
    have hgle : g t ≤ g a := by
      by_cases hEq : a = t
      · subst hEq; exact le_refl _
      · have hlt : a < t := lt_of_le_of_ne hat hEq
        have hcont : ContinuousOn g (Set.Icc a t) :=
          fun x hx => (hg_deriv x hx).continuousAt.continuousWithinAt
        have hdiff : DifferentiableOn ℝ g (Set.Ioo a t) :=
          fun x hx => (hg_deriv x ⟨le_of_lt hx.1, le_of_lt hx.2⟩).differentiableAt.differentiableWithinAt
        rcases exists_deriv_eq_slope g hlt hcont hdiff with ⟨c, hc, hslope⟩
        rw [(hg_deriv c ⟨le_of_lt hc.1, le_of_lt hc.2⟩).deriv] at hslope
        have hcpos : 0 < c := lt_trans hapos hc.1
        have hnp : (c ^ 2 / (1 + c) - 2 * c + 2 * Real.log (1 + c)) / c ^ 3 ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg (hnum_le c (le_of_lt hcpos)) (by positivity)
        rw [hslope] at hnp
        rcases div_nonpos_iff.mp hnp with ⟨_, h2⟩ | ⟨h1, _⟩
        · linarith
        · linarith
    have hmul := mul_le_mul_of_nonneg_left hgle (sq_nonneg a)
    dsimp only [g] at hmul
    have h1 : a ^ 2 * (LAux a / a ^ 2) = LAux a := by field_simp [ne_of_gt hapos]
    have h2 : a ^ 2 * (LAux t / t ^ 2) = (a / t) ^ 2 * LAux t := by field_simp [ne_of_gt ht]
    linarith

/-- For `0 ≤ p < 1`, `φ(p) ≥ p^2 / 2 + p^3 / 3 + p^4 / 4`. -/
lemma phiAux_pos_ge_poly {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1) :
    p ^ 2 / 2 + p ^ 3 / 3 + p ^ 4 / 4 ≤ phiAux p := by
  let f : ℝ → ℝ := fun s => phiAux s - (s ^ 2 / 2 + s ^ 3 / 3 + s ^ 4 / 4)
  have hf_deriv : ∀ s ∈ Set.Icc (0 : ℝ) p, HasDerivAt f (s ^ 4 / (1 - s)) s := by
    intro s hs
    have hpos : 0 < 1 - s := by linarith [hs.2]
    have hdphi : HasDerivAt phiAux (1 / (1 - s) - 1) s := by
      unfold phiAux
      have hlog : HasDerivAt (fun u => -Real.log (1 - u)) (1 / (1 - s)) s := by
        have h1 : HasDerivAt (fun u => 1 - u) (-1) s := by simpa using (hasDerivAt_id s).const_sub 1
        have h2 := (h1.log (ne_of_gt hpos)).neg
        convert h2 using 1; field_simp [ne_of_gt hpos]
      exact hlog.fun_sub (hasDerivAt_id s)
    have hdpoly : HasDerivAt (fun u => u ^ 2 / 2 + u ^ 3 / 3 + u ^ 4 / 4) (s + s ^ 2 + s ^ 3) s := by
      have d2 : HasDerivAt (fun u => u ^ 2 / 2) s s := by convert (hasDerivAt_pow 2 s).div_const 2 using 1; ring
      have d3 : HasDerivAt (fun u => u ^ 3 / 3) (s ^ 2) s := by convert (hasDerivAt_pow 3 s).div_const 3 using 1; ring
      have d4 : HasDerivAt (fun u => u ^ 4 / 4) (s ^ 3) s := by convert (hasDerivAt_pow 4 s).div_const 4 using 1; ring
      exact (d2.fun_add d3).fun_add d4
    convert hdphi.fun_sub hdpoly using 1
    field_simp [ne_of_gt hpos]; ring
  have h0 : f 0 = 0 := by simp [f, phiAux]
  by_cases hp : p = 0
  · subst hp; simp [phiAux]
  · have hppos : 0 < p := lt_of_le_of_ne hp0 (Ne.symm hp)
    have hcont : ContinuousOn f (Set.Icc 0 p) :=
      fun s hs => (hf_deriv s hs).continuousAt.continuousWithinAt
    have hdiff : DifferentiableOn ℝ f (Set.Ioo 0 p) :=
      fun s hs => (hf_deriv s ⟨le_of_lt hs.1, le_of_lt hs.2⟩).differentiableAt.differentiableWithinAt
    rcases exists_deriv_eq_slope f hppos hcont hdiff with ⟨c, hc, hslope⟩
    rw [(hf_deriv c ⟨le_of_lt hc.1, le_of_lt hc.2⟩).deriv] at hslope
    have hnn : 0 ≤ c ^ 4 / (1 - c) := by
      have : 0 < 1 - c := by linarith [hc.2]
      positivity
    rw [hslope, h0, sub_zero, sub_zero] at hnn
    rcases div_nonneg_iff.mp hnn with ⟨h1, _⟩ | ⟨_, h2⟩
    · dsimp only [f] at h1; linarith
    · linarith

/-- Lemma 10 (`lem:oldbar`): Lower bound on the old barrier `Ψ(y) - Ψ(z)` and `∑ φ(p_i)`. -/
theorem lem_oldbar {n m : ℕ} {K : Polytope n m} {z y : Fin n → ℝ}
    (hz : IsCertifiedCenter K z) (hy : InIntPolytope K y) :
    let p := (scaledA K z).mulVec (y - z)
    let t := metricNorm K z (y - z)
    (∀ i : Fin m, p i < 1) ∧
    (-tau * t + lam * ∑ i : Fin m, phiAux (p i) ≤ psi K y - psi K z) ∧
    ∀ q : ℝ, 0 ≤ q → (∀ i : Fin m, p i ≤ q) → (q = 0 ∨ ∃ i : Fin m, p i = q) →
      LAux t + q ^ 3 / 3 + q ^ 4 / 4 ≤ ∑ i : Fin m, phiAux (p i) := by
  intro p t
  have hp_lt1 : ∀ i : Fin m, p i < 1 := by
    intro i
    dsimp only [p]
    rw [scaledA_mulVec_apply, div_lt_one (slack_pos hz.1 i)]
    unfold slack; rw [dotProduct_sub]; linarith [hy i]
  -- Part 1: `Ψ(y) - Ψ(z) ≥ -τ t + λ ∑ φ(p_i)`
  have hbar : -tau * t + lam * ∑ i : Fin m, phiAux (p i) ≤ psi K y - psi K z := by
    have h1 := psi1_convex_supporting hz.1 hy
    have hslack_ratio : ∀ i : Fin m, slack K y i / slack K z i = 1 - p i := by
      intro i
      dsimp only [p]
      rw [scaledA_mulVec_apply]
      have hspos : K.rho i - dotProduct (K.a i) z ≠ 0 := ne_of_gt (slack_pos hz.1 i)
      unfold slack
      rw [dotProduct_sub]
      field_simp [hspos]; ring
    have h2 : (-lam * ∑ i : Fin m, Real.log (slack K y i / K.rho i)) -
        (-lam * ∑ i : Fin m, Real.log (slack K z i / K.rho i)) =
        lam * ∑ i : Fin m, p i + lam * ∑ i : Fin m, phiAux (p i) := by
      have hdiff : (∑ i : Fin m, Real.log (slack K z i / K.rho i)) -
          (∑ i : Fin m, Real.log (slack K y i / K.rho i)) =
          ∑ i : Fin m, -Real.log (1 - p i) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hsy := slack_pos hy i
        have hsz := slack_pos hz.1 i
        have hrho := K.rho_pos i
        rw [← hslack_ratio i, Real.log_div (ne_of_gt hsy) (ne_of_gt hsz),
          Real.log_div (ne_of_gt hsz) (ne_of_gt hrho),
          Real.log_div (ne_of_gt hsy) (ne_of_gt hrho)]
        ring
      have hphi_sum : ∑ i : Fin m, -Real.log (1 - p i) =
          (∑ i : Fin m, p i) + ∑ i : Fin m, phiAux (p i) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => by unfold phiAux; ring
      have : (-lam * ∑ i : Fin m, Real.log (slack K y i / K.rho i)) -
          (-lam * ∑ i : Fin m, Real.log (slack K z i / K.rho i)) =
          lam * ((∑ i : Fin m, Real.log (slack K z i / K.rho i)) -
                 (∑ i : Fin m, Real.log (slack K y i / K.rho i))) := by ring
      rw [this, hdiff, hphi_sum, mul_add]
    have hgrad_eq : dotProduct (gradPsi K z) (y - z) =
        dotProduct ((scaledA K z)ᵀ.mulVec (lev K z)) (y - z) + lam * ∑ i : Fin m, p i := by
      unfold gradPsi
      rw [dotProduct_transpose_mulVec, dotProduct_transpose_mulVec]
      simp only [dotProduct, add_mul, Finset.sum_add_distrib, Finset.mul_sum, p]
    have hcs : -(tau * t) ≤ dotProduct (gradPsi K z) (y - z) := by
      have hcs0 := metric_cauchy_schwarz hz.1 (y - z) (gradPsi K z)
      rw [dotProduct_comm] at hcs0
      have htau : Real.sqrt (invMetricSq K z (gradPsi K z)) ≤ tau :=
        Real.sqrt_le_iff.mpr ⟨by unfold tau; norm_num, hz.2⟩
      have hle : |dotProduct (gradPsi K z) (y - z)| ≤ tau * t := by
        calc |dotProduct (gradPsi K z) (y - z)| ≤ t * Real.sqrt (invMetricSq K z (gradPsi K z)) := hcs0
          _ ≤ t * tau := mul_le_mul_of_nonneg_left htau (Real.sqrt_nonneg _)
          _ = tau * t := mul_comm _ _
      exact (abs_le.mp hle).1
    unfold psi
    linarith
  -- Part 2: `∑ φ(p_i) ≥ L(t) + q^3 / 3 + q^4 / 4`
  refine ⟨hp_lt1, hbar, ?_⟩
  intro q hq0 hq_ub hq_att
  have ht_sq : t ^ 2 = ∑ i : Fin m, (p i) ^ 2 := by
    dsimp only [t, p, metricNorm]
    rw [Real.sq_sqrt (metricSq_nonneg _), metricSq_eq_sum_sq]
  by_cases ht0 : t = 0
  · -- Then every `p i = 0`, hence `q = 0`, trivial!
    have hp0 : ∀ i : Fin m, p i = 0 := by
      have hsum0 : ∑ i : Fin m, (p i) ^ 2 = 0 := by rw [← ht_sq, ht0]; norm_num
      intro i
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (p j))).mp hsum0 i (Finset.mem_univ i)
      exact sq_eq_zero_iff.mp this
    have hq_eq0 : q = 0 := by
      rcases hq_att with rfl | ⟨i, hi⟩
      · rfl
      · exact (hp0 i ▸ hi).symm
    subst hq_eq0
    rw [ht0]
    simp [LAux, phiAux, hp0]
  · have htpos : 0 < t := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm ht0)
    have hpi_le_t : ∀ i : Fin m, |p i| ≤ t := by
      intro i
      have h1 : (p i) ^ 2 ≤ t ^ 2 := by
        rw [ht_sq]; exact Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
      rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq (le_of_lt htpos)]
      exact Real.sqrt_le_sqrt h1
    -- For every `i`, `φ(p_i) ≥ (p_i / t)^2 * L(t) + (if p_i ≥ 0 then p_i^3 / 3 + p_i^4 / 4 else 0)`
    have hterm : ∀ i : Fin m,
        (p i / t) ^ 2 * LAux t + (if 0 ≤ p i then (p i) ^ 3 / 3 + (p i) ^ 4 / 4 else 0) ≤
          phiAux (p i) := by
      intro i
      by_cases hpi : 0 ≤ p i
      · simp only [hpi, ↓reduceIte]
        have hpoly := phiAux_pos_ge_poly hpi (hp_lt1 i)
        have hLt := LAux_le_half_sq (le_of_lt htpos)
        have h1 : (p i / t) ^ 2 * LAux t ≤ (p i) ^ 2 / 2 := by
          calc
            (p i / t) ^ 2 * LAux t ≤ (p i / t) ^ 2 * (t ^ 2 / 2) :=
              mul_le_mul_of_nonneg_left hLt (sq_nonneg _)
            _ = (p i) ^ 2 / 2 := by field_simp [ne_of_gt htpos]
        linarith
      · simp only [hpi, ↓reduceIte, add_zero]
        have hneg : 0 ≤ -p i := by linarith
        have hle_t : -p i ≤ t := by
          have := (abs_le.mp (hpi_le_t i)).1; linarith
        have hphi_eq : phiAux (p i) = LAux (-p i) := by
          unfold phiAux LAux; ring_nf
        rw [hphi_eq]
        have hdiv := LAux_div_sq_antitone hneg hle_t htpos
        have hsq : (-p i / t) ^ 2 = (p i / t) ^ 2 := by ring
        rwa [hsq] at hdiv
    have hsum1 : ∑ i : Fin m, (p i / t) ^ 2 * LAux t = LAux t := by
      have : ∑ i : Fin m, (p i / t) ^ 2 * LAux t = (∑ i : Fin m, (p i) ^ 2) / t ^ 2 * LAux t := by
        rw [← Finset.sum_mul]
        congr 1
        simp_rw [div_pow, div_eq_mul_inv, ← Finset.sum_mul]
      rw [this, ← ht_sq, div_self (ne_of_gt (pow_pos htpos 2)), one_mul]
    have hsum_all := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hterm i
    rw [Finset.sum_add_distrib, hsum1] at hsum_all
    have hq_surplus : q ^ 3 / 3 + q ^ 4 / 4 ≤
        ∑ i : Fin m, (if 0 ≤ p i then (p i) ^ 3 / 3 + (p i) ^ 4 / 4 else 0) := by
      rcases hq_att with rfl | ⟨i0, hi0⟩
      · simp only [zero_pow (by norm_num : 3 ≠ 0), zero_pow (by norm_num : 4 ≠ 0), zero_div, add_zero]
        refine Finset.sum_nonneg fun i _ => ?_
        split_ifs with h
        · positivity
        · exact le_refl 0
      · have hsingle := Finset.single_le_sum
          (f := fun i : Fin m => if 0 ≤ p i then (p i) ^ 3 / 3 + (p i) ^ 4 / 4 else 0)
          (fun i _ => by split_ifs with h; positivity; exact le_refl 0)
          (Finset.mem_univ i0)
        rw [hi0] at hsingle
        simp only [hq0, ↓reduceIte] at hsingle
        exact hsingle
    linarith

/-! ### Lemma 11 (`lem:newrow`): Rank-1 Determinant Update & Contribution of New Row -/

/-- Exact rank-1 determinant lemma for SPD `H`:
`det(H + c • v vᵀ) = det(H) * (1 + c * (vᵀ H⁻¹ v))`. -/
lemma det_add_rank_one {n : ℕ} {H : Matrix (Fin n) (Fin n) ℝ} (hU : IsUnit H.det)
    (v : Fin n → ℝ) (c : ℝ) :
    (H + Matrix.replicateCol (Fin 1) (c • v) * Matrix.replicateRow (Fin 1) v).det =
      H.det * (1 + c * dotProduct v (H⁻¹.mulVec v)) := by
  let U : Matrix (Fin n) (Fin 1) ℝ := Matrix.replicateCol (Fin 1) (c • v)
  let V : Matrix (Fin 1) (Fin n) ℝ := Matrix.replicateRow (Fin 1) v
  have hfac : H + U * V = H * (1 + (H⁻¹ * U) * V) := by
    rw [Matrix.mul_add, Matrix.mul_one, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv H hU, Matrix.one_mul]
  change (H + U * V).det = _
  rw [hfac, Matrix.det_mul, Matrix.det_one_add_mul_comm]
  congr 1
  rw [Matrix.det_unique]
  simp only [Matrix.add_apply, Matrix.one_apply_eq, Matrix.mul_apply, U, V,
    Matrix.replicateRow_apply, Matrix.replicateCol_apply, Pi.smul_apply, smul_eq_mul]
  have h1 : ∑ x : Fin n, v x * ∑ y : Fin n, H⁻¹ x y * (c * v y) =
      c * dotProduct v (H⁻¹.mulVec v) := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
  rw [h1]

/-- Exact identity for `H_+(y)` and `Ψ_+(y) - Ψ(y)` after inserting row `(b, ρ)` (Lemma 11, Part 1). -/
theorem newrow_exact_identity {n m : ℕ} {K : Polytope n m} {b : Fin n → ℝ} {ρ : ℝ}
    (hρ : 0 < ρ) (hb : ∑ r : Fin n, |b r| ≤ 1)
    {y : Fin n → ℝ} (hy : InIntPolytope (insertRow K b ρ hρ hb) y) :
    let Kplus := insertRow K b ρ hρ hb
    let splus := slack Kplus y (Fin.last m)
    InIntPolytope K y ∧
    (metricH Kplus y).det = (metricH K y).det * (1 + invMetricSq K y b / splus ^ 2) ∧
    psi Kplus y - psi K y =
      (1 / 2 : ℝ) * Real.log (1 + invMetricSq K y b / splus ^ 2) +
        lam * Real.log (ρ / splus) := by
  intro Kplus splus
  have hyK : InIntPolytope K y := fun i => by
    have := hy (Fin.castSucc i)
    simpa [Kplus, insertRow] using this
  have hsplus_pos : 0 < splus := slack_pos hy (Fin.last m)
  -- Express `metricH Kplus y` as `metricH K y + splus⁻² • (b bᵀ)`
  have hHplus : metricH Kplus y =
      metricH K y + Matrix.replicateCol (Fin 1) ((splus ^ 2)⁻¹ • b) *
        Matrix.replicateRow (Fin 1) b := by
    ext r s
    simp only [metricH, Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.replicateCol_apply, Matrix.replicateRow_apply, Fintype.sum_unique,
      Pi.smul_apply, smul_eq_mul]
    rw [Fin.sum_univ_castSucc]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => ?_
      simp [scaledA, slack, Kplus, insertRow]
    · simp only [scaledA, splus, Kplus, insertRow, Fin.snoc_last]
      field_simp [ne_of_gt hsplus_pos]
  have hdet : (metricH Kplus y).det = (metricH K y).det * (1 + invMetricSq K y b / splus ^ 2) := by
    rw [hHplus, det_add_rank_one (metricH_isUnit_det hyK) b (splus ^ 2)⁻¹]
    congr 1; unfold invMetricSq; rw [inv_mul_eq_div]
  refine ⟨hyK, hdet, ?_⟩
  have h1pos : 0 < 1 + invMetricSq K y b / splus ^ 2 := by
    have := invMetricSq_nonneg hyK b
    positivity
  unfold psi
  rw [hdet, Real.log_mul (ne_of_gt (metricH_det_pos hyK)) (ne_of_gt h1pos)]
  have hsum_split : ∑ i : Fin (m + 1), Real.log (slack Kplus y i / Kplus.rho i) =
      (∑ i : Fin m, Real.log (slack K y i / K.rho i)) + Real.log (splus / ρ) := by
    rw [Fin.sum_univ_castSucc]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => ?_
      simp [slack, Kplus, insertRow]
    · simp [splus, Kplus, insertRow]
  rw [hsum_split]
  have hlog_inv : -Real.log (splus / ρ) = Real.log (ρ / splus) := by
    rw [Real.log_div (ne_of_gt hsplus_pos) (ne_of_gt hρ),
      Real.log_div (ne_of_gt hρ) (ne_of_gt hsplus_pos)]
    ring
  have hlin : (1 / 2 : ℝ) * (Real.log (metricH K y).det + Real.log (1 + invMetricSq K y b / splus ^ 2)) -
      lam * ((∑ i : Fin m, Real.log (slack K y i / K.rho i)) + Real.log (splus / ρ)) -
      ((1 / 2 : ℝ) * Real.log (metricH K y).det - lam * ∑ i : Fin m, Real.log (slack K y i / K.rho i)) =
      (1 / 2 : ℝ) * Real.log (1 + invMetricSq K y b / splus ^ 2) + lam * (-Real.log (splus / ρ)) := by
    ring
  rw [hlin, hlog_inv]

/-- Lemma 11 (`lem:newrow`): Lower bound on `Ψ_+(y) - Ψ(y)` in terms of `(r, t, q)`. -/
theorem lem_newrow {n m : ℕ} {K : Polytope n m} {b : Fin n → ℝ} {ρ u : ℝ}
    (hρ : 0 < ρ) (hb : ∑ r : Fin n, |b r| ≤ 1)
    {z y : Fin n → ℝ} (hz : InIntPolytope K z)
    (hy : InIntPolytope (insertRow K b ρ hρ hb) y)
    (hu_pos : 0 < u) (hρ_eq : ρ = dotProduct b z + u)
    (hρ_div_u : 1 - eta * (Real.sqrt (invMetricSq K z b) / u) ≤ ρ / u)
    (hr_le : Real.sqrt (invMetricSq K z b) / u ≤ 1 / 4)
    {q : ℝ} (hq1 : q < 1)
    (hq_ub : ∀ i : Fin m, (scaledA K z).mulVec (y - z) i ≤ q) :
    let Kplus := insertRow K b ρ hρ hb
    let t := metricNorm K z (y - z)
    let r := Real.sqrt (invMetricSq K z b) / u
    (1 / 2 : ℝ) * Real.log (1 + (r * (1 - q) / (1 + r * t)) ^ 2) -
      lam * r * t - 2 * lam * eta * r ≤ psi Kplus y - psi K y := by
  intro Kplus t r
  rcases newrow_exact_identity hρ hb hy with ⟨hyK, _, hident⟩
  rw [hident]
  let splus := slack Kplus y (Fin.last m)
  have hsplus_pos : 0 < splus := slack_pos hy (Fin.last m)
  have h1mq_pos : 0 < 1 - q := by linarith
  -- Step 1: `H(y) ⪯ (1 - q)^{-2} H(z)`, hence `bᵀ H(y)⁻¹ b ≥ (1 - q)^2 σ^2`
  have hLoewner : ∀ v : Fin n → ℝ,
      dotProduct v ((metricH K y).mulVec v) ≤
        dotProduct v ((((1 - q) ^ 2)⁻¹ • metricH K z).mulVec v) := by
    intro v
    have h1 : dotProduct v ((metricH K y).mulVec v) = ∑ i : Fin m, ((scaledA K y).mulVec v i) ^ 2 :=
      metricSq_eq_sum_sq K y v
    have h2 : dotProduct v ((((1 - q) ^ 2)⁻¹ • metricH K z).mulVec v) =
        ((1 - q) ^ 2)⁻¹ * ∑ i : Fin m, ((scaledA K z).mulVec v i) ^ 2 := by
      rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
      exact congrArg (((1 - q) ^ 2)⁻¹ * ·) (metricSq_eq_sum_sq K z v)
    rw [h1, h2, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [scaledA_mulVec_apply, scaledA_mulVec_apply]
    have hslack_ge : (1 - q) * slack K z i ≤ slack K y i := by
      have hpi := hq_ub i
      rw [scaledA_mulVec_apply] at hpi
      have h1' : dotProduct (K.a i) (y - z) ≤ q * slack K z i := (div_le_iff₀ (slack_pos hz i)).mp hpi
      unfold slack at h1' ⊢
      rw [dotProduct_sub] at h1'
      linarith
    have hinv_le : (slack K y i)⁻¹ ≤ ((1 - q) * slack K z i)⁻¹ :=
      inv_anti₀ (mul_pos h1mq_pos (slack_pos hz i)) hslack_ge
    have hsq_le : (slack K y i)⁻¹ ^ 2 ≤ ((1 - q) * slack K z i)⁻¹ ^ 2 :=
      pow_le_pow_left₀ (inv_nonneg.mpr (le_of_lt (slack_pos hyK i))) hinv_le 2
    rw [div_eq_mul_inv, div_eq_mul_inv, mul_pow, mul_pow]
    calc
      (dotProduct (K.a i) v) ^ 2 * (slack K y i)⁻¹ ^ 2
        ≤ (dotProduct (K.a i) v) ^ 2 * ((1 - q) * slack K z i)⁻¹ ^ 2 :=
          mul_le_mul_of_nonneg_left hsq_le (sq_nonneg _)
      _ = ((1 - q) ^ 2)⁻¹ * ((dotProduct (K.a i) v) ^ 2 * (slack K z i)⁻¹ ^ 2) := by
          rw [mul_inv, mul_pow, inv_pow]; ring
  have hscaled_posDef : (((1 - q) ^ 2)⁻¹ • metricH K z).PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨?_, fun v hv => ?_⟩
    · rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial]
      congr 1; exact metricH_isHermitian K z
    · simp only [star_trivial, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
      have hp := (Matrix.posDef_iff_dotProduct_mulVec.mp (metricH_posDef hz)).2 hv
      simp only [star_trivial] at hp
      exact mul_pos (by positivity) hp
  have hinv_scaled : (((1 - q) ^ 2)⁻¹ • metricH K z)⁻¹ = (1 - q) ^ 2 • (metricH K z)⁻¹ := by
    apply Matrix.inv_eq_right_inv
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      inv_mul_cancel₀ (ne_of_gt (pow_pos h1mq_pos 2)), one_smul,
      Matrix.mul_nonsing_inv _ (metricH_isUnit_det hz)]
  have hquad_ge : (1 - q) ^ 2 * invMetricSq K z b ≤ invMetricSq K y b := by
    have h := loewner_inv_antitone (metricH_posDef hyK) hscaled_posDef hLoewner b
    rw [hinv_scaled, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul] at h
    exact h
  -- Step 2: `s_+(y) ≤ u (1 + r t)`
  have hsplus_le : splus ≤ u * (1 + r * t) := by
    have hcs := metric_cauchy_schwarz hz (y - z) b
    have h1 : splus = u - dotProduct (y - z) b := by
      simp only [splus, slack, Kplus, insertRow, Fin.snoc_last, hρ_eq]
      rw [dotProduct_comm (y - z) b, dotProduct_sub]; ring
    have h2 : -dotProduct (y - z) b ≤ t * Real.sqrt (invMetricSq K z b) :=
      le_trans (neg_le_abs _) hcs
    have h3 : t * Real.sqrt (invMetricSq K z b) = u * (r * t) := by
      dsimp only [r]; field_simp [ne_of_gt hu_pos]
    linarith
  have hr_nn : 0 ≤ r := div_nonneg (Real.sqrt_nonneg _) (le_of_lt hu_pos)
  have ht_nn : 0 ≤ t := Real.sqrt_nonneg _
  have h1rt_pos : 0 < 1 + r * t := by nlinarith
  -- Bound the log-determinant term
  have hterm1 : (1 / 2 : ℝ) * Real.log (1 + (r * (1 - q) / (1 + r * t)) ^ 2) ≤
      (1 / 2 : ℝ) * Real.log (1 + invMetricSq K y b / splus ^ 2) := by
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply Real.log_le_log (by positivity)
    apply add_le_add (le_refl 1)
    have hfrac : (r * (1 - q) / (1 + r * t)) ^ 2 =
        (1 - q) ^ 2 * invMetricSq K z b / (u * (1 + r * t)) ^ 2 := by
      dsimp only [r]
      rw [div_pow, mul_pow, div_pow, Real.sq_sqrt (invMetricSq_nonneg hz b)]
      field_simp [ne_of_gt hu_pos, ne_of_gt h1rt_pos]
    rw [hfrac]
    calc
      (1 - q) ^ 2 * invMetricSq K z b / (u * (1 + r * t)) ^ 2
        ≤ invMetricSq K y b / (u * (1 + r * t)) ^ 2 :=
          div_le_div_of_nonneg_right hquad_ge (by positivity)
      _ ≤ invMetricSq K y b / splus ^ 2 :=
          div_le_div_of_nonneg_left (invMetricSq_nonneg hyK b) (pow_pos hsplus_pos 2)
            (pow_le_pow_left₀ (le_of_lt hsplus_pos) hsplus_le 2)
  -- Bound the logarithmic slack term `log(ρ / s_+(y)) ≥ -2 η r - r t`
  have hterm2 : -2 * eta * r - r * t ≤ Real.log (ρ / splus) := by
    have hsplit : Real.log (ρ / splus) = Real.log (ρ / u) - Real.log (splus / u) := by
      rw [Real.log_div (ne_of_gt hρ) (ne_of_gt hsplus_pos),
        Real.log_div (ne_of_gt hρ) (ne_of_gt hu_pos),
        Real.log_div (ne_of_gt hsplus_pos) (ne_of_gt hu_pos)]
      ring
    rw [hsplit]
    have hetar_le : eta * r ≤ 1 / 2 := by
      unfold eta at *
      nlinarith
    have hpart1 : -2 * (eta * r) ≤ Real.log (ρ / u) := by
      calc -2 * (eta * r) ≤ Real.log (1 - eta * r) :=
            log_one_sub_ge_neg_two_mul (mul_nonneg (by unfold eta; norm_num) hr_nn) hetar_le
        _ ≤ Real.log (ρ / u) := Real.log_le_log (by linarith) hρ_div_u
    have hpart2 : Real.log (splus / u) ≤ r * t := by
      calc Real.log (splus / u) ≤ Real.log (1 + r * t) :=
            Real.log_le_log (div_pos hsplus_pos hu_pos) ((div_le_iff₀ hu_pos).mpr (by linarith))
        _ ≤ r * t := log_one_add_le (mul_nonneg hr_nn ht_nn)
    linarith
  have hlam_pos : 0 < lam := by unfold lam; norm_num
  have hmul2 := mul_le_mul_of_nonneg_left hterm2 (le_of_lt hlam_pos)
  linarith

/-! ### Proposition 12 (`prop:progress`): Constant Barrier Potential Progress `≥ 1/1024` -/

/-- Auxiliary minimum of `(3/4) t - log(1 + t)` on `t ≥ 0`: always `> -38 / 1000`. -/
lemma three_fourths_sub_log_gt {t : ℝ} (ht : 0 ≤ t) :
    -(38 / 1000 : ℝ) < (3 / 4 : ℝ) * t - Real.log (1 + t) := by
  let g : ℝ → ℝ := fun s => (3 / 4 : ℝ) * s - Real.log (1 + s)
  have hg_deriv : ∀ s : ℝ, 0 ≤ s → HasDerivAt g (3 / 4 - 1 / (1 + s)) s := by
    intro s hs
    have h1 : HasDerivAt (fun x => (3 / 4 : ℝ) * x) (3 / 4) s := by simpa using (hasDerivAt_id s).const_mul (3 / 4)
    have h2 : HasDerivAt (fun x => Real.log (1 + x)) (1 / (1 + s)) s := by
      simpa using ((hasDerivAt_id' s).const_add 1).log (by linarith)
    exact h1.fun_sub h2
  have hmin : g (1 / 3) ≤ g t := by
    rcases le_total t (1 / 3) with hle | hge
    · by_cases heq : t = 1 / 3
      · subst heq; exact le_refl _
      · have hlt : t < 1 / 3 := lt_of_le_of_ne hle heq
        have hcont : ContinuousOn g (Set.Icc t (1 / 3)) :=
          fun s hs => (hg_deriv s (le_trans ht hs.1)).continuousAt.continuousWithinAt
        have hdiff : DifferentiableOn ℝ g (Set.Ioo t (1 / 3)) :=
          fun s hs => (hg_deriv s (le_trans ht (le_of_lt hs.1))).differentiableAt.differentiableWithinAt
        rcases exists_deriv_eq_slope g hlt hcont hdiff with ⟨c, hc, hslope⟩
        rw [(hg_deriv c (le_trans ht (le_of_lt hc.1))).deriv] at hslope
        have hnp : (3 / 4 : ℝ) - 1 / (1 + c) ≤ 0 := by
          have h1c : 0 < 1 + c := by linarith [hc.1]
          rw [sub_nonpos, le_div_iff₀ h1c]; linarith [hc.2]
        rw [hslope] at hnp
        rcases div_nonpos_iff.mp hnp with ⟨_, h2⟩ | ⟨h1, _⟩
        · linarith
        · linarith
    · by_cases heq : 1 / 3 = t
      · rw [← heq]
      · have hlt : 1 / 3 < t := lt_of_le_of_ne hge heq
        have hcont : ContinuousOn g (Set.Icc (1 / 3) t) :=
          fun s hs => (hg_deriv s (by linarith [hs.1])).continuousAt.continuousWithinAt
        have hdiff : DifferentiableOn ℝ g (Set.Ioo (1 / 3) t) :=
          fun s hs => (hg_deriv s (by linarith [hs.1])).differentiableAt.differentiableWithinAt
        rcases exists_deriv_eq_slope g hlt hcont hdiff with ⟨c, hc, hslope⟩
        rw [(hg_deriv c (by linarith [hc.1])).deriv] at hslope
        have hnn : 0 ≤ (3 / 4 : ℝ) - 1 / (1 + c) := by
          have h1c : 0 < 1 + c := by linarith [hc.1]
          rw [sub_nonneg, div_le_iff₀ h1c]; linarith [hc.1]
        rw [hslope] at hnn
        rcases div_nonneg_iff.mp hnn with ⟨h1, _⟩ | ⟨_, h2⟩
        · linarith
        · linarith
  have hg13 : -(38 / 1000 : ℝ) < g (1 / 3) := by
    dsimp only [g]
    have h43 : 1 + (1 / 3 : ℝ) = 4 / 3 := by norm_num
    rw [h43]
    linarith [log_four_thirds_lt]
  exact lt_of_lt_of_le hg13 hmin

/-- Proposition 12 (`prop:progress`): Constant barrier potential progress `Φ_+ ≥ Ψ(z) + 1/1024 ≥ Φ + 1/1024`. -/
theorem prop_progress {n m : ℕ} {K : Polytope n m} {b : Fin n → ℝ} {ρ u : ℝ}
    (hρ : 0 < ρ) (hb : ∑ r : Fin n, |b r| ≤ 1)
    {z : Fin n → ℝ} (hz : IsCertifiedCenter K z)
    (hu_pos : 0 < u) (hρ_eq : ρ = dotProduct b z + u)
    (hr_ge : (1 / 5 : ℝ) ≤ Real.sqrt (invMetricSq K z b) / u)
    (hr_le : Real.sqrt (invMetricSq K z b) / u ≤ 1 / 4)
    (hρ_div_u : 1 - eta * (Real.sqrt (invMetricSq K z b) / u) ≤ ρ / u) :
    let Kplus := insertRow K b ρ hρ hb
    (∀ y : Fin n → ℝ, InIntPolytope Kplus y → psi K z + 1 / 1024 ≤ psi Kplus y) ∧
    psi K z + 1 / 1024 ≤ phiMin Kplus ∧
    phiMin K + 1 / 1024 ≤ phiMin Kplus := by
  intro Kplus
  have hpointwise : ∀ y : Fin n → ℝ, InIntPolytope Kplus y → psi K z + 1 / 1024 ≤ psi Kplus y := by
    intro y hy
    have hyK : InIntPolytope K y := (newrow_exact_identity hρ hb hy).1
    let p := (scaledA K z).mulVec (y - z)
    let t := metricNorm K z (y - z)
    let r := Real.sqrt (invMetricSq K z b) / u
    have ht_nn : 0 ≤ t := Real.sqrt_nonneg _
    -- Define `q = max 0 (max_i p_i)`
    have hq_exists : ∃ q : ℝ, 0 ≤ q ∧ q < 1 ∧ (∀ i : Fin m, p i ≤ q) ∧ (q = 0 ∨ ∃ i : Fin m, p i = q) := by
      have hp_lt1 := (lem_oldbar hz hyK).1
      by_cases hm0 : m = 0
      · subst hm0
        exact ⟨0, le_refl 0, one_pos, fun i => Fin.elim0 i, Or.inl rfl⟩
      · have hne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, Nat.pos_of_ne_zero hm0⟩, Finset.mem_univ _⟩
        rcases Finset.exists_max_image Finset.univ p hne with ⟨i0, _, hi0⟩
        by_cases hpos : 0 ≤ p i0
        · exact ⟨p i0, hpos, hp_lt1 i0, fun i => hi0 i (Finset.mem_univ i), Or.inr ⟨i0, rfl⟩⟩
        · exact ⟨0, le_refl 0, one_pos, fun i => le_trans (hi0 i (Finset.mem_univ i)) (le_of_lt (lt_of_not_ge hpos)), Or.inl rfl⟩
    rcases hq_exists with ⟨q, hq0, hq1, hq_ub, hq_att⟩
    have hold := lem_oldbar hz hyK
    have hphi_ge := hold.2.2 q hq0 hq_ub hq_att
    have hnew := lem_newrow hρ hb hz.1 hy hu_pos hρ_eq hρ_div_u hr_le hq1 hq_ub
    -- Combined eq. (15)
    have hcomb : lam * ((3 / 4 : ℝ) * t - Real.log (1 + t) + q ^ 3 / 3 + q ^ 4 / 4) -
        tau * t - lam * eta / 2 +
        (1 / 2 : ℝ) * Real.log (1 + (r * (1 - q) / (1 + r * t)) ^ 2) ≤
        psi Kplus y - psi K z := by
      have hlam_pos : 0 < lam := by unfold lam; norm_num
      have heta_pos : 0 < eta := by unfold eta; norm_num
      have h1 : lam * (LAux t + q ^ 3 / 3 + q ^ 4 / 4) ≤ lam * ∑ i : Fin m, phiAux (p i) :=
        mul_le_mul_of_nonneg_left hphi_ge (le_of_lt hlam_pos)
      have hr_le' : r ≤ 1 / 4 := hr_le
      have hrt : r * t ≤ (1 / 4 : ℝ) * t := mul_le_mul_of_nonneg_right hr_le' ht_nn
      have h2 : -(lam * (1 / 4 : ℝ) * t) ≤ -(lam * r * t) := by nlinarith
      have hlam_eta : 0 < lam * eta := mul_pos hlam_pos heta_pos
      have h3 : -(lam * eta / 2) ≤ -(2 * lam * eta * r) := by nlinarith
      unfold LAux at h1
      linarith [hold.2.1, hnew]
    have hlog_nn : 0 ≤ (1 / 2 : ℝ) * Real.log (1 + (r * (1 - q) / (1 + r * t)) ^ 2) := by
      have : (1 : ℝ) ≤ 1 + (r * (1 - q) / (1 + r * t)) ^ 2 := by nlinarith [sq_nonneg (r * (1 - q) / (1 + r * t))]
      exact mul_nonneg (by norm_num) (Real.log_nonneg this)
    -- Three exhaustive cases
    by_cases ht1 : 1 ≤ t
    · -- Case 1: `t ≥ 1`
      let g1 : ℝ → ℝ := fun s => lam * ((3 / 4 : ℝ) * s - Real.log (1 + s)) - tau * s
      have hg1_deriv : ∀ s : ℝ, 1 ≤ s → HasDerivAt g1 (lam * (3 / 4 - 1 / (1 + s)) - tau) s := by
        intro s hs
        have hd1 : HasDerivAt (fun x => (3 / 4 : ℝ) * x) (3 / 4) s := by simpa using (hasDerivAt_id s).const_mul (3 / 4)
        have hd2 : HasDerivAt (fun x => Real.log (1 + x)) (1 / (1 + s)) s := by
          simpa using ((hasDerivAt_id' s).const_add 1).log (by linarith)
        have hd3 : HasDerivAt (fun x => tau * x) tau s := by simpa using (hasDerivAt_id s).const_mul tau
        exact ((hd1.fun_sub hd2).const_mul lam).fun_sub hd3
      have hg1_ge : g1 1 ≤ g1 t := by
        by_cases heq : 1 = t
        · rw [← heq]
        · have hlt : 1 < t := lt_of_le_of_ne ht1 heq
          have hcont : ContinuousOn g1 (Set.Icc 1 t) :=
            fun s hs => (hg1_deriv s hs.1).continuousAt.continuousWithinAt
          have hdiff : DifferentiableOn ℝ g1 (Set.Ioo 1 t) :=
            fun s hs => (hg1_deriv s (le_of_lt hs.1)).differentiableAt.differentiableWithinAt
          rcases exists_deriv_eq_slope g1 hlt hcont hdiff with ⟨c, hc, hslope⟩
          rw [(hg1_deriv c (le_of_lt hc.1)).deriv] at hslope
          have hpos_d : 0 ≤ lam * (3 / 4 - 1 / (1 + c)) - tau := by
            have hinv : 1 / (1 + c) ≤ 1 / 2 := by
              rw [div_le_div_iff₀ (by linarith [hc.1]) (by norm_num)]; linarith [hc.1]
            unfold lam tau; linarith
          rw [hslope] at hpos_d
          rcases div_nonneg_iff.mp hpos_d with ⟨h1, _⟩ | ⟨_, h2⟩
          · linarith
          · linarith
      have hq_nn : 0 ≤ lam * (q ^ 3 / 3 + q ^ 4 / 4) := by unfold lam; positivity
      have hg1_val : 1 / 1024 < g1 1 - lam * eta / 2 := by
        dsimp only [g1]
        have h11 : (1 : ℝ) + 1 = 2 := by norm_num
        rw [h11]
        have hl2 := log_two_lt_seven_tenths
        unfold lam tau eta; linarith
      dsimp only [g1] at hg1_ge hg1_val
      linarith
    · push Not at ht1
      have h34 := three_fourths_sub_log_gt ht_nn
      by_cases hq_half : 1 / 2 ≤ q
      · -- Case 2: `0 ≤ t < 1` and `q ≥ 1/2`
        have hq3 : (1 / 2 : ℝ) ^ 3 ≤ q ^ 3 := pow_le_pow_left₀ (by norm_num) hq_half 3
        have hq4 : (1 / 2 : ℝ) ^ 4 ≤ q ^ 4 := pow_le_pow_left₀ (by norm_num) hq_half 4
        have htau_t : tau * t ≤ tau := by unfold tau; nlinarith
        unfold lam tau eta at hcomb
        unfold tau at htau_t
        linarith
      · -- Case 3: `0 ≤ t < 1` and `0 ≤ q < 1/2`
        push Not at hq_half
        have hfrac_ge : (1 / 12 : ℝ) ≤ r * (1 - q) / (1 + r * t) := by
          have hr_pos : 0 < r := by linarith
          have h1rt_pos : 0 < 1 + r * t := by nlinarith
          have h1 : (1 / 5 : ℝ) / (1 + (1 / 5 : ℝ) * t) ≤ r / (1 + r * t) := by
            rw [div_le_div_iff₀ (by linarith) h1rt_pos]; nlinarith
          have h2 : (1 / 5 : ℝ) / (1 + (1 / 5 : ℝ) * 1) ≤ (1 / 5 : ℝ) / (1 + (1 / 5 : ℝ) * t) := by
            apply div_le_div_of_nonneg_left (by norm_num) (by linarith); linarith
          have h3 : (1 / 6 : ℝ) ≤ r / (1 + r * t) := by linarith
          have h4 : (1 / 6 : ℝ) * (1 / 2 : ℝ) ≤ (r / (1 + r * t)) * (1 - q) :=
            mul_le_mul h3 (by linarith) (by norm_num) (by linarith)
          have heq : (r / (1 + r * t)) * (1 - q) = r * (1 - q) / (1 + r * t) := by ring
          linarith
        have hsq_ge : (1 / 144 : ℝ) ≤ (r * (1 - q) / (1 + r * t)) ^ 2 := by
          have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 12) hfrac_ge 2
          norm_num at this; exact this
        have hlog_ge : (1 / 290 : ℝ) ≤ (1 / 2 : ℝ) * Real.log (1 + (r * (1 - q) / (1 + r * t)) ^ 2) := by
          have hmono : Real.log (1 + 1 / 144) ≤ Real.log (1 + (r * (1 - q) / (1 + r * t)) ^ 2) :=
            Real.log_le_log (by norm_num) (by linarith)
          have hdiv := log_one_add_ge_div (by norm_num : (0 : ℝ) ≤ 1 / 144)
          norm_num at hdiv
          linarith
        have hq_nn : 0 ≤ lam * (q ^ 3 / 3 + q ^ 4 / 4) := by unfold lam; positivity
        have htau_t : tau * t ≤ tau := by unfold tau; nlinarith
        unfold lam tau eta at hcomb
        unfold lam at hq_nn
        unfold tau at htau_t
        linarith
  have hphi_z : psi K z + 1 / 1024 ≤ phiMin Kplus := le_phiMin hpointwise
  have hphi_k : phiMin K + 1 / 1024 ≤ phiMin Kplus := by
    linarith [phiMin_le hz.1]
  exact ⟨hpointwise, hphi_z, hphi_k⟩

/-! ### Exact Rational Barrier Score `Q_K(y) = exp(16 Ψ(y))` & v1.1.0 Progress Check -/

theorem scoreQ_pos {n m : ℕ} {K : Polytope n m} {y : Fin n → ℝ} (hy : InIntPolytope K y) :
    0 < scoreQ K y := by
  unfold scoreQ
  have hdet := metricH_det_pos hy
  have hprod : 0 < ∏ i : Fin m, (K.rho i / slack K y i) :=
    Finset.prod_pos fun i _ => div_pos (K.rho_pos i) (slack_pos hy i)
  positivity

theorem log_scoreQ_eq {n m : ℕ} {K : Polytope n m} {y : Fin n → ℝ} (hy : InIntPolytope K y) :
    Real.log (scoreQ K y) = 16 * psi K y := by
  unfold scoreQ psi lam
  have hdet := metricH_det_pos hy
  have hprod : 0 < ∏ i : Fin m, (K.rho i / slack K y i) :=
    Finset.prod_pos fun i _ => div_pos (K.rho_pos i) (slack_pos hy i)
  rw [Real.log_mul (ne_of_gt (pow_pos hdet 8)) (ne_of_gt hprod), Real.log_pow,
    Real.log_prod fun i _ => ne_of_gt (div_pos (K.rho_pos i) (slack_pos hy i))]
  have hflip : ∑ i : Fin m, Real.log (K.rho i / slack K y i) =
      -(∑ i : Fin m, Real.log (slack K y i / K.rho i)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Real.log_div (ne_of_gt (K.rho_pos i)) (ne_of_gt (slack_pos hy i)),
      Real.log_div (ne_of_gt (slack_pos hy i)) (ne_of_gt (K.rho_pos i))]
    ring
  rw [hflip]
  ring

/-- v1.1.0 exact rational progress check: `63 * Q_+(y) ≥ 64 * Q(z)` strictly implies
`Ψ_+(y) - Ψ(z) > 1 / 1024`. -/
theorem rational_progress_check_sound {n m m' : ℕ} {K : Polytope n m} {K' : Polytope n m'}
    {z y : Fin n → ℝ} (hz : InIntPolytope K z) (hy : InIntPolytope K' y)
    (hQ : 64 * scoreQ K z ≤ 63 * scoreQ K' y) :
    psi K z + 1 / 1024 < psi K' y := by
  have hQz := scoreQ_pos hz
  have hQy := scoreQ_pos hy
  have hrat : (64 / 63 : ℝ) ≤ scoreQ K' y / scoreQ K z := by
    rw [div_le_div_iff₀ (by norm_num) hQz]; linarith
  have hexp := exp_one_div_64_lt_64_div_63
  have hlt : Real.exp (1 / 64 : ℝ) < scoreQ K' y / scoreQ K z := lt_of_lt_of_le hexp hrat
  have hlog := Real.log_lt_log (Real.exp_pos _) hlt
  rw [Real.log_exp, Real.log_div (ne_of_gt hQy) (ne_of_gt hQz),
    log_scoreQ_eq hy, log_scoreQ_eq hz] at hlog
  linarith

end StronglyPolySFM
