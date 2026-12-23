module

public import StronglyPolySFM.Defs
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# StronglyPolySFM.HybridBarrier

Section 3 of the manuscript:
- Cube lower bound `H(z) ⪰ 2 I` and positive definiteness of `H(z)` on `int(K)`;
- Elementary Loewner monotonicity (`0 ≺ A ⪯ B → B⁻¹ ⪯ A⁻¹`), Cauchy–Schwarz and triangle
  inequality in the local metric `H(z)`;
- Initial cube certified center at `z = 0`;
- Jacobi's determinant derivative formula (via factoring out `M(t₀)`) and matrix inverse derivative;
- Lemma 5 (`lem:hessian`): orthogonal projection `Π`, leverage scores `ℓ`, exact directional
  first and second derivatives of `Ψ`, Hessian sandwich `λ H ⪯ ∇²Ψ ⪯ (5 + λ) H`, convexity
  of `Ψ₁`, and existence + uniqueness of the interior minimizer `Φ = min_{int(K)} Ψ`;
- Lemma 6 (`lem:outer`): outer Dikin radius `‖y - z‖_{H(z)} ≤ B = 64 m` and slack floor
  `s_i(z) ≥ ρ_i / (1 + B)`;
- Lemma 7 (`lem:merge`): soundness of zero-query coordinate-agreement merging and block-merge
  construction preserving invariants (I1)–(I2).
-/

namespace StronglyPolySFM

open scoped BigOperators Matrix

/-! ### Clean Vector/Matrix Helpers -/

lemma dotProduct_single_const {n : ℕ} (r : Fin n) (c : ℝ) (y : Fin n → ℝ) :
    dotProduct (Pi.single r c : Fin n → ℝ) y = c * y r := by
  unfold dotProduct
  rw [Finset.sum_eq_single r]
  · simp
  · intro x _ hx; simp [hx]
  · intro h; exact absurd (Finset.mem_univ r) h

lemma dotProduct_mulVec_symm {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : Aᵀ = A)
    (u v : Fin n → ℝ) :
    dotProduct v (A.mulVec u) = dotProduct u (A.mulVec v) := by
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have hij : A j i = A i j := by
    have := congrFun (congrFun hA i) j
    simpa [Matrix.transpose_apply] using this
  rw [hij]; ring

lemma dotProduct_transpose_mulVec {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (u : Fin m → ℝ) (v : Fin n → ℝ) :
    dotProduct (Aᵀ.mulVec u) v = dotProduct u (A.mulVec v) := by
  simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-! ### Basic Polytope, Slack & Metric Matrix Properties -/

lemma zero_inIntPolytope {n m : ℕ} (K : Polytope n m) : InIntPolytope K 0 := by
  intro i
  simp [dotProduct, K.rho_pos i]

lemma zero_inPolytope {n m : ℕ} (K : Polytope n m) : InPolytope K 0 :=
  fun i => le_of_lt (zero_inIntPolytope K i)

lemma inIntPolytope_subset_inPolytope {n m : ℕ} {K : Polytope n m} {y : Fin n → ℝ}
    (hy : InIntPolytope K y) : InPolytope K y :=
  fun i => le_of_lt (hy i)

lemma inPolytope_coord_abs_le_one {n m : ℕ} {K : Polytope n m} {y : Fin n → ℝ}
    (hy : InPolytope K y) (r : Fin n) : |y r| ≤ 1 := by
  have hpos := hy ⟨2 * r.val, by have := K.cube_ge; omega⟩
  have hneg := hy ⟨2 * r.val + 1, by have := K.cube_ge; omega⟩
  rcases K.cube_pos r with ⟨ha1, hr1⟩
  rcases K.cube_neg r with ⟨ha2, hr2⟩
  rw [ha1, hr1, dotProduct_single_const, one_mul] at hpos
  rw [ha2, hr2, dotProduct_single_const] at hneg
  exact abs_le.mpr ⟨by linarith, hpos⟩

lemma inIntPolytope_coord_abs_lt_one {n m : ℕ} {K : Polytope n m} {y : Fin n → ℝ}
    (hy : InIntPolytope K y) (r : Fin n) : |y r| < 1 := by
  have hpos := hy ⟨2 * r.val, by have := K.cube_ge; omega⟩
  have hneg := hy ⟨2 * r.val + 1, by have := K.cube_ge; omega⟩
  rcases K.cube_pos r with ⟨ha1, hr1⟩
  rcases K.cube_neg r with ⟨ha2, hr2⟩
  rw [ha1, hr1, dotProduct_single_const, one_mul] at hpos
  rw [ha2, hr2, dotProduct_single_const] at hneg
  exact abs_lt.mpr ⟨by linarith, hpos⟩

lemma slack_pos {n m : ℕ} {K : Polytope n m} {z : Fin n → ℝ}
    (hz : InIntPolytope K z) (i : Fin m) : 0 < slack K z i := by
  unfold slack
  linarith [hz i]

lemma slack_zero {n m : ℕ} (K : Polytope n m) (i : Fin m) : slack K 0 i = K.rho i := by
  simp [slack, dotProduct]

lemma slack_le_rho_add_one {n m : ℕ} {K : Polytope n m} {z : Fin n → ℝ}
    (hz : InPolytope K z) (i : Fin m) : slack K z i ≤ K.rho i + 1 := by
  unfold slack
  have hdot : |dotProduct (K.a i) z| ≤ 1 := by
    calc
      |∑ r : Fin n, K.a i r * z r| ≤ ∑ r : Fin n, |K.a i r * z r| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ r : Fin n, |K.a i r| * |z r| := by simp_rw [abs_mul]
      _ ≤ ∑ r : Fin n, |K.a i r| * 1 :=
          Finset.sum_le_sum fun r _ =>
            mul_le_mul_of_nonneg_left (inPolytope_coord_abs_le_one hz r) (abs_nonneg _)
      _ = ∑ r : Fin n, |K.a i r| := by simp
      _ ≤ 1 := K.l1_le_one i
  linarith [(abs_le.mp hdot).1]

lemma metricSq_eq_sum_sq {n m : ℕ} (K : Polytope n m) (z v : Fin n → ℝ) :
    metricSq K z v = ∑ i : Fin m, ((scaledA K z).mulVec v i) ^ 2 := by
  unfold metricSq metricH
  rw [← Matrix.mulVec_mulVec, dotProduct_comm, dotProduct_transpose_mulVec]
  simp only [dotProduct, sq]

lemma scaledA_mulVec_apply {n m : ℕ} (K : Polytope n m) (z v : Fin n → ℝ) (i : Fin m) :
    (scaledA K z).mulVec v i = dotProduct (K.a i) v / slack K z i := by
  simp only [Matrix.mulVec, dotProduct, scaledA, div_eq_mul_inv]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun r _ => by ring

lemma metricH_transpose {n m : ℕ} (K : Polytope n m) (z : Fin n → ℝ) :
    (metricH K z)ᵀ = metricH K z := by
  simp [metricH, Matrix.transpose_mul]

lemma metricH_isHermitian {n m : ℕ} (K : Polytope n m) (z : Fin n → ℝ) :
    (metricH K z).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  exact metricH_transpose K z

/-- Elementary scalar inequality: `(1 - t)⁻² + (1 + t)⁻² ≥ 2` for `|t| < 1`. -/
lemma inv_sq_add_inv_sq_ge_two {t : ℝ} (ht : |t| < 1) :
    2 ≤ (1 - t)⁻¹ ^ 2 + (1 + t)⁻¹ ^ 2 := by
  have h1 : 0 < 1 - t := by linarith [(abs_lt.mp ht).2]
  have h2 : 0 < 1 + t := by linarith [(abs_lt.mp ht).1]
  have h12 : 0 < (1 - t) ^ 2 * (1 + t) ^ 2 := by positivity
  rw [inv_pow, inv_pow, inv_eq_one_div, inv_eq_one_div,
    div_add_div _ _ (ne_of_gt (pow_pos h1 2)) (ne_of_gt (pow_pos h2 2)), le_div_iff₀ h12]
  have ht2 : t ^ 2 ≤ 1 := by nlinarith [(abs_lt.mp ht).1, (abs_lt.mp ht).2]
  nlinarith [sq_nonneg t, sq_nonneg (t ^ 2)]

/-- Cube lower bound (Section 3): `H(z) ⪰ 2 I` at every interior point `z ∈ int(K)`. -/
theorem metricH_ge_two_I {n m : ℕ} {K : Polytope n m} {z : Fin n → ℝ}
    (hz : InIntPolytope K z) (v : Fin n → ℝ) :
    2 * ∑ r : Fin n, (v r) ^ 2 ≤ metricSq K z v := by
  rw [metricSq_eq_sum_sq]
  let fPos : Fin n → Fin m := fun r => ⟨2 * r.val, by have := K.cube_ge; omega⟩
  let fNeg : Fin n → Fin m := fun r => ⟨2 * r.val + 1, by have := K.cube_ge; omega⟩
  have hInjPos : Function.Injective fPos := by
    intro a b h; exact Fin.ext (by have := congrArg Fin.val h; dsimp [fPos] at this; omega)
  have hInjNeg : Function.Injective fNeg := by
    intro a b h; exact Fin.ext (by have := congrArg Fin.val h; dsimp [fNeg] at this; omega)
  have hDisj : Disjoint (Finset.univ.image fPos) (Finset.univ.image fNeg) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rcases Finset.mem_image.mp hx1 with ⟨a, _, rfl⟩
    rcases Finset.mem_image.mp hx2 with ⟨b, _, h⟩
    have := congrArg Fin.val h
    dsimp [fPos, fNeg] at this
    omega
  have hsub : Finset.univ.image fPos ∪ Finset.univ.image fNeg ⊆ (Finset.univ : Finset (Fin m)) :=
    Finset.subset_univ _
  have hle : ∑ i ∈ Finset.univ.image fPos ∪ Finset.univ.image fNeg,
      ((scaledA K z).mulVec v i) ^ 2 ≤ ∑ i : Fin m, ((scaledA K z).mulVec v i) ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => sq_nonneg _
  rw [Finset.sum_union hDisj, Finset.sum_image (fun a _ b _ h => hInjPos h),
    Finset.sum_image (fun a _ b _ h => hInjNeg h), ← Finset.sum_add_distrib] at hle
  refine le_trans ?_ hle
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun r _ => ?_
  have h1 : (scaledA K z).mulVec v (fPos r) = v r / (1 - z r) := by
    rw [scaledA_mulVec_apply]
    rcases K.cube_pos r with ⟨ha, hr⟩
    simp only [fPos, slack, ha, hr, dotProduct_single_const, one_mul]
  have h2 : (scaledA K z).mulVec v (fNeg r) = -v r / (1 + z r) := by
    rw [scaledA_mulVec_apply]
    rcases K.cube_neg r with ⟨ha, hr⟩
    simp only [fNeg, slack, ha, hr, dotProduct_single_const, neg_mul, one_mul, sub_neg_eq_add]
  rw [h1, h2]
  have hsc : (v r / (1 - z r)) ^ 2 + (-v r / (1 + z r)) ^ 2 =
      (v r) ^ 2 * ((1 - z r)⁻¹ ^ 2 + (1 + z r)⁻¹ ^ 2) := by
    rw [div_eq_mul_inv, div_eq_mul_inv]
    ring
  rw [hsc]
  have hge := inv_sq_add_inv_sq_ge_two (inIntPolytope_coord_abs_lt_one hz r)
  nlinarith [sq_nonneg (v r)]

theorem metricH_posDef {n m : ℕ} {K : Polytope n m} {z : Fin n → ℝ}
    (hz : InIntPolytope K z) : (metricH K z).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨metricH_isHermitian K z, fun v hv => ?_⟩
  simp only [star_trivial]
  have hpos : 0 < ∑ r : Fin n, (v r) ^ 2 := by
    have hex : ∃ r : Fin n, v r ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hv (funext hall)
    rcases hex with ⟨r, hr⟩
    exact Finset.sum_pos' (fun i _ => sq_nonneg (v i)) ⟨r, Finset.mem_univ r, sq_pos_of_ne_zero hr⟩
  have h2 := metricH_ge_two_I hz v
  unfold metricSq at h2
  linarith

theorem metricH_det_pos {n m : ℕ} {K : Polytope n m} {z : Fin n → ℝ}
    (hz : InIntPolytope K z) : 0 < (metricH K z).det :=
  (metricH_posDef hz).det_pos

theorem metricH_isUnit_det {n m : ℕ} {K : Polytope n m} {z : Fin n → ℝ}
    (hz : InIntPolytope K z) : IsUnit (metricH K z).det :=
  isUnit_iff_ne_zero.mpr (ne_of_gt (metricH_det_pos hz))

lemma metricH_inv_transpose {n m : ℕ} {K : Polytope n m} {z : Fin n → ℝ} :
    (metricH K z)⁻¹ᵀ = (metricH K z)⁻¹ := by
  rw [Matrix.transpose_nonsing_inv, metricH_transpose]

/-! ### Elementary Loewner Monotonicity, Cauchy–Schwarz & Triangle Inequality -/

/-- Three-line algebraic proof of Loewner monotonicity of matrix inversion:
if `A, B` are real symmetric positive definite with `xᵀ A x ≤ xᵀ B x` for all `x`,
then `wᵀ B⁻¹ w ≤ wᵀ A⁻¹ w` for all `w`. -/
theorem loewner_inv_antitone {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosDef) (hB : B.PosDef)
    (hle : ∀ x : Fin n → ℝ, dotProduct x (A.mulVec x) ≤ dotProduct x (B.mulVec x))
    (w : Fin n → ℝ) :
    dotProduct w (B⁻¹.mulVec w) ≤ dotProduct w (A⁻¹.mulVec w) := by
  have hAsym : Aᵀ = A := by
    have := hA.isHermitian
    rwa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] at this
  have hAu : IsUnit A.det := isUnit_iff_ne_zero.mpr (ne_of_gt hA.det_pos)
  have hBu : IsUnit B.det := isUnit_iff_ne_zero.mpr (ne_of_gt hB.det_pos)
  let u := B⁻¹.mulVec w
  let v := A⁻¹.mulVec w
  have hAv : A.mulVec v = w := by
    simp only [v, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A hAu, Matrix.one_mulVec]
  have hBu_eq : B.mulVec u = w := by
    simp only [u, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv B hBu, Matrix.one_mulVec]
  have hnonneg : 0 ≤ dotProduct (u - v) (A.mulVec (u - v)) := by
    by_cases h0 : u - v = 0
    · simp [h0]
    · exact le_of_lt (by simpa [star_trivial] using (Matrix.posDef_iff_dotProduct_mulVec.mp hA).2 h0)
  have hsym_uv : dotProduct v (A.mulVec u) = dotProduct u (A.mulVec v) :=
    dotProduct_mulVec_symm hAsym u v
  have hexp : dotProduct (u - v) (A.mulVec (u - v)) =
      dotProduct u (A.mulVec u) - 2 * dotProduct u w + dotProduct v w := by
    rw [Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub, hAv, hsym_uv, hAv]
    ring
  have huB : dotProduct u (B.mulVec u) = dotProduct w (B⁻¹.mulVec w) := by
    rw [hBu_eq, dotProduct_comm]
  have hvA : dotProduct v w = dotProduct w (A⁻¹.mulVec w) := dotProduct_comm v w
  have huw : dotProduct u w = dotProduct w (B⁻¹.mulVec w) := dotProduct_comm u w
  have hABu := hle u
  rw [huB] at hABu
  linarith

/-- Dual cube bound: `vᵀ H(z)⁻¹ v ≤ (1/2) ‖v‖₂²` at every interior point `z ∈ int(K)`. -/
theorem metricH_inv_le_half_I {n m : ℕ} {K : Polytope n m} {z : Fin n → ℝ}
    (hz : InIntPolytope K z) (v : Fin n → ℝ) :
    invMetricSq K z v ≤ (1 / 2 : ℝ) * ∑ r : Fin n, (v r) ^ 2 := by
  let twoI : Matrix (Fin n) (Fin n) ℝ := (2 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)
  have htwoI_quad : ∀ x : Fin n → ℝ, dotProduct x (twoI.mulVec x) = 2 * ∑ r : Fin n, (x r) ^ 2 := by
    intro x
    simp only [twoI, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct, Pi.smul_apply,
      smul_eq_mul, sq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => by ring
  have h2pos : twoI.PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨by simp [twoI, Matrix.IsHermitian], fun x hx => ?_⟩
    simp only [star_trivial]
    rw [htwoI_quad x]
    have hex : ∃ r : Fin n, x r ≠ 0 := by
      by_contra hall; push Not at hall; exact hx (funext hall)
    rcases hex with ⟨r, hr⟩
    have hsum : 0 < ∑ i : Fin n, (x i) ^ 2 :=
      Finset.sum_pos' (fun i _ => sq_nonneg (x i)) ⟨r, Finset.mem_univ r, sq_pos_of_ne_zero hr⟩
    linarith
  have hle : ∀ x : Fin n → ℝ, dotProduct x (twoI.mulVec x) ≤ dotProduct x ((metricH K z).mulVec x) := by
    intro x
    rw [htwoI_quad x]
    exact metricH_ge_two_I hz x
  have hinv := loewner_inv_antitone h2pos (metricH_posDef hz) hle v
  have htwoI_inv : twoI⁻¹ = ((1 / 2 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)) := by
    apply Matrix.inv_eq_right_inv
    simp [twoI]
  rw [htwoI_inv, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul] at hinv
  have hdot : dotProduct v v = ∑ r : Fin n, (v r) ^ 2 := by simp [dotProduct, sq]
  rw [hdot] at hinv
  exact hinv

lemma metricSq_nonneg {n m : ℕ} {K : Polytope n m} {z : Fin n → ℝ} (v : Fin n → ℝ) :
    0 ≤ metricSq K z v := by
  rw [metricSq_eq_sum_sq]
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma invMetricSq_nonneg {n m : ℕ} {K : Polytope n m} {z : Fin n → ℝ}
    (hz : InIntPolytope K z) (v : Fin n → ℝ) : 0 ≤ invMetricSq K z v := by
  have hinv : (metricH K z)⁻¹.PosDef := (metricH_posDef hz).inv
  by_cases hv : v = 0
  · simp [invMetricSq, hv]
  · exact le_of_lt (by simpa [invMetricSq, star_trivial] using (Matrix.posDef_iff_dotProduct_mulVec.mp hinv).2 hv)

/-- Local-metric Cauchy–Schwarz: `(xᵀ y)² ≤ (xᵀ H x) (yᵀ H⁻¹ y)`. -/
theorem metric_cauchy_schwarz_sq {n m : ℕ} {K : Polytope n m} {z : Fin n → ℝ}
    (hz : InIntPolytope K z) (x y : Fin n → ℝ) :
    (dotProduct x y) ^ 2 ≤ metricSq K z x * invMetricSq K z y := by
  have hHsym := metricH_transpose K z
  have hHu := metricH_isUnit_det hz
  let w := (metricH K z)⁻¹.mulVec y
  have hHw : (metricH K z).mulVec w = y := by
    simp only [w, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hHu, Matrix.one_mulVec]
  have hsym : dotProduct w ((metricH K z).mulVec x) = dotProduct x y := by
    rw [dotProduct_mulVec_symm hHsym x w, hHw]
  have hquad : ∀ t : ℝ, 0 ≤ metricSq K z x - 2 * t * dotProduct x y + t ^ 2 * invMetricSq K z y := by
    intro t
    have hnn := metricSq_nonneg (K := K) (z := z) (x - t • w)
    have hexp : metricSq K z (x - t • w) =
        metricSq K z x - 2 * t * dotProduct x y + t ^ 2 * invMetricSq K z y := by
      unfold metricSq invMetricSq
      rw [Matrix.mulVec_sub, Matrix.mulVec_smul, sub_dotProduct, dotProduct_sub, dotProduct_sub,
        smul_dotProduct, dotProduct_smul, smul_dotProduct, dotProduct_smul, hHw, hsym]
      have hwy : dotProduct w y = dotProduct y ((metricH K z)⁻¹.mulVec y) := dotProduct_comm w y
      rw [hwy]
      simp only [smul_eq_mul]
      ring
    linarith
  by_cases hy0 : invMetricSq K z y = 0
  · have hxy0 : dotProduct x y = 0 := by
      by_contra hne
      have h1 := hquad ((metricSq K z x + 1) / (2 * dotProduct x y))
      rw [hy0, mul_zero, add_zero] at h1
      have hcancel : 2 * ((metricSq K z x + 1) / (2 * dotProduct x y)) * dotProduct x y =
          metricSq K z x + 1 := by
        field_simp [hne]
      linarith
    simp [hxy0, hy0]
  · have hypos : 0 < invMetricSq K z y :=
      lt_of_le_of_ne (invMetricSq_nonneg hz y) (Ne.symm hy0)
    have h1 := hquad (dotProduct x y / invMetricSq K z y)
    have hsimp : metricSq K z x - 2 * (dotProduct x y / invMetricSq K z y) * dotProduct x y +
        (dotProduct x y / invMetricSq K z y) ^ 2 * invMetricSq K z y =
        metricSq K z x - (dotProduct x y) ^ 2 / invMetricSq K z y := by
      field_simp [ne_of_gt hypos]
      ring
    rw [hsimp] at h1
    have h2 : (dotProduct x y) ^ 2 / invMetricSq K z y ≤ metricSq K z x := by linarith
    exact (div_le_iff₀ hypos).mp h2

theorem metric_cauchy_schwarz {n m : ℕ} {K : Polytope n m} {z : Fin n → ℝ}
    (hz : InIntPolytope K z) (x y : Fin n → ℝ) :
    |dotProduct x y| ≤ metricNorm K z x * Real.sqrt (invMetricSq K z y) := by
  have hsq := metric_cauchy_schwarz_sq hz x y
  unfold metricNorm
  rw [← Real.sqrt_mul (metricSq_nonneg x), ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt hsq

/-- Primal Cauchy–Schwarz: `(xᵀ H y)² ≤ (xᵀ H x)(yᵀ H y)`. -/
theorem metric_primal_cs_sq {n m : ℕ} (K : Polytope n m) (z x y : Fin n → ℝ) :
    (dotProduct x ((metricH K z).mulVec y)) ^ 2 ≤ metricSq K z x * metricSq K z y := by
  have hsym : dotProduct y ((metricH K z).mulVec x) = dotProduct x ((metricH K z).mulVec y) :=
    dotProduct_mulVec_symm (metricH_transpose K z) x y
  have hquad : ∀ t : ℝ, 0 ≤ metricSq K z x - 2 * t * dotProduct x ((metricH K z).mulVec y) +
      t ^ 2 * metricSq K z y := by
    intro t
    have hnn := metricSq_nonneg (K := K) (z := z) (x - t • y)
    have hexp : metricSq K z (x - t • y) =
        metricSq K z x - 2 * t * dotProduct x ((metricH K z).mulVec y) +
          t ^ 2 * metricSq K z y := by
      unfold metricSq
      rw [Matrix.mulVec_sub, Matrix.mulVec_smul, sub_dotProduct, dotProduct_sub, dotProduct_sub,
        smul_dotProduct, dotProduct_smul, smul_dotProduct, dotProduct_smul, hsym]
      simp only [smul_eq_mul]
      ring
    linarith
  by_cases hy0 : metricSq K z y = 0
  · have hxy0 : dotProduct x ((metricH K z).mulVec y) = 0 := by
      by_contra hne
      have h1 := hquad ((metricSq K z x + 1) / (2 * dotProduct x ((metricH K z).mulVec y)))
      rw [hy0, mul_zero, add_zero] at h1
      have hcancel : 2 * ((metricSq K z x + 1) / (2 * dotProduct x ((metricH K z).mulVec y))) *
          dotProduct x ((metricH K z).mulVec y) = metricSq K z x + 1 := by
        field_simp [hne]
      linarith
    simp [hxy0, hy0]
  · have hypos : 0 < metricSq K z y := lt_of_le_of_ne (metricSq_nonneg y) (Ne.symm hy0)
    have h1 := hquad (dotProduct x ((metricH K z).mulVec y) / metricSq K z y)
    have hsimp : metricSq K z x -
        2 * (dotProduct x ((metricH K z).mulVec y) / metricSq K z y) *
          dotProduct x ((metricH K z).mulVec y) +
        (dotProduct x ((metricH K z).mulVec y) / metricSq K z y) ^ 2 * metricSq K z y =
        metricSq K z x - (dotProduct x ((metricH K z).mulVec y)) ^ 2 / metricSq K z y := by
      field_simp [ne_of_gt hypos]
      ring
    rw [hsimp] at h1
    exact (div_le_iff₀ hypos).mp (by linarith)

/-- Triangle inequality for the local metric norm `‖x + y‖_H ≤ ‖x‖_H + ‖y‖_H`. -/
theorem metricNorm_add_le {n m : ℕ} (K : Polytope n m) (z x y : Fin n → ℝ) :
    metricNorm K z (x + y) ≤ metricNorm K z x + metricNorm K z y := by
  have hsym : dotProduct y ((metricH K z).mulVec x) = dotProduct x ((metricH K z).mulVec y) :=
    dotProduct_mulVec_symm (metricH_transpose K z) x y
  have hexp : metricSq K z (x + y) =
      metricSq K z x + 2 * dotProduct x ((metricH K z).mulVec y) + metricSq K z y := by
    unfold metricSq
    rw [Matrix.mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add, hsym]
    ring
  have hcs : dotProduct x ((metricH K z).mulVec y) ≤ metricNorm K z x * metricNorm K z y := by
    unfold metricNorm
    rw [← Real.sqrt_mul (metricSq_nonneg x)]
    exact le_trans (le_abs_self _) (by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (metric_primal_cs_sq K z x y))
  have hsq : metricSq K z (x + y) ≤ (metricNorm K z x + metricNorm K z y) ^ 2 := by
    have hx : metricNorm K z x ^ 2 = metricSq K z x := Real.sq_sqrt (metricSq_nonneg x)
    have hy : metricNorm K z y ^ 2 = metricSq K z y := Real.sq_sqrt (metricSq_nonneg y)
    nlinarith
  unfold metricNorm
  exact Real.sqrt_le_iff.mpr ⟨by positivity, hsq⟩

lemma metricNorm_neg {n m : ℕ} (K : Polytope n m) (z x : Fin n → ℝ) :
    metricNorm K z (-x) = metricNorm K z x := by
  unfold metricNorm metricSq
  simp [Matrix.mulVec_neg]

lemma metricNorm_smul {n m : ℕ} (K : Polytope n m) (z : Fin n → ℝ) (c : ℝ) (x : Fin n → ℝ) :
    metricNorm K z (c • x) = |c| * metricNorm K z x := by
  unfold metricNorm metricSq
  rw [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
    ← mul_assoc, ← sq, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

/-! ### Projection Matrix `Π` & Leverage Score Identities (Lemma 5, Part 1) -/

theorem projPi_properties {n m : ℕ} {K : Polytope n m} {z : Fin n → ℝ}
    (hz : InIntPolytope K z) :
    (projPi K z)ᵀ = projPi K z ∧
    projPi K z * projPi K z = projPi K z ∧
    (∀ i : Fin m, ∑ j : Fin m, (projPi K z i j) ^ 2 = lev K z i) ∧
    (∀ i : Fin m, 0 ≤ lev K z i ∧ lev K z i ≤ 1) ∧
    (∑ i : Fin m, lev K z i = (n : ℝ)) := by
  have hHu := metricH_isUnit_det hz
  have htrans : (projPi K z)ᵀ = projPi K z := by
    unfold projPi
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      metricH_inv_transpose, Matrix.mul_assoc]
  have hidem : projPi K z * projPi K z = projPi K z := by
    unfold projPi
    calc
      scaledA K z * (metricH K z)⁻¹ * (scaledA K z)ᵀ *
          (scaledA K z * (metricH K z)⁻¹ * (scaledA K z)ᵀ)
        = scaledA K z * (metricH K z)⁻¹ * (((scaledA K z)ᵀ * scaledA K z) * (metricH K z)⁻¹) *
            (scaledA K z)ᵀ := by simp only [Matrix.mul_assoc]
      _ = scaledA K z * (metricH K z)⁻¹ * (1 : Matrix (Fin n) (Fin n) ℝ) * (scaledA K z)ᵀ := by
          rw [show (scaledA K z)ᵀ * scaledA K z = metricH K z from rfl,
            Matrix.mul_nonsing_inv _ hHu]
      _ = scaledA K z * (metricH K z)⁻¹ * (scaledA K z)ᵀ := by simp
  have hsq : ∀ i : Fin m, ∑ j : Fin m, (projPi K z i j) ^ 2 = lev K z i := by
    intro i
    have hdiag := congrFun (congrFun hidem i) i
    simp only [Matrix.mul_apply, lev] at hdiag ⊢
    rw [← hdiag]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hji : projPi K z j i = projPi K z i j := by
      have := congrFun (congrFun htrans i) j
      simpa [Matrix.transpose_apply] using this
    rw [hji, sq]
  have hbounds : ∀ i : Fin m, 0 ≤ lev K z i ∧ lev K z i ≤ 1 := by
    intro i
    have h0 : 0 ≤ lev K z i := by
      rw [← hsq i]
      exact Finset.sum_nonneg fun _ _ => sq_nonneg _
    have h1 : (lev K z i) ^ 2 ≤ lev K z i := by
      have hsingle : (projPi K z i i) ^ 2 ≤ ∑ j : Fin m, (projPi K z i j) ^ 2 :=
        Finset.single_le_sum (fun j _ => sq_nonneg (projPi K z i j)) (Finset.mem_univ i)
      rwa [hsq i] at hsingle
    exact ⟨h0, by nlinarith⟩
  have htr : ∑ i : Fin m, lev K z i = (n : ℝ) := by
    have h1 : ∑ i : Fin m, lev K z i = Matrix.trace (projPi K z) := rfl
    rw [h1]
    unfold projPi
    rw [Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc,
      show (scaledA K z)ᵀ * scaledA K z = metricH K z from rfl,
      Matrix.nonsing_inv_mul _ hHu, Matrix.trace_one, Fintype.card_fin]
  exact ⟨htrans, hidem, hsq, hbounds, htr⟩

/-! ### Initial Cube Certified Center at `z = 0` -/

theorem cube_zero_certified (n : ℕ) :
    InIntPolytope (cubePolytope n) 0 ∧
    metricH (cubePolytope n) 0 = (2 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) ∧
    gradPsi (cubePolytope n) 0 = 0 ∧
    psi (cubePolytope n) 0 = ((n : ℝ) / 2) * Real.log 2 ∧
    IsCertifiedCenter (cubePolytope n) 0 := by
  have hz0 : InIntPolytope (cubePolytope n) 0 := zero_inIntPolytope (cubePolytope n)
  let fPos : Fin n → Fin (2 * n) := fun j => ⟨2 * j.val, by omega⟩
  let fNeg : Fin n → Fin (2 * n) := fun j => ⟨2 * j.val + 1, by omega⟩
  have hsplit : (Finset.univ : Finset (Fin (2 * n))) =
      Finset.univ.image fPos ∪ Finset.univ.image fNeg := by
    ext i
    simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_image, true_and, true_iff]
    by_cases hev : i.val % 2 = 0
    · left; exact ⟨⟨i.val / 2, by omega⟩, Fin.ext (by dsimp [fPos]; omega)⟩
    · right; exact ⟨⟨i.val / 2, by omega⟩, Fin.ext (by dsimp [fNeg]; omega)⟩
  have hDisj : Disjoint (Finset.univ.image fPos) (Finset.univ.image fNeg) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rcases Finset.mem_image.mp hx1 with ⟨a, _, rfl⟩
    rcases Finset.mem_image.mp hx2 with ⟨b, _, h⟩
    have := congrArg Fin.val h; dsimp [fPos, fNeg] at this; omega
  have hInjP : Function.Injective fPos := fun a b h =>
    Fin.ext (by have := congrArg Fin.val h; dsimp [fPos] at this; omega)
  have hInjN : Function.Injective fNeg := fun a b h =>
    Fin.ext (by have := congrArg Fin.val h; dsimp [fNeg] at this; omega)
  have hH0 : metricH (cubePolytope n) 0 = (2 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
    ext r s
    simp only [metricH, Matrix.mul_apply, Matrix.transpose_apply, scaledA, slack_zero,
      Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    have hrow : ∀ i : Fin (2 * n), (cubePolytope n).rho i = 1 := fun _ => rfl
    simp_rw [hrow, div_one]
    rw [hsplit, Finset.sum_union hDisj,
      Finset.sum_image (fun a _ b _ h => hInjP h),
      Finset.sum_image (fun a _ b _ h => hInjN h)]
    have hP : ∀ j : Fin n, (cubePolytope n).a (fPos j) = Pi.single j 1 := fun j =>
      ((cubePolytope n).cube_pos j).1
    have hN : ∀ j : Fin n, (cubePolytope n).a (fNeg j) = Pi.single j (-1) := fun j =>
      ((cubePolytope n).cube_neg j).1
    simp_rw [hP, hN]
    by_cases hrs : r = s
    · subst hrs
      simp [Pi.single_apply]
      ring
    · simp only [hrs, ↓reduceIte, mul_zero]
      have h1 : ∀ j : Fin n, (Pi.single j (1 : ℝ) : Fin n → ℝ) r *
          (Pi.single j (1 : ℝ) : Fin n → ℝ) s = 0 := by
        intro j; by_cases hj : r = j
        · subst hj; simp [Ne.symm hrs]
        · simp [hj]
      have h2 : ∀ j : Fin n, (Pi.single j (-1 : ℝ) : Fin n → ℝ) r *
          (Pi.single j (-1 : ℝ) : Fin n → ℝ) s = 0 := by
        intro j; by_cases hj : r = j
        · subst hj; simp [Ne.symm hrs]
        · simp [hj]
      simp [h1, h2]
  have hHinv : (metricH (cubePolytope n) 0)⁻¹ = ((1 / 2 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)) := by
    rw [hH0]
    apply Matrix.inv_eq_right_inv
    simp
  have hlev : ∀ i : Fin (2 * n), lev (cubePolytope n) 0 i = 1 / 2 := by
    intro i
    simp only [lev, projPi, hHinv, Matrix.mul_smul, Matrix.mul_one,
      Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply, scaledA, slack_zero, smul_eq_mul]
    have hrho : (cubePolytope n).rho i = 1 := rfl
    simp_rw [hrho, div_one]
    dsimp [cubePolytope]
    split_ifs <;> simp [Pi.single_apply]
  have hgrad : gradPsi (cubePolytope n) 0 = 0 := by
    funext r
    simp only [gradPsi, Matrix.mulVec, dotProduct, Matrix.transpose_apply, scaledA, slack_zero,
      hlev, Pi.zero_apply]
    have hrho : ∀ i : Fin (2 * n), (cubePolytope n).rho i = 1 := fun _ => rfl
    simp_rw [hrho, div_one]
    rw [hsplit, Finset.sum_union hDisj,
      Finset.sum_image (fun a _ b _ h => hInjP h),
      Finset.sum_image (fun a _ b _ h => hInjN h), ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun j _ => ?_
    have hP : (cubePolytope n).a (fPos j) = Pi.single j 1 := ((cubePolytope n).cube_pos j).1
    have hN : (cubePolytope n).a (fNeg j) = Pi.single j (-1) := ((cubePolytope n).cube_neg j).1
    rw [hP, hN]
    by_cases hj : r = j
    · subst hj; simp
    · simp [hj]
  have hpsi : psi (cubePolytope n) 0 = ((n : ℝ) / 2) * Real.log 2 := by
    unfold psi
    rw [hH0, Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one, Real.log_pow]
    have hlog0 : ∑ i : Fin (2 * n), Real.log (slack (cubePolytope n) 0 i / (cubePolytope n).rho i) = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [slack_zero, div_self (ne_of_gt ((cubePolytope n).rho_pos i)), Real.log_one]
    rw [hlog0, mul_zero, sub_zero]
    ring
  have hcert : IsCertifiedCenter (cubePolytope n) 0 := by
    refine ⟨hz0, ?_⟩
    simp only [invMetricSq, hgrad, Matrix.mulVec_zero, dotProduct_zero]
    positivity
  exact ⟨hz0, hH0, hgrad, hpsi, hcert⟩

/-! ### Jacobi's Determinant Derivative & Matrix Inverse Derivative -/

/-- Derivative of `t ↦ det(1 + N(t))` at `t₀` when `N(t₀) = 0` equals `trace(N'(t₀))`. -/
lemma hasDerivAt_det_one_add {n : ℕ} (N N' : ℝ → Matrix (Fin n) (Fin n) ℝ) (t₀ : ℝ)
    (hN0 : N t₀ = 0)
    (hderiv : ∀ i j : Fin n, HasDerivAt (fun t => N t i j) (N' t₀ i j) t₀) :
    HasDerivAt (fun t => (1 + N t).det) (Matrix.trace (N' t₀)) t₀ := by
  have hdet : (fun t => (1 + N t).det) =
      fun t => ∑ σ : Equiv.Perm (Fin n), ((Equiv.Perm.sign σ : ℤ) : ℝ) *
        ∏ i : Fin n, ((1 : Matrix (Fin n) (Fin n) ℝ) (σ i) i + N t (σ i) i) := by
    funext t
    rw [Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp [Units.smul_def, zsmul_eq_mul]
  rw [hdet]
  have hterm : ∀ σ : Equiv.Perm (Fin n),
      HasDerivAt
        (fun t => ((Equiv.Perm.sign σ : ℤ) : ℝ) *
          ∏ i : Fin n, ((1 : Matrix (Fin n) (Fin n) ℝ) (σ i) i + N t (σ i) i))
        (if σ = 1 then Matrix.trace (N' t₀) else 0) t₀ := by
    intro σ
    have hprod : HasDerivAt
        (fun t => ∏ i : Fin n, ((1 : Matrix (Fin n) (Fin n) ℝ) (σ i) i + N t (σ i) i))
        (∑ j : Fin n,
          (∏ i ∈ Finset.univ.erase j, ((1 : Matrix (Fin n) (Fin n) ℝ) (σ i) i + N t₀ (σ i) i)) *
            N' t₀ (σ j) j) t₀ := by
      have := HasDerivAt.fun_finsetProd (u := (Finset.univ : Finset (Fin n)))
        (f := fun i t => (1 : Matrix (Fin n) (Fin n) ℝ) (σ i) i + N t (σ i) i)
        (f' := fun i => N' t₀ (σ i) i) (x := t₀)
        (fun i _ => (hderiv (σ i) i).const_add _)
      convert this using 1
    have hmul := hprod.const_mul ((Equiv.Perm.sign σ : ℤ) : ℝ)
    convert hmul using 1
    by_cases hσ : σ = 1
    · subst hσ
      simp only [↓reduceIte, Equiv.Perm.sign_one, Units.val_one, Int.cast_one, one_mul,
        Equiv.Perm.coe_one, id_eq, hN0, Matrix.zero_apply, add_zero, Matrix.trace, Matrix.diag]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hprod1 : ∏ x ∈ Finset.univ.erase j, (1 : Matrix (Fin n) (Fin n) ℝ) ((1 : Equiv.Perm (Fin n)) x) x = 1 :=
        Finset.prod_eq_one fun x _ => Matrix.one_apply_eq x
      rw [hprod1, one_mul]
    · simp only [hσ, ↓reduceIte]
      have hex : ∃ a : Fin n, σ a ≠ a := by
        by_contra hall; push Not at hall
        exact hσ (Equiv.ext hall)
      rcases hex with ⟨a, ha⟩
      have hb : σ (σ a) ≠ σ a := fun h => ha (σ.injective h)
      symm
      rw [mul_eq_zero]
      right
      refine Finset.sum_eq_zero fun j _ => ?_
      have hex0 : ∃ i ∈ Finset.univ.erase j, σ i ≠ i := by
        by_cases hja : j = a
        · exact ⟨σ a, Finset.mem_erase.mpr ⟨hja.symm ▸ ha, Finset.mem_univ _⟩, hb⟩
        · exact ⟨a, Finset.mem_erase.mpr ⟨Ne.symm hja, Finset.mem_univ _⟩, ha⟩
      rcases hex0 with ⟨i, hi, hσi⟩
      have hprod0 : ∏ k ∈ Finset.univ.erase j,
          ((1 : Matrix (Fin n) (Fin n) ℝ) (σ k) k + N t₀ (σ k) k) = 0 := by
        refine Finset.prod_eq_zero hi ?_
        simp [hN0, Matrix.one_apply_ne hσi]
      rw [hprod0, zero_mul]
  have hsum := HasDerivAt.fun_sum (u := Finset.univ) (fun σ _ => hterm σ)
  convert hsum using 1
  simp

/-- Jacobi's formula: for a differentiable curve of matrices `M(t)` with `IsUnit (M t₀).det`,
`(det M)'(t₀) = det(M t₀) * trace((M t₀)⁻¹ * M'(t₀))`. -/
theorem hasDerivAt_det_matrix {n : ℕ} (M : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (M' : Matrix (Fin n) (Fin n) ℝ) (t₀ : ℝ)
    (hU : IsUnit (M t₀).det)
    (hderiv : ∀ i j : Fin n, HasDerivAt (fun t => M t i j) (M' i j) t₀) :
    HasDerivAt (fun t => (M t).det) ((M t₀).det * Matrix.trace ((M t₀)⁻¹ * M')) t₀ := by
  let N : ℝ → Matrix (Fin n) (Fin n) ℝ := fun t => (M t₀)⁻¹ * (M t - M t₀)
  let N' : ℝ → Matrix (Fin n) (Fin n) ℝ := fun _ => (M t₀)⁻¹ * M'
  have hfac : ∀ t, (M t).det = (M t₀).det * (1 + N t).det := by
    intro t
    rw [← Matrix.det_mul, Matrix.mul_add, Matrix.mul_one]
    congr 1
    simp only [N, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hU, Matrix.one_mul]
    abel
  have hfun : (fun t => (M t).det) = fun t => (M t₀).det * (1 + N t).det := funext hfac
  rw [hfun]
  apply HasDerivAt.const_mul
  apply hasDerivAt_det_one_add N N' t₀
  · simp [N]
  · intro i j
    simp only [N, N', Matrix.mul_apply, Matrix.sub_apply]
    have h1 : ∀ k : Fin n,
        HasDerivAt (fun t => (M t₀)⁻¹ i k * (M t k j - M t₀ k j)) ((M t₀)⁻¹ i k * M' k j) t₀ := by
      intro k
      exact ((hderiv k j).sub_const (M t₀ k j)).const_mul ((M t₀)⁻¹ i k)
    exact HasDerivAt.fun_sum fun k _ => h1 k

/-- Derivative of `t ↦ log det M(t)` when `0 < det M(t₀)`. -/
theorem hasDerivAt_log_det_matrix {n : ℕ} (M : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (M' : Matrix (Fin n) (Fin n) ℝ) (t₀ : ℝ)
    (hpos : 0 < (M t₀).det)
    (hderiv : ∀ i j : Fin n, HasDerivAt (fun t => M t i j) (M' i j) t₀) :
    HasDerivAt (fun t => Real.log (M t).det) (Matrix.trace ((M t₀)⁻¹ * M')) t₀ := by
  have hU : IsUnit (M t₀).det := isUnit_iff_ne_zero.mpr (ne_of_gt hpos)
  have hd := hasDerivAt_det_matrix M M' t₀ hU hderiv
  have hlog := hd.log (ne_of_gt hpos)
  convert hlog using 1
  field_simp [ne_of_gt hpos]

/-- Derivative of matrix inverse entries: `(M⁻¹)'(t₀) = - (M t₀)⁻¹ * M' * (M t₀)⁻¹`. -/
theorem hasDerivAt_inv_matrix {n : ℕ} (M : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (M' : Matrix (Fin n) (Fin n) ℝ) (t₀ : ℝ)
    (hU : IsUnit (M t₀).det)
    (hderiv : ∀ i j : Fin n, HasDerivAt (fun t => M t i j) (M' i j) t₀) :
    ∀ i j : Fin n, HasDerivAt (fun t => (M t)⁻¹ i j) (-((M t₀)⁻¹ * M' * (M t₀)⁻¹) i j) t₀ := by
  have hdet_diff : DifferentiableAt ℝ (fun t => (M t).det) t₀ :=
    (hasDerivAt_det_matrix M M' t₀ hU hderiv).differentiableAt
  have hadj_diff : ∀ i j : Fin n, DifferentiableAt ℝ (fun t => Matrix.adjugate (M t) i j) t₀ := by
    intro i j
    have heq : (fun t => Matrix.adjugate (M t) i j) =
        fun t => ∑ σ : Equiv.Perm (Fin n), ((Equiv.Perm.sign σ : ℤ) : ℝ) *
          ∏ k : Fin n, (if σ k = j then (if k = i then (1 : ℝ) else 0) else M t (σ k) k) := by
      funext t
      rw [Matrix.adjugate_apply, Matrix.det_apply]
      refine Finset.sum_congr rfl fun σ _ => ?_
      simp only [Units.smul_def, zsmul_eq_mul]
      congr 1
      refine Finset.prod_congr rfl fun k _ => ?_
      by_cases hkj : σ k = j
      · rw [hkj, Matrix.updateRow_self]
        by_cases hki : k = i
        · subst hki; simp
        · simp [hki]
      · simp only [Matrix.updateRow_ne hkj, hkj, ↓reduceIte]
    rw [heq]
    refine DifferentiableAt.fun_sum fun σ _ => ?_
    refine DifferentiableAt.const_mul ?_ _
    refine DifferentiableAt.fun_finsetProd fun k _ => ?_
    by_cases hkj : σ k = j
    · simp only [hkj, ↓reduceIte]; exact differentiableAt_const _
    · simp only [hkj, ↓reduceIte]; exact (hderiv (σ k) k).differentiableAt
  have hinv_diff : ∀ i j : Fin n, DifferentiableAt ℝ (fun t => (M t)⁻¹ i j) t₀ := by
    intro i j
    have heq : (fun t => (M t)⁻¹ i j) = fun t => ((M t).det)⁻¹ * Matrix.adjugate (M t) i j := by
      funext t
      rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv']
    rw [heq]
    exact (hdet_diff.inv (isUnit_iff_ne_zero.mp hU)).mul (hadj_diff i j)
  have hdet_ne_nhds : ∀ᶠ t in nhds t₀, (M t).det ≠ 0 :=
    hdet_diff.continuousAt.eventually_ne (isUnit_iff_ne_zero.mp hU)
  let D : Matrix (Fin n) (Fin n) ℝ := fun i j => deriv (fun t => (M t)⁻¹ i j) t₀
  have hprod0 : M' * (M t₀)⁻¹ + M t₀ * D = 0 := by
    ext i j
    have hmul_eq : (fun t => (M t * (M t)⁻¹) i j) =ᶠ[nhds t₀]
        (fun _ => (1 : Matrix (Fin n) (Fin n) ℝ) i j) := by
      filter_upwards [hdet_ne_nhds] with t ht
      rw [Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr ht)]
    have hd1 : HasDerivAt (fun t => (M t * (M t)⁻¹) i j) 0 t₀ :=
      (hasDerivAt_const t₀ ((1 : Matrix (Fin n) (Fin n) ℝ) i j)).congr_of_eventuallyEq hmul_eq
    have hd2 : HasDerivAt (fun t => ∑ k : Fin n, M t i k * (M t)⁻¹ k j)
        (∑ k : Fin n, (M' i k * (M t₀)⁻¹ k j + M t₀ i k * D k j)) t₀ := by
      refine HasDerivAt.fun_sum fun k _ => ?_
      exact (hderiv i k).mul (hinv_diff k j).hasDerivAt
    have heq0 := hd2.unique hd1
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.zero_apply, ← Finset.sum_add_distrib]
    exact heq0
  have hD_eq : D = -((M t₀)⁻¹ * M' * (M t₀)⁻¹) := by
    have h1 : (M t₀)⁻¹ * (M' * (M t₀)⁻¹ + M t₀ * D) = 0 := by rw [hprod0, Matrix.mul_zero]
    rw [Matrix.mul_add, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      Matrix.nonsing_inv_mul _ hU, Matrix.one_mul] at h1
    exact eq_neg_of_add_eq_zero_right h1
  intro i j
  have h := (hinv_diff i j).hasDerivAt
  have hij : deriv (fun t => (M t)⁻¹ i j) t₀ = -((M t₀)⁻¹ * M' * (M t₀)⁻¹) i j :=
    congrFun (congrFun hD_eq i) j
  rwa [hij] at h

/-! ### Algebraic Matrix Trace/Quadruple-Sum Helpers for Lemma 5 -/

private lemma trace_Hinv_Hprime {n m : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (Hinv : Matrix (Fin n) (Fin n) ℝ) (u : Fin m → ℝ) :
    let H' : Matrix (Fin n) (Fin n) ℝ := fun r s => 2 * ∑ i : Fin m, u i * A i r * A i s
    Matrix.trace (Hinv * H') =
      2 * ∑ i : Fin m, (A * Hinv * Aᵀ) i i * u i := by
  intro H'
  have h1 : ∀ i : Fin m, (A * Hinv * Aᵀ) i i =
      ∑ r : Fin n, ∑ s : Fin n, A i r * Hinv r s * A i s := by
    intro i
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
  simp only [Matrix.trace, Matrix.diag]
  have hL : ∑ r : Fin n, ∑ s : Fin n, Hinv r s * (2 * ∑ i : Fin m, u i * A i s * A i r) =
      2 * ∑ i : Fin m, (∑ r : Fin n, ∑ s : Fin n, A i r * Hinv r s * A i s) * u i := by
    trans (∑ r : Fin n, ∑ i : Fin m, ∑ s : Fin n, 2 * (A i r * Hinv r s * A i s * u i))
    · refine Finset.sum_congr rfl fun r _ => ?_
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun s _ => by ring
    · rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.sum_mul, Finset.mul_sum]
  calc
    ∑ r : Fin n, (Hinv * H') r r
      = ∑ r : Fin n, ∑ s : Fin n, Hinv r s * (2 * ∑ i : Fin m, u i * A i s * A i r) := by
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [Matrix.mul_apply]
    _ = 2 * ∑ i : Fin m, (∑ r : Fin n, ∑ s : Fin n, A i r * Hinv r s * A i s) * u i := hL
    _ = 2 * ∑ i : Fin m, (A * Hinv * Aᵀ) i i * u i := by simp_rw [h1]

private lemma quad_pi_sum {n m : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (Hinv : Matrix (Fin n) (Fin n) ℝ) (u : Fin m → ℝ) (i : Fin m) :
    let H' : Matrix (Fin n) (Fin n) ℝ := fun a b => 2 * ∑ j : Fin m, u j * A j a * A j b
    ∑ r : Fin n, ∑ s : Fin n, A i r * (Hinv * H' * Hinv) r s * A i s =
      2 * ∑ j : Fin m, ((A * Hinv * Aᵀ) i j * (A * Hinv * Aᵀ) j i) * u j := by
  intro H'
  have hL : ∑ r : Fin n, ∑ s : Fin n, A i r * (Hinv * H' * Hinv) r s * A i s =
      ((A * Hinv) * H' * (Hinv * Aᵀ)) i i := by
    have hassoc : (A * Hinv) * H' * (Hinv * Aᵀ) = A * (Hinv * H' * Hinv) * Aᵀ := by
      simp only [Matrix.mul_assoc]
    rw [hassoc]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
  rw [hL]
  let B := A * Hinv
  let C := Hinv * Aᵀ
  have hBC : (B * H' * C) i i = ∑ a : Fin n, ∑ b : Fin n, B i a * H' a b * C b i := by
    simp only [Matrix.mul_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
  rw [hBC]
  have hPi1 : ∀ j : Fin m, (A * Hinv * Aᵀ) i j = ∑ a : Fin n, B i a * A j a := by
    intro j; simp only [B, Matrix.mul_apply, Matrix.transpose_apply]
  have hPi2 : ∀ j : Fin m, (A * Hinv * Aᵀ) j i = ∑ b : Fin n, A j b * C b i := by
    intro j
    rw [Matrix.mul_assoc]
    simp only [C, Matrix.mul_apply]
  simp only [hPi1, hPi2, H', Finset.mul_sum, Finset.sum_mul]
  trans (∑ a : Fin n, ∑ j : Fin m, ∑ b : Fin n, 2 * (B i a * A j a * (A j b * C b i) * u j))
  · refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun b _ => by ring
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_comm

/-! ### Lemma 5 (`lem:hessian`): Exact 1st & 2nd Directional Derivatives & Hessian Sandwich -/

/-- Exact 1st and 2nd directional derivatives of `Ψ₁(z + t v)` and `Ψ₂(z + t v)` at any `t₀`
where `z + t₀ v ∈ int(K)`. -/
theorem psi_directional_derivs {n m : ℕ} {K : Polytope n m} {z v : Fin n → ℝ} {t₀ : ℝ}
    (ht₀ : InIntPolytope K (z + t₀ • v)) :
    let w := z + t₀ • v
    let u := (scaledA K w).mulVec v
    let f1 : ℝ → ℝ := fun t => (1 / 2 : ℝ) * Real.log (metricH K (z + t • v)).det
    let f2 : ℝ → ℝ := fun t => -lam * ∑ i : Fin m, Real.log (slack K (z + t • v) i / K.rho i)
    let df1 : ℝ → ℝ := fun t => dotProduct ((scaledA K (z + t • v))ᵀ.mulVec (lev K (z + t • v))) v
    let df2 : ℝ → ℝ := fun t => lam * ∑ i : Fin m, (scaledA K (z + t • v)).mulVec v i
    HasDerivAt f1 (df1 t₀) t₀ ∧
    HasDerivAt f2 (df2 t₀) t₀ ∧
    HasDerivAt df1 (3 * ∑ i : Fin m, lev K w i * (u i) ^ 2 -
      2 * ∑ i : Fin m, ∑ j : Fin m, (projPi K w i j) ^ 2 * u i * u j) t₀ ∧
    HasDerivAt df2 (lam * ∑ i : Fin m, (u i) ^ 2) t₀ := by
  intro w u f1 f2 df1 df2
  have hs_pos : ∀ i : Fin m, 0 < slack K w i := fun i => slack_pos ht₀ i
  have hs_deriv : ∀ i : Fin m, HasDerivAt (fun t : ℝ => slack K (z + t • v) i) (-dotProduct (K.a i) v) t₀ := by
    intro i
    have heq : (fun t : ℝ => slack K (z + t • v) i) = fun t : ℝ => slack K z i - t * dotProduct (K.a i) v := by
      funext t
      unfold slack
      rw [dotProduct_add, dotProduct_smul, smul_eq_mul]
      ring
    rw [heq]
    have h1 := ((hasDerivAt_id t₀).mul_const (dotProduct (K.a i) v)).const_sub (slack K z i)
    simpa using h1
  have hA_deriv : ∀ i : Fin m, ∀ r : Fin n,
      HasDerivAt (fun t : ℝ => scaledA K (z + t • v) i r) (u i * scaledA K w i r) t₀ := by
    intro i r
    have hfun : (fun t : ℝ => scaledA K (z + t • v) i r) = fun t : ℝ => K.a i r * (slack K (z + t • v) i)⁻¹ := by
      funext t; simp [scaledA, div_eq_mul_inv]
    rw [hfun]
    have h1 := ((hs_deriv i).inv (ne_of_gt (hs_pos i))).const_mul (K.a i r)
    convert h1 using 1
    simp only [u, w, scaledA_mulVec_apply, scaledA]
    have hsp : slack K (z + t₀ • v) i ≠ 0 := ne_of_gt (hs_pos i)
    field_simp [hsp]
  let H' : Matrix (Fin n) (Fin n) ℝ :=
    fun r s => 2 * ∑ i : Fin m, u i * scaledA K w i r * scaledA K w i s
  have hH_deriv : ∀ r s : Fin n,
      HasDerivAt (fun t : ℝ => metricH K (z + t • v) r s) (H' r s) t₀ := by
    intro r s
    have hfun : (fun t : ℝ => metricH K (z + t • v) r s) =
        fun t : ℝ => ∑ i : Fin m, scaledA K (z + t • v) i r * scaledA K (z + t • v) i s := by
      funext t; simp [metricH, Matrix.mul_apply]
    rw [hfun]
    have h1 := HasDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) => (hA_deriv i r).mul (hA_deriv i s)
    convert h1 using 1
    simp only [H', Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by ring
  have htr_H' : Matrix.trace ((metricH K w)⁻¹ * H') = 2 * ∑ i : Fin m, lev K w i * u i :=
    trace_Hinv_Hprime (scaledA K w) (metricH K w)⁻¹ u
  have hdf1_eq : df1 t₀ = ∑ i : Fin m, lev K w i * u i := by
    dsimp only [df1, u]
    rw [dotProduct_transpose_mulVec]
    rfl
  have hf1_deriv : HasDerivAt f1 (df1 t₀) t₀ := by
    have hlog := (hasDerivAt_log_det_matrix (fun t : ℝ => metricH K (z + t • v)) H' t₀
      (metricH_det_pos ht₀) hH_deriv).const_mul (1 / 2 : ℝ)
    convert hlog using 1
    rw [htr_H', hdf1_eq]; ring
  have hf2_deriv : HasDerivAt f2 (df2 t₀) t₀ := by
    have hterm : ∀ i : Fin m,
        HasDerivAt (fun t : ℝ => Real.log (slack K (z + t • v) i / K.rho i)) (-u i) t₀ := by
      intro i
      have hdiv : HasDerivAt (fun t : ℝ => slack K (z + t • v) i / K.rho i)
          (-dotProduct (K.a i) v / K.rho i) t₀ :=
        (hs_deriv i).div_const (K.rho i)
      have hpos_div : slack K w i / K.rho i ≠ 0 :=
        ne_of_gt (div_pos (hs_pos i) (K.rho_pos i))
      convert hdiv.log hpos_div using 1
      simp only [u, w, scaledA_mulVec_apply]
      have hsp : slack K (z + t₀ • v) i ≠ 0 := ne_of_gt (hs_pos i)
      field_simp [hsp, ne_of_gt (K.rho_pos i)]
    have hsum := (HasDerivAt.fun_sum (u := Finset.univ) fun i _ => hterm i).const_mul (-lam)
    convert hsum using 1
    simp only [df2, u, w, Finset.sum_neg_distrib, mul_neg, neg_mul, neg_neg]
  have hu_deriv : ∀ i : Fin m, HasDerivAt (fun t : ℝ => (scaledA K (z + t • v)).mulVec v i) ((u i) ^ 2) t₀ := by
    intro i
    have hfun : (fun t : ℝ => (scaledA K (z + t • v)).mulVec v i) =
        fun t : ℝ => ∑ r : Fin n, scaledA K (z + t • v) i r * v r := by
      funext t; rfl
    rw [hfun]
    have h1 := HasDerivAt.fun_sum fun r (_ : r ∈ Finset.univ) => (hA_deriv i r).mul_const (v r)
    convert h1 using 1
    simp only [u, Matrix.mulVec, dotProduct, sq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => by ring
  have hdf2_deriv : HasDerivAt df2 (lam * ∑ i : Fin m, (u i) ^ 2) t₀ :=
    (HasDerivAt.fun_sum (u := Finset.univ) fun i _ => hu_deriv i).const_mul lam
  have hHinv_deriv := hasDerivAt_inv_matrix (fun t : ℝ => metricH K (z + t • v)) H' t₀
    (metricH_isUnit_det ht₀) hH_deriv
  have hlev_deriv : ∀ i : Fin m,
      HasDerivAt (fun t : ℝ => lev K (z + t • v) i)
        (2 * lev K w i * u i - 2 * ∑ j : Fin m, (projPi K w i j) ^ 2 * u j) t₀ := by
    intro i
    have hfun : (fun t : ℝ => lev K (z + t • v) i) = fun t : ℝ => ∑ r : Fin n, ∑ s : Fin n,
        scaledA K (z + t • v) i r * (metricH K (z + t • v))⁻¹ r s * scaledA K (z + t • v) i s := by
      funext t
      simp only [lev, projPi, Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
    rw [hfun]
    have hsum := HasDerivAt.fun_sum fun r (_ : r ∈ Finset.univ) =>
      HasDerivAt.fun_sum fun s (_ : s ∈ Finset.univ) =>
        ((hA_deriv i r).fun_mul (hHinv_deriv r s)).fun_mul (hA_deriv i s)
    convert hsum using 1
    have hpart1 : ∑ r : Fin n, ∑ s : Fin n,
        ((u i * scaledA K w i r) * (metricH K w)⁻¹ r s * scaledA K w i s +
         scaledA K w i r * (metricH K w)⁻¹ r s * (u i * scaledA K w i s)) =
        2 * lev K w i * u i := by
      have hlev_exp : lev K w i = ∑ r : Fin n, ∑ s : Fin n,
          scaledA K w i r * (metricH K w)⁻¹ r s * scaledA K w i s := by
        simp only [lev, projPi, Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
        rw [Finset.sum_comm]
      rw [hlev_exp, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun s _ => by ring
    have hpart2 : ∑ r : Fin n, ∑ s : Fin n,
        scaledA K w i r * ((metricH K w)⁻¹ * H' * (metricH K w)⁻¹) r s * scaledA K w i s =
        2 * ∑ j : Fin m, (projPi K w i j) ^ 2 * u j := by
      have hq := quad_pi_sum (scaledA K w) (metricH K w)⁻¹ u i
      rw [hq]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      have hsym : projPi K w j i = projPi K w i j := by
        have := congrFun (congrFun (projPi_properties ht₀).1 i) j
        simpa [Matrix.transpose_apply] using this
      simp only [projPi] at hsym ⊢
      rw [hsym, sq]
    have hsplit : ∑ r : Fin n, ∑ s : Fin n,
        (((u i * scaledA K w i r) * (metricH K w)⁻¹ r s +
          scaledA K w i r * -((metricH K w)⁻¹ * H' * (metricH K w)⁻¹) r s) * scaledA K w i s +
         scaledA K w i r * (metricH K w)⁻¹ r s * (u i * scaledA K w i s)) =
        (∑ r : Fin n, ∑ s : Fin n,
          ((u i * scaledA K w i r) * (metricH K w)⁻¹ r s * scaledA K w i s +
           scaledA K w i r * (metricH K w)⁻¹ r s * (u i * scaledA K w i s))) -
        (∑ r : Fin n, ∑ s : Fin n,
          scaledA K w i r * ((metricH K w)⁻¹ * H' * (metricH K w)⁻¹) r s * scaledA K w i s) := by
      simp_rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => by ring
    rw [hsplit, hpart1, hpart2]
  have hdf1_deriv : HasDerivAt df1 (3 * ∑ i : Fin m, lev K w i * (u i) ^ 2 -
      2 * ∑ i : Fin m, ∑ j : Fin m, (projPi K w i j) ^ 2 * u i * u j) t₀ := by
    have hfun : df1 = fun t : ℝ => ∑ i : Fin m, lev K (z + t • v) i * (scaledA K (z + t • v)).mulVec v i := by
      funext t; dsimp only [df1]; rw [dotProduct_transpose_mulVec]; rfl
    rw [hfun]
    have hsum := HasDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) => (hlev_deriv i).mul (hu_deriv i)
    convert hsum using 1
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hsub : ∑ j : Fin m, 2 * (projPi K w i j ^ 2 * u i * u j) =
        (∑ j : Fin m, 2 * (projPi K w i j ^ 2 * u j)) * u i := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hsub]
    dsimp only [w, u]
    ring
  exact ⟨hf1_deriv, hf2_deriv, hdf1_deriv, hdf2_deriv⟩

/-- Quadratic Hessian sandwich (Lemma 5, eq. (4)):
`∑_i ℓ_i u_i² ≤ 3 ∑_i ℓ_i u_i² - 2 ∑_{i,j} Π_{ij}² u_i u_j ≤ 5 ∑_i ℓ_i u_i² ≤ 5 ‖u‖₂²`,
so `λ ‖v‖_H² ≤ D²Ψ(z)[v,v] ≤ (5 + λ) ‖v‖_H²`. -/
theorem hessian_sandwich {n m : ℕ} {K : Polytope n m} {z : Fin n → ℝ}
    (hz : InIntPolytope K z) (v : Fin n → ℝ) :
    let u := (scaledA K z).mulVec v
    let d2Psi1 := 3 * ∑ i : Fin m, lev K z i * (u i) ^ 2 -
      2 * ∑ i : Fin m, ∑ j : Fin m, (projPi K z i j) ^ 2 * u i * u j
    let d2Psi := d2Psi1 + lam * ∑ i : Fin m, (u i) ^ 2
    (∑ i : Fin m, lev K z i * (u i) ^ 2 ≤ d2Psi1) ∧
    (d2Psi1 ≤ 5 * ∑ i : Fin m, lev K z i * (u i) ^ 2) ∧
    (lam * metricSq K z v ≤ d2Psi) ∧
    (d2Psi ≤ (5 + lam) * metricSq K z v) := by
  intro u d2Psi1 d2Psi
  have hPi := projPi_properties hz
  have hcross : |2 * ∑ i : Fin m, ∑ j : Fin m, (projPi K z i j) ^ 2 * u i * u j| ≤
      2 * ∑ i : Fin m, lev K z i * (u i) ^ 2 := by
    have h1 : |∑ i : Fin m, ∑ j : Fin m, (projPi K z i j) ^ 2 * (2 * u i * u j)| ≤
        ∑ i : Fin m, ∑ j : Fin m, (projPi K z i j) ^ 2 * ((u i) ^ 2 + (u j) ^ 2) := by
      calc
        |∑ i : Fin m, ∑ j : Fin m, (projPi K z i j) ^ 2 * (2 * u i * u j)|
          ≤ ∑ i : Fin m, |∑ j : Fin m, (projPi K z i j) ^ 2 * (2 * u i * u j)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i : Fin m, ∑ j : Fin m, |(projPi K z i j) ^ 2 * (2 * u i * u j)| :=
            Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i : Fin m, ∑ j : Fin m, (projPi K z i j) ^ 2 * ((u i) ^ 2 + (u j) ^ 2) := by
            refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
            rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
            apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
            rw [abs_le]
            constructor <;> nlinarith [sq_nonneg (u i + u j), sq_nonneg (u i - u j)]
    have h2 : ∑ i : Fin m, ∑ j : Fin m, (projPi K z i j) ^ 2 * ((u i) ^ 2 + (u j) ^ 2) =
        2 * ∑ i : Fin m, lev K z i * (u i) ^ 2 := by
      have hsym : ∀ i j : Fin m, projPi K z i j = projPi K z j i := fun i j => by
        have := congrFun (congrFun hPi.1 j) i
        simpa [Matrix.transpose_apply] using this
      calc
        ∑ i : Fin m, ∑ j : Fin m, (projPi K z i j) ^ 2 * ((u i) ^ 2 + (u j) ^ 2)
          = (∑ i : Fin m, ∑ j : Fin m, (projPi K z i j) ^ 2 * (u i) ^ 2) +
            (∑ i : Fin m, ∑ j : Fin m, (projPi K z i j) ^ 2 * (u j) ^ 2) := by
            simp_rw [mul_add, Finset.sum_add_distrib]
        _ = (∑ i : Fin m, (∑ j : Fin m, (projPi K z i j) ^ 2) * (u i) ^ 2) +
            (∑ j : Fin m, (∑ i : Fin m, (projPi K z j i) ^ 2) * (u j) ^ 2) := by
            congr 1
            · refine Finset.sum_congr rfl fun i _ => (Finset.sum_mul ..).symm
            · rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [← Finset.sum_mul]
              congr 1
              refine Finset.sum_congr rfl fun i _ => by rw [hsym i j]
        _ = (∑ i : Fin m, lev K z i * (u i) ^ 2) + (∑ j : Fin m, lev K z j * (u j) ^ 2) := by
            simp_rw [hPi.2.2.1]
        _ = 2 * ∑ i : Fin m, lev K z i * (u i) ^ 2 := by ring
    have hL : 2 * ∑ i : Fin m, ∑ j : Fin m, (projPi K z i j) ^ 2 * u i * u j =
        ∑ i : Fin m, ∑ j : Fin m, (projPi K z i j) ^ 2 * (2 * u i * u j) := by
      simp_rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [hL, ← h2]
    exact h1
  have hlu_nonneg : 0 ≤ ∑ i : Fin m, lev K z i * (u i) ^ 2 :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hPi.2.2.2.1 i).1 (sq_nonneg _)
  have hlu_le : ∑ i : Fin m, lev K z i * (u i) ^ 2 ≤ ∑ i : Fin m, (u i) ^ 2 := by
    refine Finset.sum_le_sum fun i _ => ?_
    have := (hPi.2.2.2.1 i).2
    nlinarith [sq_nonneg (u i)]
  have hmsq : metricSq K z v = ∑ i : Fin m, (u i) ^ 2 := metricSq_eq_sum_sq K z v
  rcases abs_le.mp hcross with ⟨hc1, hc2⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · dsimp only [d2Psi1]; linarith
  · dsimp only [d2Psi1]; linarith
  · dsimp only [d2Psi, d2Psi1]; rw [hmsq]; linarith
  · dsimp only [d2Psi, d2Psi1]; rw [hmsq]; linarith

/-- Segment membership: `int(K)` is convex, so `z + t (y - z) ∈ int(K)` for `t ∈ [0, 1]`. -/
lemma inIntPolytope_segment {n m : ℕ} {K : Polytope n m} {z y : Fin n → ℝ}
    (hz : InIntPolytope K z) (hy : InIntPolytope K y) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    InIntPolytope K (z + t • (y - z)) := by
  intro i
  have h1 : dotProduct (K.a i) (z + t • (y - z)) =
      (1 - t) * dotProduct (K.a i) z + t * dotProduct (K.a i) y := by
    rw [dotProduct_add, dotProduct_smul, dotProduct_sub, smul_eq_mul]; ring
  rw [h1]
  have hzi := hz i
  have hyi := hy i
  by_cases ht : t = 0
  · subst ht; simpa using hzi
  · have htpos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm ht)
    nlinarith

/-- One-dimensional Taylor first-order lower bound from nonnegativity of 2nd derivative:
if `f' = g` and `g' ≥ 0` on `[0, 1]`, then `f(1) - f(0) ≥ g(0)`. -/
lemma taylor_lower_of_deriv2_nonneg {f g : ℝ → ℝ}
    (hf : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt f (g t) t)
    (hg : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∃ d2 : ℝ, 0 ≤ d2 ∧ HasDerivAt g d2 t) :
    g 0 ≤ f 1 - f 0 := by
  have hg_mono : ∀ t ∈ Set.Icc (0 : ℝ) 1, g 0 ≤ g t := by
    intro t ht
    by_cases ht0 : t = 0
    · subst ht0; exact le_refl _
    · have hlt : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
      have hdiff : ∀ s ∈ Set.Icc (0 : ℝ) t, DifferentiableAt ℝ g s := fun s hs =>
        let ⟨_, _, hd⟩ := hg s ⟨hs.1, le_trans hs.2 ht.2⟩; hd.differentiableAt
      have hcont : ContinuousOn g (Set.Icc 0 t) := fun s hs => (hdiff s hs).continuousAt.continuousWithinAt
      have hd_ioo : DifferentiableOn ℝ g (Set.Ioo 0 t) := fun s hs =>
        (hdiff s ⟨le_of_lt hs.1, le_of_lt hs.2⟩).differentiableWithinAt
      rcases exists_deriv_eq_slope g hlt hcont hd_ioo with ⟨c, hc, hslope⟩
      rcases hg c ⟨le_of_lt hc.1, le_trans (le_of_lt hc.2) ht.2⟩ with ⟨d2, hd2, hgc⟩
      rw [hgc.deriv] at hslope
      have hge : 0 ≤ (g t - g 0) / (t - 0) := hslope ▸ hd2
      rcases div_nonneg_iff.mp hge with ⟨h1, _⟩ | ⟨_, h2⟩
      · linarith
      · linarith
  let h : ℝ → ℝ := fun t => f t - g 0 * t
  have hh_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt h (g t - g 0) t := fun t ht => by
    have hlin : HasDerivAt (fun s : ℝ => g 0 * s) (g 0) t := by
      simpa using (hasDerivAt_id t).const_mul (g 0)
    exact (hf t ht).fun_sub hlin
  have hcont : ContinuousOn h (Set.Icc 0 1) := fun t ht => (hh_deriv t ht).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ h (Set.Ioo 0 1) := fun t ht =>
    (hh_deriv t ⟨le_of_lt ht.1, le_of_lt ht.2⟩).differentiableAt.differentiableWithinAt
  rcases exists_deriv_eq_slope h zero_lt_one hcont hdiff with ⟨c, hc, hslope⟩
  have hhc := hh_deriv c ⟨le_of_lt hc.1, le_of_lt hc.2⟩
  rw [hhc.deriv] at hslope
  have hnonneg : 0 ≤ g c - g 0 := sub_nonneg.mpr (hg_mono c ⟨le_of_lt hc.1, le_of_lt hc.2⟩)
  rw [hslope] at hnonneg
  simp only [h, mul_one, mul_zero, sub_zero, div_one] at hnonneg
  linarith

/-- One-dimensional Taylor quadratic upper bound from an upper bound `M` on `g'`:
if `f' = g` and `g' ≤ M` on `[0, 1]`, then `f(1) - f(0) ≤ g(0) + M / 2`. -/
lemma taylor_upper_of_deriv2_le {f g : ℝ → ℝ} {M : ℝ}
    (hf : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt f (g t) t)
    (hg : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∃ d2 : ℝ, d2 ≤ M ∧ HasDerivAt g d2 t) :
    f 1 - f 0 ≤ g 0 + M / 2 := by
  let ftilde : ℝ → ℝ := fun t => (M / 2) * t ^ 2 - f t
  let gtilde : ℝ → ℝ := fun t => M * t - g t
  have hft : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt ftilde (gtilde t) t := fun t ht => by
    have hsq : HasDerivAt (fun s => (M / 2) * s ^ 2) (M * t) t := by
      have := ((hasDerivAt_pow 2 t).const_mul (M / 2))
      convert this using 1; ring
    exact hsq.fun_sub (hf t ht)
  have hgt : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∃ d2 : ℝ, 0 ≤ d2 ∧ HasDerivAt gtilde d2 t := fun t ht => by
    rcases hg t ht with ⟨d2, hd2, hgd⟩
    refine ⟨M - d2, by linarith, ?_⟩
    have hlin : HasDerivAt (fun s => M * s) M t := by simpa using (hasDerivAt_id t).const_mul M
    exact hlin.fun_sub hgd
  have h := taylor_lower_of_deriv2_nonneg hft hgt
  simp only [ftilde, gtilde, one_pow, zero_pow (by norm_num : 2 ≠ 0), mul_one, mul_zero,
    zero_sub] at h
  linarith

/-- Convexity of `Ψ₁(z) = (1/2) log det H(z)` on `int(K)` (first-order supporting inequality). -/
theorem psi1_convex_supporting {n m : ℕ} {K : Polytope n m} {z y : Fin n → ℝ}
    (hz : InIntPolytope K z) (hy : InIntPolytope K y) :
    dotProduct ((scaledA K z)ᵀ.mulVec (lev K z)) (y - z) ≤
      (1 / 2 : ℝ) * Real.log (metricH K y).det - (1 / 2 : ℝ) * Real.log (metricH K z).det := by
  let v := y - z
  let f1 : ℝ → ℝ := fun t => (1 / 2 : ℝ) * Real.log (metricH K (z + t • v)).det
  let g1 : ℝ → ℝ := fun t => dotProduct ((scaledA K (z + t • v))ᵀ.mulVec (lev K (z + t • v))) v
  have hf : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt f1 (g1 t) t := fun t ht =>
    (psi_directional_derivs (inIntPolytope_segment hz hy ht.1 ht.2)).1
  have hg : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∃ d2 : ℝ, 0 ≤ d2 ∧ HasDerivAt g1 d2 t := by
    intro t ht
    have hseg := inIntPolytope_segment hz hy ht.1 ht.2
    have hd2 := (psi_directional_derivs hseg).2.2.1
    have hsand := hessian_sandwich hseg v
    have hPi := projPi_properties hseg
    have hnn : 0 ≤ ∑ i : Fin m, lev K (z + t • v) i * ((scaledA K (z + t • v)).mulVec v i) ^ 2 :=
      Finset.sum_nonneg fun i _ => mul_nonneg (hPi.2.2.2.1 i).1 (sq_nonneg _)
    exact ⟨_, le_trans hnn hsand.1, hd2⟩
  have h := taylor_lower_of_deriv2_nonneg hf hg
  have h1 : z + (1 : ℝ) • v = y := by simp [v]
  have h0 : z + (0 : ℝ) • v = z := by simp
  simpa only [f1, g1, h1, h0] using h

/-- Strict convexity of `Ψ` on `int(K)`: for `z, y ∈ int(K)`,
`Ψ(y) - Ψ(z) ≥ ∇Ψ(z)ᵀ (y - z) + λ ‖y - z‖₂²`. -/
theorem psi_strict_convex_lower {n m : ℕ} {K : Polytope n m} {z y : Fin n → ℝ}
    (hz : InIntPolytope K z) (hy : InIntPolytope K y) :
    dotProduct (gradPsi K z) (y - z) + lam * ∑ r : Fin n, (y r - z r) ^ 2 ≤
      psi K y - psi K z := by
  let v := y - z
  let c : ℝ := 2 * lam * ∑ r : Fin n, (v r) ^ 2
  let f : ℝ → ℝ := fun t => psi K (z + t • v) - (c / 2) * t ^ 2
  let g : ℝ → ℝ := fun t => dotProduct (gradPsi K (z + t • v)) v - c * t
  have hgrad_split : ∀ t : ℝ, dotProduct (gradPsi K (z + t • v)) v =
      dotProduct ((scaledA K (z + t • v))ᵀ.mulVec (lev K (z + t • v))) v +
      lam * ∑ i : Fin m, (scaledA K (z + t • v)).mulVec v i := by
    intro t
    unfold gradPsi
    rw [dotProduct_transpose_mulVec, dotProduct_transpose_mulVec]
    simp only [dotProduct, add_mul, Finset.sum_add_distrib, Finset.mul_sum]
  have hf : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt f (g t) t := by
    intro t ht
    have hseg := inIntPolytope_segment hz hy ht.1 ht.2
    have hd := psi_directional_derivs hseg
    have hpsi_eq : (fun s : ℝ => psi K (z + s • v)) = fun s : ℝ =>
        ((1 / 2 : ℝ) * Real.log (metricH K (z + s • v)).det) +
        (-lam * ∑ i : Fin m, Real.log (slack K (z + s • v) i / K.rho i)) := by
      funext s; unfold psi; ring
    have hpsi_d : HasDerivAt (fun s : ℝ => psi K (z + s • v))
        (dotProduct (gradPsi K (z + t • v)) v) t := by
      rw [hpsi_eq, hgrad_split t]
      exact hd.1.add hd.2.1
    have hsq : HasDerivAt (fun s : ℝ => (c / 2) * s ^ 2) (c * t) t := by
      have := (hasDerivAt_pow 2 t).const_mul (c / 2)
      convert this using 1; ring
    exact hpsi_d.fun_sub hsq
  have hg : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∃ d2 : ℝ, 0 ≤ d2 ∧ HasDerivAt g d2 t := by
    intro t ht
    have hseg := inIntPolytope_segment hz hy ht.1 ht.2
    have hd := psi_directional_derivs hseg
    have hsand := hessian_sandwich hseg v
    have h2I := metricH_ge_two_I hseg v
    have hlin : HasDerivAt (fun s => c * s) c t := by simpa using (hasDerivAt_id t).const_mul c
    have hg_d : HasDerivAt g
        ((3 * ∑ i : Fin m, lev K (z + t • v) i * ((scaledA K (z + t • v)).mulVec v i) ^ 2 -
          2 * ∑ i : Fin m, ∑ j : Fin m, (projPi K (z + t • v) i j) ^ 2 *
            (scaledA K (z + t • v)).mulVec v i * (scaledA K (z + t • v)).mulVec v j) +
         lam * ∑ i : Fin m, ((scaledA K (z + t • v)).mulVec v i) ^ 2 - c) t := by
      have heq : g = fun s =>
          (dotProduct ((scaledA K (z + s • v))ᵀ.mulVec (lev K (z + s • v))) v +
           lam * ∑ i : Fin m, (scaledA K (z + s • v)).mulVec v i) - c * s := by
        funext s; simp only [g, hgrad_split s]
      rw [heq]
      exact (hd.2.2.1.fun_add hd.2.2.2).fun_sub hlin
    refine ⟨_, ?_, hg_d⟩
    have hlam : (0 : ℝ) < lam := by unfold lam; norm_num
    have hc_le : c ≤ lam * metricSq K (z + t • v) v := by
      dsimp only [c]
      nlinarith
    linarith [hsand.2.2.1]
  have h := taylor_lower_of_deriv2_nonneg hf hg
  have h1 : z + (1 : ℝ) • v = y := by simp [v]
  have h0 : z + (0 : ℝ) • v = z := by simp
  simp only [f, g, h1, h0, one_pow, zero_pow (by norm_num : 2 ≠ 0), mul_one, mul_zero,
    sub_zero] at h
  dsimp only [c, v] at h
  have hsum_eq : ∑ r : Fin n, (y - z) r ^ 2 = ∑ r : Fin n, (y r - z r) ^ 2 := rfl
  rw [hsum_eq] at h
  linarith

/-- Helper: `det H(z) ≥ 2^n` on `int(K)` (from `H(z) ⪰ 2 I` and eigenvalues `≥ 2`). -/
theorem metricH_det_ge_two_pow {n m : ℕ} {K : Polytope n m} {z : Fin n → ℝ}
    (hz : InIntPolytope K z) : (2 : ℝ) ^ n ≤ (metricH K z).det := by
  have hHerm := metricH_isHermitian K z
  rw [hHerm.det_eq_prod_eigenvalues]
  have heig : ∀ i : Fin n, (2 : ℝ) ≤ hHerm.eigenvalues i := by
    intro i
    let u := hHerm.eigenvectorBasis i
    have hnorm : ∑ r : Fin n, (u r) ^ 2 = 1 := by
      have h1 : ‖u‖ = 1 := hHerm.eigenvectorBasis.orthonormal.1 i
      rw [EuclideanSpace.norm_eq] at h1
      have h2 := congrArg (· ^ 2) h1
      simp only [one_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at h2
      simpa [Real.norm_eq_abs, sq_abs] using h2
    have hmul : (metricH K z).mulVec u = (hHerm.eigenvalues i) • (u : Fin n → ℝ) :=
      hHerm.mulVec_eigenvectorBasis i
    have hquad : metricSq K z u = hHerm.eigenvalues i := by
      unfold metricSq
      rw [hmul, dotProduct_smul, smul_eq_mul]
      have hdot : dotProduct (u : Fin n → ℝ) (u : Fin n → ℝ) = 1 := by
        simpa [dotProduct, sq] using hnorm
      rw [hdot, mul_one]
    have h2I := metricH_ge_two_I hz u
    rw [hnorm, mul_one, hquad] at h2I
    exact h2I
  have hprod : ∀ s : Finset (Fin n), ∏ _i ∈ s, (2 : ℝ) ≤ ∏ i ∈ s, hHerm.eigenvalues i := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      exact mul_le_mul (heig a) ih (Finset.prod_nonneg fun _ _ => by norm_num) (by linarith [heig a])
  have h2n : (2 : ℝ) ^ n = ∏ _i : Fin n, (2 : ℝ) := by simp
  rw [h2n]
  exact hprod Finset.univ

/-- Continuous on `int(K)`: `psi K` is continuous on `{y | InIntPolytope K y}`. -/
lemma continuousOn_psi {n m : ℕ} (K : Polytope n m) :
    ContinuousOn (psi K) {y : Fin n → ℝ | InIntPolytope K y} := by
  have hslack_cont : ∀ i : Fin m, Continuous (fun y : Fin n → ℝ => slack K y i) := by
    intro i
    unfold slack dotProduct
    exact continuous_const.sub (continuous_finsetSum _ fun r _ => continuous_const.mul (continuous_apply r))
  have hA_cont : ∀ i : Fin m, ∀ r : Fin n,
      ContinuousOn (fun y : Fin n → ℝ => scaledA K y i r) {y | InIntPolytope K y} := by
    intro i r
    exact continuousOn_const.div (hslack_cont i).continuousOn fun y hy => ne_of_gt (slack_pos hy i)
  have hH_cont : ∀ r s : Fin n,
      ContinuousOn (fun y : Fin n → ℝ => metricH K y r s) {y | InIntPolytope K y} := by
    intro r s
    unfold metricH
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    exact continuousOn_finsetSum _ fun i _ => (hA_cont i r).mul (hA_cont i s)
  have hdet_cont : ContinuousOn (fun y : Fin n → ℝ => (metricH K y).det) {y | InIntPolytope K y} := by
    have heq : (fun y : Fin n → ℝ => (metricH K y).det) =
        fun y => ∑ σ : Equiv.Perm (Fin n), ((Equiv.Perm.sign σ : ℤ) : ℝ) *
          ∏ i : Fin n, metricH K y (σ i) i := by
      funext y; rw [Matrix.det_apply]
      refine Finset.sum_congr rfl fun σ _ => by simp [Units.smul_def, zsmul_eq_mul]
    rw [heq]
    exact continuousOn_finsetSum _ fun σ _ =>
      continuousOn_const.mul (continuousOn_finsetProd _ fun i _ => hH_cont (σ i) i)
  unfold psi
  refine (continuousOn_const.mul (hdet_cont.log fun y hy => ne_of_gt (metricH_det_pos hy))).sub ?_
  refine continuousOn_const.mul (continuousOn_finsetSum _ fun i _ => ?_)
  exact ((hslack_cont i).continuousOn.div continuousOn_const fun _ _ => ne_of_gt (K.rho_pos i)).log
    fun y hy => ne_of_gt (div_pos (slack_pos hy i) (K.rho_pos i))

/-- Existence and uniqueness of the interior minimizer of `Ψ` on `int(K)` (Lemma 5, Part 3). -/
theorem psi_unique_minimizer {n m : ℕ} (K : Polytope n m) :
    ∃! zstar : Fin n → ℝ,
      InIntPolytope K zstar ∧
      (∀ y : Fin n → ℝ, InIntPolytope K y → psi K zstar ≤ psi K y) ∧
      psi K zstar = phiMin K := by
  let U0 : ℝ := psi K 0
  let R : ℝ := ∑ i : Fin m, Real.log ((K.rho i + 1) / K.rho i)
  have hlog_ub : ∀ y : Fin n → ℝ, InIntPolytope K y → ∀ j : Fin m,
      Real.log (slack K y j / K.rho j) ≤ Real.log ((K.rho j + 1) / K.rho j) := by
    intro y hy j
    apply Real.log_le_log (div_pos (slack_pos hy j) (K.rho_pos j))
    exact div_le_div_of_nonneg_right (slack_le_rho_add_one (inIntPolytope_subset_inPolytope hy) j)
      (le_of_lt (K.rho_pos j))
  have hR_nonneg : ∀ j : Fin m, 0 ≤ Real.log ((K.rho j + 1) / K.rho j) := by
    intro j
    apply Real.log_nonneg
    rw [one_le_div (K.rho_pos j)]
    linarith
  let M : ℝ := max 0 (16 * (U0 - ((n : ℝ) / 2) * Real.log 2) + R) + 1
  let eps : Fin m → ℝ := fun i => K.rho i * Real.exp (-M)
  have heps_pos : ∀ i : Fin m, 0 < eps i := fun i => mul_pos (K.rho_pos i) (Real.exp_pos _)
  have hsublevel_slack : ∀ y : Fin n → ℝ, InIntPolytope K y → psi K y ≤ U0 →
      ∀ i : Fin m, eps i ≤ slack K y i := by
    intro y hy hle i
    have hdet : ((n : ℝ) / 2) * Real.log 2 ≤ (1 / 2 : ℝ) * Real.log (metricH K y).det := by
      have hge := metricH_det_ge_two_pow hy
      have hlog := Real.log_le_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ n) hge
      rw [Real.log_pow] at hlog
      linarith
    have hsum_le : ∑ j : Fin m, Real.log (slack K y j / K.rho j) ≤
        Real.log (slack K y i / K.rho i) + R := by
      have h1 : Real.log (slack K y i / K.rho i) +
          ∑ j ∈ Finset.univ.erase i, Real.log (slack K y j / K.rho j) =
          ∑ j : Fin m, Real.log (slack K y j / K.rho j) :=
        Finset.add_sum_erase Finset.univ (fun j => Real.log (slack K y j / K.rho j)) (Finset.mem_univ i)
      rw [← h1]
      apply add_le_add (le_refl _)
      calc
        ∑ j ∈ Finset.univ.erase i, Real.log (slack K y j / K.rho j)
          ≤ ∑ j ∈ Finset.univ.erase i, Real.log ((K.rho j + 1) / K.rho j) :=
            Finset.sum_le_sum fun j _ => hlog_ub y hy j
        _ ≤ ∑ j : Fin m, Real.log ((K.rho j + 1) / K.rho j) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun j _ _ => hR_nonneg j
    have hlogi : -M ≤ Real.log (slack K y i / K.rho i) := by
      unfold psi lam at hle
      have h1 : (1 / 16 : ℝ) * (-(Real.log (slack K y i / K.rho i) + R)) ≤
          U0 - ((n : ℝ) / 2) * Real.log 2 := by linarith
      have : -Real.log (slack K y i / K.rho i) ≤ 16 * (U0 - ((n : ℝ) / 2) * Real.log 2) + R := by
        linarith
      have hM : 16 * (U0 - ((n : ℝ) / 2) * Real.log 2) + R ≤ M := by
        dsimp only [M]; linarith [le_max_right (0 : ℝ) (16 * (U0 - ((n : ℝ) / 2) * Real.log 2) + R)]
      linarith
    have hexp := Real.exp_le_exp.mpr hlogi
    rw [Real.exp_log (div_pos (slack_pos hy i) (K.rho_pos i))] at hexp
    have hmul := (le_div_iff₀ (K.rho_pos i)).mp hexp
    dsimp only [eps]
    linarith
  let S : Set (Fin n → ℝ) := {y | (∀ r : Fin n, |y r| ≤ 1) ∧ ∀ i : Fin m, eps i ≤ slack K y i}
  have hS_sub : S ⊆ {y : Fin n → ℝ | InIntPolytope K y} := by
    intro y hy i
    have h1 := hy.2 i
    have h2 := heps_pos i
    unfold slack at h1
    linarith
  have hS_closed : IsClosed S := by
    have h1 : IsClosed {y : Fin n → ℝ | ∀ r : Fin n, |y r| ≤ 1} := by
      have : {y : Fin n → ℝ | ∀ r : Fin n, |y r| ≤ 1} =
          ⋂ r : Fin n, {y : Fin n → ℝ | |y r| ≤ 1} := by ext y; simp
      rw [this]
      exact isClosed_iInter fun r => isClosed_le (continuous_abs.comp (continuous_apply r)) continuous_const
    have h2 : IsClosed {y : Fin n → ℝ | ∀ i : Fin m, eps i ≤ slack K y i} := by
      have : {y : Fin n → ℝ | ∀ i : Fin m, eps i ≤ slack K y i} =
          ⋂ i : Fin m, {y : Fin n → ℝ | eps i ≤ slack K y i} := by ext y; simp
      rw [this]
      exact isClosed_iInter fun i =>
        isClosed_le continuous_const (continuous_const.sub
          (continuous_finsetSum _ fun r _ => continuous_const.mul (continuous_apply r)))
    exact h1.inter h2
  have hS_compact : IsCompact S := by
    have hbox : IsCompact (Set.pi Set.univ fun _ : Fin n => Set.Icc (-1 : ℝ) 1) :=
      isCompact_univ_pi fun _ => isCompact_Icc
    have hsub_box : S ⊆ Set.pi Set.univ fun _ : Fin n => Set.Icc (-1 : ℝ) 1 := by
      intro y hy r _
      exact abs_le.mp (hy.1 r)
    exact hbox.of_isClosed_subset hS_closed hsub_box
  have h0S : (0 : Fin n → ℝ) ∈ S := by
    refine ⟨fun _ => by simp, fun i => hsublevel_slack 0 (zero_inIntPolytope K) (le_refl U0) i⟩
  have hS_ne : S.Nonempty := ⟨0, h0S⟩
  have hcontS : ContinuousOn (psi K) S := (continuousOn_psi K).mono hS_sub
  rcases hS_compact.exists_isMinOn hS_ne hcontS with ⟨zstar, hzstarS, hminS⟩
  have hzstar_int : InIntPolytope K zstar := hS_sub hzstarS
  have hmin_all : ∀ y : Fin n → ℝ, InIntPolytope K y → psi K zstar ≤ psi K y := by
    intro y hy
    by_cases hle : psi K y ≤ U0
    · have hyS : y ∈ S :=
        ⟨fun r => inPolytope_coord_abs_le_one (inIntPolytope_subset_inPolytope hy) r,
         hsublevel_slack y hy hle⟩
      exact hminS hyS
    · have hz0 : psi K zstar ≤ U0 := hminS h0S
      linarith
  have hphi : psi K zstar = phiMin K := by
    unfold phiMin
    apply le_antisymm
    · apply le_csInf
      · exact ⟨psi K 0, 0, zero_inIntPolytope K, rfl⟩
      · rintro _ ⟨y, hy, rfl⟩; exact hmin_all y hy
    · apply csInf_le
      · exact ⟨psi K zstar, by rintro _ ⟨y, hy, rfl⟩; exact hmin_all y hy⟩
      · exact ⟨zstar, hzstar_int, rfl⟩
  refine ⟨zstar, ⟨hzstar_int, hmin_all, hphi⟩, ?_⟩
  rintro w ⟨hw_int, hw_min, _⟩
  by_contra hne
  let mid : Fin n → ℝ := zstar + ((1 / 2 : ℝ)) • (w - zstar)
  have hmid_int : InIntPolytope K mid := inIntPolytope_segment hzstar_int hw_int (by norm_num) (by norm_num)
  have h1 := psi_strict_convex_lower hmid_int hzstar_int
  have h2 := psi_strict_convex_lower hmid_int hw_int
  have hdiff1 : zstar - mid = (-(1 / 2 : ℝ)) • (w - zstar) := by
    funext r; simp only [mid, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  have hdiff2 : w - mid = (1 / 2 : ℝ) • (w - zstar) := by
    funext r; simp only [mid, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  have hgrad_cancel : dotProduct (gradPsi K mid) (zstar - mid) + dotProduct (gradPsi K mid) (w - mid) = 0 := by
    rw [hdiff1, hdiff2, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]; ring
  have hpos : 0 < ∑ r : Fin n, (w r - zstar r) ^ 2 := by
    have hex : ∃ r : Fin n, w r ≠ zstar r := by
      by_contra hall; push Not at hall; exact hne (funext hall)
    rcases hex with ⟨r, hr⟩
    exact Finset.sum_pos' (fun i _ => sq_nonneg _) ⟨r, Finset.mem_univ r, sq_pos_of_ne_zero (sub_ne_zero.mpr hr)⟩
  have hsum1 : ∑ r : Fin n, (zstar r - mid r) ^ 2 = (1 / 4 : ℝ) * ∑ r : Fin n, (w r - zstar r) ^ 2 := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ => ?_
    simp only [mid, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring
  have hsum2 : ∑ r : Fin n, (w r - mid r) ^ 2 = (1 / 4 : ℝ) * ∑ r : Fin n, (w r - zstar r) ^ 2 := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ => ?_
    simp only [mid, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring
  have hmid_ge1 : psi K zstar ≤ psi K mid := hmin_all mid hmid_int
  have hmid_ge2 : psi K w ≤ psi K mid := hw_min mid hmid_int
  have hlam : (0 : ℝ) < lam := by unfold lam; norm_num
  nlinarith

theorem phiMin_le {n m : ℕ} {K : Polytope n m} {y : Fin n → ℝ} (hy : InIntPolytope K y) :
    phiMin K ≤ psi K y := by
  rcases psi_unique_minimizer K with ⟨zstar, ⟨_, hmin, hphi⟩, _⟩
  rw [← hphi]
  exact hmin y hy

theorem le_phiMin {n m : ℕ} {K : Polytope n m} {c : ℝ}
    (hc : ∀ y : Fin n → ℝ, InIntPolytope K y → c ≤ psi K y) :
    c ≤ phiMin K := by
  rcases psi_unique_minimizer K with ⟨zstar, ⟨hzstar, _, hphi⟩, _⟩
  rw [← hphi]
  exact hc zstar hzstar

/-! ### Lemma 6 (`lem:outer`): Outer Dikin Radius & Slack Floor -/

theorem lem_outer {n m : ℕ} {K : Polytope n m} {z : Fin n → ℝ}
    (hz : IsCertifiedCenter K z) :
    (∀ y : Fin n → ℝ, InPolytope K y → metricNorm K z (y - z) ≤ outerB m) ∧
    (∀ i : Fin m, K.rho i / (1 + outerB m) ≤ slack K z i) := by
  have houter : ∀ y : Fin n → ℝ, InPolytope K y → metricNorm K z (y - z) ≤ outerB m := by
    intro y hy
    let u := (scaledA K z).mulVec (y - z)
    let t := metricNorm K z (y - z)
    have ht_eq : t = Real.sqrt (∑ i : Fin m, (u i) ^ 2) := by
      simp only [t, metricNorm, metricSq_eq_sum_sq, u]
    have hu_le1 : ∀ i : Fin m, u i ≤ 1 := by
      intro i
      rw [show u i = dotProduct (K.a i) (y - z) / slack K z i from scaledA_mulVec_apply K z (y - z) i]
      rw [div_le_one (slack_pos hz.1 i)]
      unfold slack
      rw [dotProduct_sub]
      linarith [hy i]
    have ht_le_l1 : t ≤ ∑ i : Fin m, |u i| := by
      rw [ht_eq]
      apply Real.sqrt_le_iff.mpr
      refine ⟨Finset.sum_nonneg fun _ _ => abs_nonneg _, ?_⟩
      have hsq : ∀ s : Finset (Fin m), ∑ i ∈ s, (u i) ^ 2 ≤ (∑ i ∈ s, |u i|) ^ 2 := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha]
          have hnn : 0 ≤ ∑ i ∈ s, |u i| := Finset.sum_nonneg fun _ _ => abs_nonneg _
          nlinarith [sq_abs (u a), abs_nonneg (u a)]
      exact hsq Finset.univ
    have hPi := projPi_properties hz.1
    have hgrad_dot : dotProduct (gradPsi K z) (y - z) = ∑ i : Fin m, (lev K z i + lam) * u i := by
      unfold gradPsi
      rw [dotProduct_transpose_mulVec]
      rfl
    have hcs : |dotProduct (gradPsi K z) (y - z)| ≤ tau * t := by
      have h1 := metric_cauchy_schwarz hz.1 (y - z) (gradPsi K z)
      rw [dotProduct_comm] at h1
      have htau : Real.sqrt (invMetricSq K z (gradPsi K z)) ≤ tau := by
        rw [Real.sqrt_le_iff]
        exact ⟨by unfold tau; norm_num, hz.2⟩
      have ht_nn : 0 ≤ t := Real.sqrt_nonneg _
      calc
        |dotProduct (gradPsi K z) (y - z)| ≤ t * Real.sqrt (invMetricSq K z (gradPsi K z)) := h1
        _ ≤ t * tau := mul_le_mul_of_nonneg_left htau ht_nn
        _ = tau * t := mul_comm _ _
    have hlam_pos : (0 : ℝ) < lam := by unfold lam; norm_num
    have hstep1 : lam * t ≤ ∑ i : Fin m, (lev K z i + lam) * |u i| := by
      calc
        lam * t ≤ lam * ∑ i : Fin m, |u i| := mul_le_mul_of_nonneg_left ht_le_l1 (le_of_lt hlam_pos)
        _ = ∑ i : Fin m, lam * |u i| := Finset.mul_sum ..
        _ ≤ ∑ i : Fin m, (lev K z i + lam) * |u i| :=
            Finset.sum_le_sum fun i _ =>
              mul_le_mul_of_nonneg_right (by linarith [(hPi.2.2.2.1 i).1]) (abs_nonneg _)
    have hstep2 : ∑ i : Fin m, (lev K z i + lam) * |u i| =
        2 * (∑ i : Fin m, (lev K z i + lam) * max (u i) 0) - dotProduct (gradPsi K z) (y - z) := by
      rw [hgrad_dot, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      have habs : |u i| = 2 * max (u i) 0 - u i := by
        rcases le_total (u i) 0 with h | h
        · rw [abs_of_nonpos h, max_eq_right h]; ring
        · rw [abs_of_nonneg h, max_eq_left h]; ring
      rw [habs]; ring
    have hpos_sum : ∑ i : Fin m, (lev K z i + lam) * max (u i) 0 ≤ (n : ℝ) + lam * (m : ℝ) := by
      calc
        ∑ i : Fin m, (lev K z i + lam) * max (u i) 0
          ≤ ∑ i : Fin m, (lev K z i + lam) * 1 := by
            refine Finset.sum_le_sum fun i _ => ?_
            have hcoeff : 0 ≤ lev K z i + lam := by linarith [(hPi.2.2.2.1 i).1]
            exact mul_le_mul_of_nonneg_left (max_le (hu_le1 i) (by norm_num)) hcoeff
        _ = ∑ i : Fin m, lev K z i + ∑ _i : Fin m, lam := by simp [Finset.sum_add_distrib]
        _ = (n : ℝ) + lam * (m : ℝ) := by
            rw [hPi.2.2.2.2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]
    have h2nm : 2 * (n : ℝ) ≤ (m : ℝ) := by exact_mod_cast K.cube_ge
    have hgrad_lb : -(tau * t) ≤ dotProduct (gradPsi K z) (y - z) := (abs_le.mp hcs).1
    have hineq : (lam - tau) * t ≤ (1 + 2 * lam) * (m : ℝ) := by linarith
    have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    unfold outerB
    unfold lam tau at hineq
    linarith
  refine ⟨houter, fun i => ?_⟩
  have h0 := houter 0 (zero_inPolytope K)
  have hui : |dotProduct (K.a i) z| / slack K z i ≤ metricNorm K z (0 - z) := by
    have h1 : |dotProduct (K.a i) (0 - z) / slack K z i| ≤ metricNorm K z (0 - z) := by
      have hsq : ((scaledA K z).mulVec (0 - z) i) ^ 2 ≤ metricSq K z (0 - z) := by
        rw [metricSq_eq_sum_sq]
        exact Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
      rw [scaledA_mulVec_apply] at hsq
      unfold metricNorm
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt hsq
    rw [abs_div, abs_of_pos (slack_pos hz.1 i), zero_sub, dotProduct_neg, abs_neg] at h1
    simpa [zero_sub] using h1
  have hle : |dotProduct (K.a i) z| / slack K z i ≤ outerB m := le_trans hui h0
  have hdot_le : dotProduct (K.a i) z ≤ outerB m * slack K z i := by
    have := (div_le_iff₀ (slack_pos hz.1 i)).mp hle
    exact le_trans (le_abs_self _) this
  have hBpos : (0 : ℝ) < 1 + outerB m := by unfold outerB; positivity
  rw [div_le_iff₀ hBpos]
  unfold slack at hdot_le ⊢
  linarith

/-! ### Lemma 7 (`lem:merge`): Soundness of Coordinate-Agreement Merging -/

/-- Lemma 7 (`lem:merge`, Part 1): If `(e_p - e_q)ᵀ H(z)⁻¹ (e_p - e_q) < 1 / (16 B²)` at a
certified center `z`, then `(χ_*)_p = (χ_*)_q` for EVERY minimizer `S_*` of `f`. -/
theorem lem_merge_sound {n m k : ℕ} {K : Polytope n m} {P : BlockPartition n k}
    {f : Finset (Fin n) → ℝ} {z : Fin n → ℝ}
    (hz : IsCertifiedCenter K z) (hinv : InvMin K P f)
    {p q : Fin n}
    (hmerge : invMetricSq K z ((Pi.single p (1 : ℝ) : Fin n → ℝ) - Pi.single q (1 : ℝ)) <
      1 / (16 * (outerB m) ^ 2)) :
    ∀ S : Finset (Fin n), IsMinimizer f S → chi S p = chi S q := by
  intro S hS
  have hchiK : InPolytope K (chi S) := (hinv S hS).1
  have h0K : InPolytope K 0 := zero_inPolytope K
  have h1 : metricNorm K z (chi S - z) ≤ outerB m := (lem_outer hz).1 (chi S) hchiK
  have h2 : metricNorm K z (0 - z) ≤ outerB m := (lem_outer hz).1 0 h0K
  have hchi_norm : metricNorm K z (chi S) ≤ 2 * outerB m := by
    have heq : chi S = (chi S - z) + (-(0 - z)) := by funext r; simp
    rw [heq]
    calc
      metricNorm K z ((chi S - z) + (-(0 - z)))
        ≤ metricNorm K z (chi S - z) + metricNorm K z (-(0 - z)) := metricNorm_add_le K z _ _
      _ = metricNorm K z (chi S - z) + metricNorm K z (0 - z) := by rw [metricNorm_neg]
      _ ≤ outerB m + outerB m := add_le_add h1 h2
      _ = 2 * outerB m := by ring
  let d : Fin n → ℝ := (Pi.single p (1 : ℝ) : Fin n → ℝ) - Pi.single q (1 : ℝ)
  have hdot : dotProduct (chi S) d = chi S p - chi S q := by
    rw [dotProduct_comm]
    simp only [d, sub_dotProduct, dotProduct_single_const, one_mul]
  have hcs := metric_cauchy_schwarz hz.1 (chi S) d
  rw [hdot] at hcs
  have hBpos : 0 < outerB m := by
    have hmpos : 0 < m := by
      have : 0 < n := Fin.pos p
      have := K.cube_ge
      omega
    unfold outerB
    positivity
  have hsqrt : Real.sqrt (invMetricSq K z d) < 1 / (4 * outerB m) := by
    rw [Real.sqrt_lt' (by positivity)]
    have heq : (1 / (4 * outerB m)) ^ 2 = 1 / (16 * (outerB m) ^ 2) := by ring
    rw [heq]
    exact hmerge
  have habs : |chi S p - chi S q| < 1 / 2 := by
    by_cases h0 : metricNorm K z (chi S) = 0
    · rw [h0, zero_mul] at hcs; linarith
    · have hpos_norm : 0 < metricNorm K z (chi S) :=
        lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm h0)
      calc
        |chi S p - chi S q| ≤ metricNorm K z (chi S) * Real.sqrt (invMetricSq K z d) := hcs
        _ < metricNorm K z (chi S) * (1 / (4 * outerB m)) :=
            mul_lt_mul_of_pos_left hsqrt hpos_norm
        _ ≤ (2 * outerB m) * (1 / (4 * outerB m)) :=
            mul_le_mul_of_nonneg_right hchi_norm (by positivity)
        _ = 1 / 2 := by field_simp [ne_of_gt hBpos]; ring
  unfold chi at habs ⊢
  split_ifs at habs ⊢
  · rfl
  · norm_num at habs
  · norm_num at habs
  · rfl

/-- Coarsening is reflexive. -/
lemma coarsens_refl {n k : ℕ} (P : BlockPartition n k) : Coarsens P P :=
  fun r => ⟨r, Finset.Subset.refl _⟩

/-- Coarsening is transitive. -/
lemma coarsens_trans {n k₁ k₂ k₃ : ℕ} {P₁ : BlockPartition n k₁} {P₂ : BlockPartition n k₂}
    {P₃ : BlockPartition n k₃} (h12 : Coarsens P₁ P₂) (h23 : Coarsens P₂ P₃) :
    Coarsens P₁ P₃ := fun r => by
  rcases h12 r with ⟨r₂, hsub1⟩
  rcases h23 r₂ with ⟨r₃, hsub2⟩
  exact ⟨r₃, hsub1.trans hsub2⟩

/-- Pure deterministic block-merge operation combining blocks `r₁ ≠ r₂` into a single block
(depends ONLY on `P, r₁, r₂`, zero oracle access). -/
def mergeTwoBlocks {n k : ℕ} (P : BlockPartition n k) {r₁ r₂ : Fin k} (hne : r₁ ≠ r₂) :
    BlockPartition n (k - 1) :=
  let emb : Fin (k - 1) → Fin k := fun j =>
    if h : j.val < r₂.val then ⟨j.val, by omega⟩ else ⟨j.val + 1, by omega⟩
  have hemb_inj : Function.Injective emb := by
    intro a b h
    have hv := congrArg Fin.val h
    dsimp only [emb] at hv
    split_ifs at hv <;> dsimp only at hv <;> exact Fin.ext (by omega)
  have hemb_ne : ∀ j : Fin (k - 1), emb j ≠ r₂ := by
    intro j h
    have hv := congrArg Fin.val h
    dsimp only [emb] at hv
    split_ifs at hv <;> dsimp only at hv <;> omega
  have hemb_surj : ∀ r : Fin k, r ≠ r₂ → ∃ j : Fin (k - 1), emb j = r := by
    intro r hr
    have hrv : r.val ≠ r₂.val := fun h => hr (Fin.ext h)
    by_cases hlt : r.val < r₂.val
    · refine ⟨⟨r.val, by omega⟩, Fin.ext ?_⟩
      simp [emb, hlt]
    · refine ⟨⟨r.val - 1, by omega⟩, Fin.ext ?_⟩
      have hge : ¬ (r.val - 1 < r₂.val) := by omega
      simp only [emb, hge, ↓reduceDIte]
      omega
  { block := fun j => if emb j = r₁ then P.block r₁ ∪ P.block r₂ else P.block (emb j)
    rep := fun j => P.rep (emb j)
    rep_mem := fun j => by
      split_ifs with h
      · rw [h]; exact Finset.mem_union_left _ (P.rep_mem r₁)
      · exact P.rep_mem (emb j)
    disjoint := fun j₁ j₂ hjne => by
      have hene : emb j₁ ≠ emb j₂ := fun h => hjne (hemb_inj h)
      by_cases h1 : emb j₁ = r₁ <;> by_cases h2 : emb j₂ = r₁ <;> simp only [h1, h2, ↓reduceIte]
      · exact absurd (h1.trans h2.symm) hene
      · rw [Finset.disjoint_union_left]
        exact ⟨P.disjoint r₁ (emb j₂) (h1 ▸ hene), P.disjoint r₂ (emb j₂) (Ne.symm (hemb_ne j₂))⟩
      · rw [Finset.disjoint_union_right]
        exact ⟨P.disjoint (emb j₁) r₁ (h2 ▸ hene), P.disjoint (emb j₁) r₂ (hemb_ne j₁)⟩
      · exact P.disjoint (emb j₁) (emb j₂) hene
    cover := fun i => by
      rcases P.cover i with ⟨r, hr⟩
      by_cases hr2 : r = r₂
      · subst hr2
        rcases hemb_surj r₁ hne with ⟨j, hj⟩
        refine ⟨j, ?_⟩
        simp [hj, hr]
      · rcases hemb_surj r hr2 with ⟨j, hj⟩
        refine ⟨j, ?_⟩
        by_cases hj1 : emb j = r₁
        · simp only [hj1, ↓reduceIte, Finset.mem_union]; left; rwa [← hj1, hj]
        · have hne' : r ≠ r₁ := hj ▸ hj1
          simp only [hj, hne', ↓reduceIte]; exact hr }

/-- Merging two blocks strictly coarsens `P`. -/
lemma mergeTwoBlocks_coarsens {n k : ℕ} (P : BlockPartition n k) {r₁ r₂ : Fin k} (hne : r₁ ≠ r₂) :
    Coarsens P (mergeTwoBlocks P hne) := by
  intro r
  let emb : Fin (k - 1) → Fin k := fun j =>
    if h : j.val < r₂.val then ⟨j.val, by omega⟩ else ⟨j.val + 1, by omega⟩
  have hemb_surj : ∀ q : Fin k, q ≠ r₂ → ∃ j : Fin (k - 1), emb j = q := by
    intro q hq
    have hqv : q.val ≠ r₂.val := fun h => hq (Fin.ext h)
    by_cases hlt : q.val < r₂.val
    · exact ⟨⟨q.val, by omega⟩, Fin.ext (by simp [emb, hlt])⟩
    · refine ⟨⟨q.val - 1, by omega⟩, Fin.ext ?_⟩
      have hge : ¬ (q.val - 1 < r₂.val) := by omega
      simp only [emb, hge, ↓reduceDIte]; omega
  by_cases hr2 : r = r₂
  · rcases hemb_surj r₁ hne with ⟨j, hj⟩
    refine ⟨j, ?_⟩
    rw [hr2]
    change P.block r₂ ⊆ if emb j = r₁ then P.block r₁ ∪ P.block r₂ else P.block (emb j)
    simp only [hj, ↓reduceIte]
    exact Finset.subset_union_right
  · rcases hemb_surj r hr2 with ⟨j, hj⟩
    refine ⟨j, ?_⟩
    change P.block r ⊆ if emb j = r₁ then P.block r₁ ∪ P.block r₂ else P.block (emb j)
    split_ifs with h1
    · rw [← hj, h1]; exact Finset.subset_union_left
    · rw [hj]

/-- Lemma 7 (`lem:merge`, Part 2): Merging two distinct blocks `r₁ ≠ r₂` whose representatives
satisfy the agreement test `(6)` preserves invariant (I2) (`InvMin K P' f`) without modifying
`K`, `Ψ`, or `z`. -/
theorem mergeTwoBlocks_invMin {n m k : ℕ} {K : Polytope n m} {P : BlockPartition n k}
    {f : Finset (Fin n) → ℝ} {z : Fin n → ℝ}
    (hz : IsCertifiedCenter K z) (hinv : InvMin K P f)
    {r₁ r₂ : Fin k} (hne : r₁ ≠ r₂)
    (hmerge : invMetricSq K z ((Pi.single (P.rep r₁) (1 : ℝ) : Fin n → ℝ) -
      Pi.single (P.rep r₂) (1 : ℝ)) < 1 / (16 * (outerB m) ^ 2)) :
    InvMin K (mergeTwoBlocks P hne) f := by
  intro S hS
  refine ⟨(hinv S hS).1, fun j => ?_⟩
  have hconst := (hinv S hS).2
  have hagree : chi S (P.rep r₁) = chi S (P.rep r₂) := lem_merge_sound hz hinv hmerge S hS
  have hiff : P.rep r₁ ∈ S ↔ P.rep r₂ ∈ S := by
    unfold chi at hagree
    split_ifs at hagree <;> simp_all
  let emb : Fin (k - 1) → Fin k := fun j =>
    if h : j.val < r₂.val then ⟨j.val, by omega⟩ else ⟨j.val + 1, by omega⟩
  change S ∩ (if emb j = r₁ then P.block r₁ ∪ P.block r₂ else P.block (emb j)) = ∅ ∨
    S ∩ (if emb j = r₁ then P.block r₁ ∪ P.block r₂ else P.block (emb j)) =
      (if emb j = r₁ then P.block r₁ ∪ P.block r₂ else P.block (emb j))
  by_cases h1 : emb j = r₁
  · simp only [h1, ↓reduceIte]
    rcases hconst r₁ with h1' | h1' <;> rcases hconst r₂ with h2' | h2'
    · left; rw [Finset.inter_union_distrib_left, h1', h2', Finset.empty_union]
    · exfalso
      have hrep2 : P.rep r₂ ∈ S := (Finset.mem_inter.mp (by rw [h2']; exact P.rep_mem r₂)).1
      have hrep1 : P.rep r₁ ∈ S := hiff.mpr hrep2
      have : P.rep r₁ ∈ S ∩ P.block r₁ := Finset.mem_inter.mpr ⟨hrep1, P.rep_mem r₁⟩
      rw [h1'] at this; exact Finset.notMem_empty _ this
    · exfalso
      have hrep1 : P.rep r₁ ∈ S := (Finset.mem_inter.mp (by rw [h1']; exact P.rep_mem r₁)).1
      have hrep2 : P.rep r₂ ∈ S := hiff.mp hrep1
      have : P.rep r₂ ∈ S ∩ P.block r₂ := Finset.mem_inter.mpr ⟨hrep2, P.rep_mem r₂⟩
      rw [h2'] at this; exact Finset.notMem_empty _ this
    · right; rw [Finset.inter_union_distrib_left, h1', h2']
  · simp only [h1, ↓reduceIte]
    exact hconst (emb j)

/-- Pure deterministic oracle-independent agreement-merge pass (depends ONLY on `(K, z, P)`):
repeatedly merges any pair of blocks violating separation `(6)` until no mergeable pair remains. -/
noncomputable def mergePassPure {n m : ℕ} (K : Polytope n m) (z : Fin n → ℝ) :
    ∀ {k : ℕ}, 1 ≤ k → BlockPartition n k → Σ k' : ℕ, BlockPartition n k'
  | 0, hk, _ => absurd hk (by omega)
  | k + 1, _, P =>
    open Classical in
    if hex : ∃ r₁ r₂ : Fin (k + 1), r₁ ≠ r₂ ∧
        invMetricSq K z ((Pi.single (P.rep r₁) (1 : ℝ) : Fin n → ℝ) -
          Pi.single (P.rep r₂) (1 : ℝ)) < 1 / (16 * (outerB m) ^ 2) then
      let r₁ := Classical.choose hex
      let h1 := Classical.choose_spec hex
      let r₂ := Classical.choose h1
      let h2 := Classical.choose_spec h1
      have hk1 : 1 ≤ k := by
        have ha := r₁.isLt; have hb := r₂.isLt
        have hne : r₁.val ≠ r₂.val := fun h => h2.1 (Fin.ext h)
        omega
      mergePassPure K z hk1 (mergeTwoBlocks P h2.1)
    else ⟨k + 1, P⟩

/-- Full specification of the pure deterministic merge pass `mergePassPure`:
guarantees `1 ≤ k' ≤ k`, coarsening `Coarsens P P'`, no remaining mergeable pair, and
preserves `InvMin K P f` for EVERY submodular function `f` without ever querying `f`! -/
theorem mergePassPure_spec {n m : ℕ} (K : Polytope n m) (z : Fin n → ℝ) :
    ∀ {k : ℕ} (hk : 1 ≤ k) (P : BlockPartition n k),
      let res := mergePassPure K z hk P
      1 ≤ res.1 ∧ res.1 ≤ k ∧ Coarsens P res.2 ∧
      (∀ r₁ r₂ : Fin res.1, r₁ ≠ r₂ →
        1 / (16 * (outerB m) ^ 2) ≤
          invMetricSq K z ((Pi.single (res.2.rep r₁) (1 : ℝ) : Fin n → ℝ) -
            Pi.single (res.2.rep r₂) (1 : ℝ))) ∧
      (∀ {f : Finset (Fin n) → ℝ}, IsCertifiedCenter K z → InvMin K P f → InvMin K res.2 f) := by
  intro k
  induction k with
  | zero => intro hk; omega
  | succ k ih =>
    intro hk P
    by_cases hex : ∃ r₁ r₂ : Fin (k + 1), r₁ ≠ r₂ ∧
        invMetricSq K z ((Pi.single (P.rep r₁) (1 : ℝ) : Fin n → ℝ) -
          Pi.single (P.rep r₂) (1 : ℝ)) < 1 / (16 * (outerB m) ^ 2)
    · let r₁ := Classical.choose hex
      let h1 := Classical.choose_spec hex
      let r₂ := Classical.choose h1
      let h2 := Classical.choose_spec h1
      have hk1 : 1 ≤ k := by
        have ha := r₁.isLt; have hb := r₂.isLt
        have hne : r₁.val ≠ r₂.val := fun h => h2.1 (Fin.ext h)
        omega
      have hstep : mergePassPure K z hk P = mergePassPure K z hk1 (mergeTwoBlocks P h2.1) := by
        rw [mergePassPure]; simp only [hex, ↓reduceDIte]
      have hrec := ih hk1 (mergeTwoBlocks P h2.1)
      dsimp only
      rw [hstep]
      refine ⟨hrec.1, Nat.le_succ_of_le hrec.2.1,
        coarsens_trans (mergeTwoBlocks_coarsens P h2.1) hrec.2.2.1,
        hrec.2.2.2.1, ?_⟩
      intro f hz hinv
      exact hrec.2.2.2.2 hz (mergeTwoBlocks_invMin hz hinv h2.1 h2.2)
    · have hstep : mergePassPure K z hk P = ⟨k + 1, P⟩ := by
        rw [mergePassPure]; simp only [hex, ↓reduceDIte]
      dsimp only
      rw [hstep]
      push Not at hex
      exact ⟨hk, le_refl _, coarsens_refl P, hex, fun _ hinv => hinv⟩

/-- Full agreement-merge termination (Lemma 7): produces a coarsened partition `P'` with
`1 ≤ k' ≤ k` blocks preserving `InvMin K P' f` and no remaining mergeable pair. -/
theorem agreement_merge_pass {n m k : ℕ} (hk : 1 ≤ k) {K : Polytope n m}
    (P : BlockPartition n k) {f : Finset (Fin n) → ℝ} {z : Fin n → ℝ}
    (hz : IsCertifiedCenter K z) (hinv : InvMin K P f) :
    ∃ (k' : ℕ) (P' : BlockPartition n k'),
      1 ≤ k' ∧ k' ≤ k ∧ Coarsens P P' ∧ InvMin K P' f ∧
      ∀ r₁ r₂ : Fin k', r₁ ≠ r₂ →
        1 / (16 * (outerB m) ^ 2) ≤
          invMetricSq K z ((Pi.single (P'.rep r₁) (1 : ℝ) : Fin n → ℝ) -
            Pi.single (P'.rep r₂) (1 : ℝ)) := by
  have hspec := mergePassPure_spec K z hk P
  exact ⟨(mergePassPure K z hk P).1, (mergePassPure K z hk P).2,
    hspec.1, hspec.2.1, hspec.2.2.1, hspec.2.2.2.2 hz hinv, hspec.2.2.2.1⟩

end StronglyPolySFM
