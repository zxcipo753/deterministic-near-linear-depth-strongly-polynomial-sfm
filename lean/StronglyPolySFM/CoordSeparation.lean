module

public import StronglyPolySFM.HybridBarrier
public import StronglyPolySFM.SpecDefs
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# StronglyPolySFM.CoordSeparation

Section 4 of the manuscript:
- Bounds on `D(n) = n^2 · 16^{⌈log_2 n⌉ + 1} ≤ 256 n^6` and `δ(n, m) ∈ (0, 1)`;
- Exact averaging proof of the weighted joining rule (average total charge `< 16 W`),
  existence of a grid point `t_{j*} ∈ [1/2, 1)` with total charge `≤ 16 W`, active-indicator
  initial segment property (`j' ≤ K_0 - 1`), and separation ratio
  `|a + t_{j*} b'| ≥ c_d (w / w')^2 > 0`;
- v1.1.0 sweep-line equivalence (`sweepIntervalQ_iff`): explicit root sorting (`r_min ≤ r_max`),
  clipping (`max 0 (⌊r_min⌋ + 1)`, `min G ⌈r_max⌉`), empty-interval discarding, and exact
  coincident-event aggregation;
- Proposition 8 (`prop:sep`): balanced binary tree of `⌈log_2 n⌉` levels + root join with `z`,
  yielding `x ∈ int(K)` with `‖x - z‖_{H(z)} ≤ η` and `|x_p - x_q| ≥ δ` for all distinct
  surviving representatives `p, q`.
-/

namespace StronglyPolySFM

open scoped BigOperators
open StronglyPolySFM.SpecDefs

/-! ### Explicit Bounds on `D(n)` and `δ(n, m)` -/

theorem sepD_pos {n : ℕ} (hn : 1 ≤ n) : 0 < sepD n := by
  unfold sepD
  positivity

theorem sepD_le {n : ℕ} (hn : 2 ≤ n) : sepD n ≤ 256 * n ^ 6 := by
  unfold sepD
  have hclog : 2 ^ Nat.clog 2 n < 2 * n := by
    rcases Nat.eq_zero_or_pos (Nat.clog 2 n) with h0 | hpos
    · rw [h0]; omega
    · have hlt : 2 ^ (Nat.clog 2 n - 1) < n :=
        (Nat.lt_clog_iff_pow_lt (by norm_num : 1 < 2)).mp (Nat.sub_lt hpos Nat.zero_lt_one)
      have hpow : 2 ^ Nat.clog 2 n = 2 * 2 ^ (Nat.clog 2 n - 1) := by
        conv_lhs => rw [show Nat.clog 2 n = (Nat.clog 2 n - 1) + 1 by omega]
        rw [pow_succ']
      omega
  have h16 : 16 ^ (Nat.clog 2 n + 1) = 16 * (2 ^ Nat.clog 2 n) ^ 4 := by
    rw [pow_succ', show (16 : ℕ) = 2 ^ 4 by norm_num, ← pow_mul, ← pow_mul, mul_comm 4]
  have h4 : (2 ^ Nat.clog 2 n) ^ 4 ≤ (2 * n) ^ 4 := Nat.pow_le_pow_left (le_of_lt hclog) 4
  have h256 : 16 * (2 * n) ^ 4 = 256 * n ^ 4 := by ring
  calc
    n ^ 2 * 16 ^ (Nat.clog 2 n + 1)
      = n ^ 2 * (16 * (2 ^ Nat.clog 2 n) ^ 4) := by rw [h16]
    _ ≤ n ^ 2 * (16 * (2 * n) ^ 4) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h4)
    _ = 256 * n ^ 6 := by rw [h256]; ring

theorem sepDelta_pos {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) : 0 < sepDelta n m := by
  unfold sepDelta eta outerB
  have hD : (0 : ℝ) < (sepD n : ℝ) := by exact_mod_cast sepD_pos hn
  positivity

theorem sepDelta_lt_one {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) : sepDelta n m < 1 := by
  unfold sepDelta eta outerB
  have hD : (1 : ℝ) ≤ (sepD n : ℝ) := by exact_mod_cast sepD_pos hn
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hD2 : (1 : ℝ) ≤ (sepD n : ℝ) ^ 2 := by nlinarith
  have hm2 : (64 : ℝ) ^ 2 ≤ (64 * (m : ℝ)) ^ 2 := by nlinarith
  have hnm : (32 : ℝ) * 64 ^ 2 ≤ 32 * (n : ℝ) * (64 * (m : ℝ)) ^ 2 := by nlinarith
  have hden : (1 : ℝ) < 32 * (n : ℝ) * (64 * (m : ℝ)) ^ 2 * (sepD n : ℝ) ^ 2 := by nlinarith
  rw [div_lt_one (by positivity)]
  have h65 : (1 / 65536 : ℝ) ≤ 1 := by norm_num
  linarith

/-! ### Weighted Joining Rule: Exact Averaging & Active-Indicator Structure -/

lemma gridPoint_mem_Ico {G j : ℕ} (hG : 0 < G) (hj : j < G) :
    (1 / 2 : ℝ) ≤ gridPoint G j ∧ gridPoint G j < 1 := by
  unfold gridPoint
  have hGp : (0 : ℝ) < (G : ℝ) := by exact_mod_cast hG
  have hjp : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
  have hjlt : (j : ℝ) < (G : ℝ) := by exact_mod_cast hj
  constructor
  · rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 2) (by positivity)]
    push_cast; linarith
  · rw [div_lt_one (by positivity)]
    push_cast; linarith

/-- Key dichotomy in Section 4: if `h ≥ 1`, `t ∈ [1/2, 1)`, `c > 0`, `c = |a|` or `c = |b|`,
and `|a + t * b| < 4^{-h} * c`, then `(3 / 4) * c ≤ |b|`. -/
lemma join_coeff_lower_bound {a b c t : ℝ} {h : ℕ} (hh : 1 ≤ h)
    (ht0 : 0 ≤ t) (ht1 : t < 1) (hc : 0 < c)
    (hside : c = |a| ∨ c = |b|)
    (hevt : |a + t * b| < ((4 : ℝ) ^ h)⁻¹ * c) :
    (3 / 4 : ℝ) * c ≤ |b| := by
  rcases hside with ha | hb
  · have h4 : (4 : ℝ) ≤ (4 : ℝ) ^ h := by
      have : (4 : ℝ) ^ 1 ≤ (4 : ℝ) ^ h := pow_le_pow_right₀ (by norm_num) hh
      simpa using this
    have hinv : ((4 : ℝ) ^ h)⁻¹ ≤ 1 / 4 := by
      rw [inv_eq_one_div]
      exact one_div_le_one_div_of_le (by norm_num) h4
    have hlt : |a + t * b| < (1 / 4 : ℝ) * c := by
      calc |a + t * b| < ((4 : ℝ) ^ h)⁻¹ * c := hevt
        _ ≤ (1 / 4 : ℝ) * c := mul_le_mul_of_nonneg_right hinv (le_of_lt hc)
    have htri : |a| - |t * b| ≤ |a + t * b| := by
      have := abs_sub_abs_le_abs_sub a (-(t * b))
      simpa [sub_neg_eq_add, abs_neg] using this
    rw [abs_mul, abs_of_nonneg ht0] at htri
    have htb : (3 / 4 : ℝ) * c < t * |b| := by linarith
    have hle : t * |b| ≤ 1 * |b| := mul_le_mul_of_nonneg_right (le_of_lt ht1) (abs_nonneg b)
    linarith
  · rw [← hb]; linarith

/-- Grid-point count bound for a single level `h ≥ 1`:
at most `(16 / 3) * G * 4^{-h} + 1` grid indices `j < G` satisfy `|a + t_j * b| < 4^{-h} * c`. -/
lemma join_level_bad_count {a b c : ℝ} {G h : ℕ} (hG : 0 < G) (hh : 1 ≤ h) (hc : 0 < c)
    (hside : c = |a| ∨ c = |b|) :
    ((Finset.range G).filter (fun j => |a + gridPoint G j * b| < ((4 : ℝ) ^ h)⁻¹ * c)).card ≤
      (16 / 3 : ℝ) * (G : ℝ) * ((4 : ℝ) ^ h)⁻¹ + 1 := by
  let S := (Finset.range G).filter (fun j => |a + gridPoint G j * b| < ((4 : ℝ) ^ h)⁻¹ * c)
  by_cases hSne : S.Nonempty
  · let jmin := S.min' hSne
    let jmax := S.max' hSne
    have hmin_mem : jmin ∈ S := Finset.min'_mem S hSne
    have hmax_mem : jmax ∈ S := Finset.max'_mem S hSne
    have hmin_lt : jmin < G := Finset.mem_range.mp (Finset.mem_filter.mp hmin_mem).1
    have hmax_lt : jmax < G := Finset.mem_range.mp (Finset.mem_filter.mp hmax_mem).1
    have hmin_ev : |a + gridPoint G jmin * b| < ((4 : ℝ) ^ h)⁻¹ * c := (Finset.mem_filter.mp hmin_mem).2
    have hmax_ev : |a + gridPoint G jmax * b| < ((4 : ℝ) ^ h)⁻¹ * c := (Finset.mem_filter.mp hmax_mem).2
    have htmin := gridPoint_mem_Ico hG hmin_lt
    have hb_ge : (3 / 4 : ℝ) * c ≤ |b| :=
      join_coeff_lower_bound hh (by linarith [htmin.1]) htmin.2 hc hside hmin_ev
    have hb_pos : 0 < |b| := by linarith
    have hmin_le_max : jmin ≤ jmax := Finset.min'_le S jmax hmax_mem
    have hdiff_t : gridPoint G jmax - gridPoint G jmin = ((jmax - jmin : ℕ) : ℝ) / (2 * (G : ℝ)) := by
      unfold gridPoint
      rw [← sub_div, Nat.cast_sub hmin_le_max]
      push_cast; ring
    have hdiff_prod : ((jmax - jmin : ℕ) : ℝ) / (2 * (G : ℝ)) * |b| < 2 * ((4 : ℝ) ^ h)⁻¹ * c := by
      have h1 : (gridPoint G jmax - gridPoint G jmin) * b =
          (a + gridPoint G jmax * b) - (a + gridPoint G jmin * b) := by ring
      have h2 : |(gridPoint G jmax - gridPoint G jmin) * b| ≤
          |a + gridPoint G jmax * b| + |a + gridPoint G jmin * b| := by
        rw [h1]; exact abs_sub _ _
      rw [abs_mul, hdiff_t, abs_of_nonneg (by positivity)] at h2
      linarith
    have hdiff_bound : ((jmax - jmin : ℕ) : ℝ) ≤ (16 / 3 : ℝ) * (G : ℝ) * ((4 : ℝ) ^ h)⁻¹ := by
      have hGpos : (0 : ℝ) < 2 * (G : ℝ) := by positivity
      have hmul : ((jmax - jmin : ℕ) : ℝ) / (2 * (G : ℝ)) * ((3 / 4 : ℝ) * c) <
          2 * ((4 : ℝ) ^ h)⁻¹ * c := by
        calc
          ((jmax - jmin : ℕ) : ℝ) / (2 * (G : ℝ)) * ((3 / 4 : ℝ) * c)
            ≤ ((jmax - jmin : ℕ) : ℝ) / (2 * (G : ℝ)) * |b| :=
              mul_le_mul_of_nonneg_left hb_ge (by positivity)
          _ < 2 * ((4 : ℝ) ^ h)⁻¹ * c := hdiff_prod
      have hdiv : ((jmax - jmin : ℕ) : ℝ) / (2 * (G : ℝ)) < (8 / 3 : ℝ) * ((4 : ℝ) ^ h)⁻¹ := by
        nlinarith
      have := (div_lt_iff₀ hGpos).mp hdiv
      linarith
    have hsub : S ⊆ Finset.Icc jmin jmax := by
      intro j hj
      exact Finset.mem_Icc.mpr ⟨Finset.min'_le S j hj, Finset.le_max' S j hj⟩
    have hcard : S.card ≤ jmax - jmin + 1 := by
      calc S.card ≤ (Finset.Icc jmin jmax).card := Finset.card_le_card hsub
        _ = jmax + 1 - jmin := Nat.card_Icc jmin jmax
        _ = jmax - jmin + 1 := by omega
    have hcardR : (S.card : ℝ) ≤ ((jmax - jmin : ℕ) : ℝ) + 1 := by
      exact_mod_cast hcard
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty] at hSne
    change (S.card : ℝ) ≤ _
    rw [hSne, Finset.card_empty, Nat.cast_zero]
    positivity

/-- Geometric series helper: `∑_{h=1}^{K0-1} 2^{-h} ≤ 1` and `∑_{h=1}^{K0-1} 2^h ≤ 2^{K0}`. -/
lemma sum_inv_two_pow_le_one (K0 : ℕ) :
    ∑ h ∈ Finset.Ico 1 K0, ((2 : ℝ) ^ h)⁻¹ ≤ 1 := by
  induction K0 with
  | zero => simp
  | succ k ih =>
    cases k with
    | zero => simp
    | succ k' =>
      have hsum : ∑ h ∈ Finset.Ico 1 (k' + 2), ((2 : ℝ) ^ h)⁻¹ =
          1 - ((2 : ℝ) ^ (k' + 1))⁻¹ := by
        clear ih
        induction k' with
        | zero =>
          have hIco : Finset.Ico 1 2 = {1} := rfl
          rw [hIco]
          norm_num
        | succ m ihm =>
          rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ m + 2), ihm]
          rw [pow_succ]
          field_simp
          ring
      rw [hsum]
      have : (0 : ℝ) ≤ ((2 : ℝ) ^ (k' + 1))⁻¹ := by positivity
      linarith

lemma sum_two_pow_Ico_le (K0 : ℕ) :
    ∑ h ∈ Finset.Ico 1 K0, (2 : ℝ) ^ h ≤ (2 : ℝ) ^ K0 := by
  induction K0 with
  | zero => simp
  | succ k ih =>
    cases k with
    | zero => simp
    | succ k' =>
      rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ k' + 1)]
      have hpow : (2 : ℝ) ^ (k' + 2) = (2 : ℝ) ^ (k' + 1) + (2 : ℝ) ^ (k' + 1) := by
        rw [pow_succ]; ring
      linarith [ih]

/-- Single-pair average charge bound: `∑_{j < G} pairCharge l r K0 rec (t_j) < 16 * G * rec.w`
when `G = 2^{K0 + 1}` and `pairDesig l r rec > 0`. -/
lemma sum_pairCharge_lt {n : ℕ} (l r : Fin n → ℝ) (K0 : ℕ) (rec : JoinPair n)
    (hc : 0 < pairDesig l r rec) :
    let G := 2 ^ (K0 + 1)
    (∑ j ∈ Finset.range G, pairCharge l r K0 rec (gridPoint G j) : ℕ) < 16 * G * rec.w := by
  intro G
  have hG : 0 < G := by positivity
  have hside : pairDesig l r rec = |l rec.p - l rec.q| ∨ pairDesig l r rec = |r rec.p - r rec.q| := by
    unfold pairDesig
    cases rec.fromLeft <;> simp
  -- Work in ℝ for clean division/summation
  suffices hR : ((∑ j ∈ Finset.range G, pairCharge l r K0 rec (gridPoint G j) : ℕ) : ℝ) <
      (16 * G * rec.w : ℕ) by exact_mod_cast hR
  push_cast
  unfold pairCharge
  simp only [Nat.cast_sum, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  rw [← Finset.mul_sum]
  have hwpos : (0 : ℝ) < (rec.w : ℝ) := by exact_mod_cast rec.w_pos
  suffices hinner : ∑ j ∈ Finset.range G,
      ((1 : ℝ) + ∑ h ∈ Finset.range K0,
        ((if |l rec.p - l rec.q + gridPoint G j * (r rec.p - r rec.q)| <
            ((4 : ℝ) ^ h)⁻¹ * pairDesig l r rec then 2 ^ h else 0 : ℕ) : ℝ)) < 16 * (G : ℝ) by
    nlinarith
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
    Finset.sum_comm]
  have hterm : ∀ h ∈ Finset.range K0,
      ∑ j ∈ Finset.range G,
        ((if |l rec.p - l rec.q + gridPoint G j * (r rec.p - r rec.q)| <
            ((4 : ℝ) ^ h)⁻¹ * pairDesig l r rec then 2 ^ h else 0 : ℕ) : ℝ) =
      (2 : ℝ) ^ h *
        (((Finset.range G).filter (fun j =>
          |l rec.p - l rec.q + gridPoint G j * (r rec.p - r rec.q)| <
            ((4 : ℝ) ^ h)⁻¹ * pairDesig l r rec)).card : ℝ) := by
    intro h _
    simp_rw [apply_ite (Nat.cast (R := ℝ)), Nat.cast_pow, Nat.cast_ofNat, Nat.cast_zero,
      ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  rw [Finset.sum_congr rfl hterm]
  cases K0 with
  | zero =>
    simp
    have : (0 : ℝ) < (G : ℝ) := by exact_mod_cast hG
    linarith
  | succ k =>
    have hsplit : Finset.range (k + 1) = insert 0 (Finset.Ico 1 (k + 1)) := by
      ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
    rw [hsplit, Finset.sum_insert (by simp)]
    have h0_le : (2 : ℝ) ^ 0 *
        (((Finset.range G).filter (fun j =>
          |l rec.p - l rec.q + gridPoint G j * (r rec.p - r rec.q)| <
            ((4 : ℝ) ^ 0)⁻¹ * pairDesig l r rec)).card : ℝ) ≤ (G : ℝ) := by
      simp only [pow_zero, one_mul]
      exact_mod_cast (Finset.card_filter_le (Finset.range G) _).trans (by simp)
    have hrest : ∑ h ∈ Finset.Ico 1 (k + 1),
        (2 : ℝ) ^ h *
          (((Finset.range G).filter (fun j =>
            |l rec.p - l rec.q + gridPoint G j * (r rec.p - r rec.q)| <
              ((4 : ℝ) ^ h)⁻¹ * pairDesig l r rec)).card : ℝ) ≤
        (16 / 3 : ℝ) * (G : ℝ) + (2 : ℝ) ^ (k + 1) := by
      calc
        _ ≤ ∑ h ∈ Finset.Ico 1 (k + 1),
            (2 : ℝ) ^ h * ((16 / 3 : ℝ) * (G : ℝ) * ((4 : ℝ) ^ h)⁻¹ + 1) := by
            refine Finset.sum_le_sum fun h hh => ?_
            exact mul_le_mul_of_nonneg_left
              (join_level_bad_count hG (Finset.mem_Ico.mp hh).1 hc hside) (by positivity)
        _ = (16 / 3 : ℝ) * (G : ℝ) * (∑ h ∈ Finset.Ico 1 (k + 1), ((2 : ℝ) ^ h)⁻¹) +
            ∑ h ∈ Finset.Ico 1 (k + 1), (2 : ℝ) ^ h := by
            simp_rw [mul_add, mul_one, Finset.sum_add_distrib, Finset.mul_sum]
            congr 1
            refine Finset.sum_congr rfl fun h _ => ?_
            have h4 : ((4 : ℝ) ^ h)⁻¹ = (((2 : ℝ) ^ h)⁻¹) * (((2 : ℝ) ^ h)⁻¹) := by
              rw [show (4 : ℝ) = 2 * 2 by norm_num, mul_pow, mul_inv]
            rw [h4]
            have h2ne : (2 : ℝ) ^ h ≠ 0 := by positivity
            field_simp [h2ne]
        _ ≤ (16 / 3 : ℝ) * (G : ℝ) * 1 + (2 : ℝ) ^ (k + 1) := by
            apply add_le_add
            · exact mul_le_mul_of_nonneg_left (sum_inv_two_pow_le_one (k + 1)) (by positivity)
            · exact sum_two_pow_Ico_le (k + 1)
        _ = (16 / 3 : ℝ) * (G : ℝ) + (2 : ℝ) ^ (k + 1) := by ring
    have hG_eq : (G : ℝ) = 2 * (2 : ℝ) ^ (k + 1) := by
      dsimp only [G]; push_cast; rw [pow_succ]; ring
    have hGpos : (0 : ℝ) < (G : ℝ) := by exact_mod_cast hG
    linarith

/-- Active-indicator initial-segment lemma: if `totalCharge ≤ 16 W` with `2^{K0} > 16 W`,
then for every pair `rec ∈ recs`, its new weight `w' = pairCharge` satisfies
`w' ≥ rec.w`, `|a + t * b| ≥ pairDesig * (w / w')^2 > 0`. -/
lemma pairCharge_sep_ratio {n : ℕ} (l r : Fin n → ℝ) (K0 W : ℕ) (rec : JoinPair n)
    (hc : 0 < pairDesig l r rec) (hK0 : 16 * W < 2 ^ K0) (t : ℝ)
    (hle : pairCharge l r K0 rec t ≤ 16 * W) :
    rec.w ≤ pairCharge l r K0 rec t ∧
    pairDesig l r rec * ((rec.w : ℝ) / (pairCharge l r K0 rec t : ℝ)) ^ 2 ≤
      |(l rec.p - l rec.q) + t * (r rec.p - r rec.q)| := by
  let a := l rec.p - l rec.q
  let b := r rec.p - r rec.q
  let c := pairDesig l r rec
  let P : ℕ → Prop := fun h => |a + t * b| < ((4 : ℝ) ^ h)⁻¹ * c
  have hmono : ∀ h₁ h₂ : ℕ, h₁ ≤ h₂ → P h₂ → P h₁ := by
    intro h₁ h₂ h12 hP2
    have h4 : (4 : ℝ) ^ h₁ ≤ (4 : ℝ) ^ h₂ := pow_le_pow_right₀ (by norm_num) h12
    have hinv : ((4 : ℝ) ^ h₂)⁻¹ ≤ ((4 : ℝ) ^ h₁)⁻¹ := inv_anti₀ (by positivity) h4
    exact lt_of_lt_of_le hP2 (mul_le_mul_of_nonneg_right hinv (le_of_lt hc))
  -- Cannot have all `h < K0` active, since that gives `w * 2^K0 > 16 W`
  have hex_false : ∃ h < K0, ¬ P h := by
    by_contra hall
    push Not at hall
    have hsum : ∑ h ∈ Finset.range K0, (if P h then 2 ^ h else 0) = 2 ^ K0 - 1 := by
      have heq : ∑ h ∈ Finset.range K0, (if P h then 2 ^ h else 0) =
          ∑ h ∈ Finset.range K0, 2 ^ h :=
        Finset.sum_congr rfl fun h hh => by simp [hall h (Finset.mem_range.mp hh)]
      rw [heq]
      clear heq hall hK0 hle
      induction K0 with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_range_succ, ih, pow_succ]
        have : 1 ≤ 2 ^ k := Nat.one_le_two_pow
        omega
    have hpc : pairCharge l r K0 rec t = rec.w * 2 ^ K0 := by
      unfold pairCharge
      change rec.w * (1 + ∑ h ∈ Finset.range K0, if P h then 2 ^ h else 0) = rec.w * 2 ^ K0
      rw [hsum]
      have : 1 ≤ 2 ^ K0 := Nat.one_le_two_pow
      rw [show 1 + (2 ^ K0 - 1) = 2 ^ K0 by omega]
    have hge : 2 ^ K0 ≤ rec.w * 2 ^ K0 := Nat.le_mul_of_pos_left _ rec.w_pos
    have hgt : 16 * W < rec.w * 2 ^ K0 := lt_of_lt_of_le hK0 hge
    omega
  classical
  let j' := Nat.find hex_false
  have hj'_lt : j' < K0 := (Nat.find_spec hex_false).1
  have hj'_not : ¬ P j' := (Nat.find_spec hex_false).2
  have hj'_prev : ∀ h < j', P h := by
    intro h hh
    by_contra hnot
    exact Nat.find_min hex_false hh ⟨lt_trans hh hj'_lt, hnot⟩
  have hj'_after : ∀ h, j' ≤ h → ¬ P h := fun h hh hPh => hj'_not (hmono j' h hh hPh)
  have hsum : ∑ h ∈ Finset.range K0, (if P h then 2 ^ h else 0) = 2 ^ j' - 1 := by
    have hsub : (Finset.range K0).filter P = Finset.range j' := by
      ext h
      simp only [Finset.mem_filter, Finset.mem_range]
      constructor
      · rintro ⟨_, hPh⟩
        by_contra hge
        exact hj'_after h (Nat.le_of_not_lt hge) hPh
      · intro hh
        exact ⟨lt_trans hh hj'_lt, hj'_prev h hh⟩
    rw [← Finset.sum_filter, hsub]
    clear hsub
    induction j' with
    | zero => simp
    | succ m ihm =>
      rw [Finset.sum_range_succ, ihm, pow_succ]
      have : 1 ≤ 2 ^ m := Nat.one_le_two_pow
      omega
  have hpc : pairCharge l r K0 rec t = rec.w * 2 ^ j' := by
    unfold pairCharge
    change rec.w * (1 + ∑ h ∈ Finset.range K0, if P h then 2 ^ h else 0) = rec.w * 2 ^ j'
    rw [hsum]
    have : 1 ≤ 2 ^ j' := Nat.one_le_two_pow
    rw [show 1 + (2 ^ j' - 1) = 2 ^ j' by omega]
  refine ⟨by rw [hpc]; exact Nat.le_mul_of_pos_right _ (by positivity), ?_⟩
  have hge : ((4 : ℝ) ^ j')⁻¹ * c ≤ |a + t * b| := le_of_not_gt hj'_not
  rw [hpc]
  have hwne : (rec.w : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt rec.w_pos)
  have h2ne : (2 : ℝ) ^ j' ≠ 0 := by positivity
  have hrat : ((rec.w : ℝ) / ((rec.w * 2 ^ j' : ℕ) : ℝ)) ^ 2 = ((4 : ℝ) ^ j')⁻¹ := by
    push_cast
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, mul_comm 2 j', pow_mul]
    field_simp [hwne, h2ne]
  rw [hrat, mul_comm]
  exact hge

/-- Main single-node weighted joining theorem (Section 4):
given vectors `l, r` and incoming pairs `recs` with positive designated magnitudes `c_d > 0`,
there exists a dyadic `t ∈ [1/2, 1)` such that the combined vector `v = l + t • r` has
updated weights `w'` with `∑ w' ≤ 16 * ∑ w` and every pair preserves
`c_d * (w / w')^2 ≤ |v p - v q|` (hence `0 < |v p - v q|`). -/
theorem weighted_join_exists {n : ℕ} (l r : Fin n → ℝ) (recs : List (JoinPair n))
    (hpos : ∀ rec ∈ recs, 0 < pairDesig l r rec) :
    ∃ (t : ℝ) (outRecs : List (JoinPair n)),
      (1 / 2 : ℝ) ≤ t ∧ t < 1 ∧
      totalWeight outRecs ≤ 16 * totalWeight recs ∧
      outRecs.length = recs.length ∧
      (∀ idx (h1 : idx < recs.length) (h2 : idx < outRecs.length),
        let r1 := recs[idx]'h1
        let r2 := outRecs[idx]'h2
        r2.p = r1.p ∧ r2.q = r1.q ∧ r1.w ≤ r2.w ∧
        pairDesig l r r1 * ((r1.w : ℝ) / (r2.w : ℝ)) ^ 2 ≤
          |(l + t • r) r1.p - (l + t • r) r1.q|) := by
  by_cases hW0 : totalWeight recs = 0
  · -- Empty `recs` (since every `rec.w ≥ 1`)
    have hnil : recs = [] := by
      cases recs with
      | nil => rfl
      | cons a tl =>
        exfalso
        simp only [totalWeight, List.map_cons, List.sum_cons] at hW0
        have := a.w_pos
        omega
    subst hnil
    exact ⟨1 / 2, [], le_refl _, by norm_num, by simp [totalWeight], rfl, fun idx h1 _ => by simp at h1⟩
  · have hWpos : 0 < totalWeight recs := Nat.pos_of_ne_zero hW0
    let W := totalWeight recs
    let K0 := Nat.log 2 (16 * W) + 1
    let G := 2 ^ (K0 + 1)
    have hK0 : 16 * W < 2 ^ K0 := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (16 * W)
    have hGpos : 0 < G := by positivity
    -- Sum of `totalCharge` over `j ∈ range G` is `< 16 * G * W`
    have hsum_lt : (∑ j ∈ Finset.range G, totalCharge l r K0 recs (gridPoint G j)) < 16 * G * W := by
      have hcomm : ∀ (ls : List (JoinPair n)),
          (∀ rec ∈ ls, 0 < pairDesig l r rec) →
          (ls ≠ []) →
          (∑ j ∈ Finset.range G, totalCharge l r K0 ls (gridPoint G j)) <
            16 * G * totalWeight ls := by
        intro ls
        induction ls with
        | nil => intro _ hne; exact absurd rfl hne
        | cons a tl ih =>
          intro hall _
          have ha := sum_pairCharge_lt l r K0 a (hall a (List.mem_cons_self ..))
          cases tl with
          | nil =>
            simpa [totalCharge, totalWeight] using ha
          | cons b tl' =>
            have htl := ih (fun x hx => hall x (List.mem_cons_of_mem _ hx)) (List.cons_ne_nil _ _)
            have hsplit : ∀ j, totalCharge l r K0 (a :: b :: tl') (gridPoint G j) =
                pairCharge l r K0 a (gridPoint G j) +
                totalCharge l r K0 (b :: tl') (gridPoint G j) := fun j => by
              simp [totalCharge]
            simp_rw [hsplit, Finset.sum_add_distrib]
            have hWsplit : totalWeight (a :: b :: tl') = a.w + totalWeight (b :: tl') := by
              simp [totalWeight]
            rw [hWsplit, mul_add]
            change ∑ j ∈ Finset.range G, pairCharge l r K0 a (gridPoint G j) < 16 * G * a.w at ha
            exact add_lt_add ha htl
      have hne : recs ≠ [] := by intro h; subst h; simp [totalWeight] at hW0
      exact hcomm recs hpos hne
    -- By pigeonhole, some `jStar < G` has `totalCharge ≤ 16 * W`
    have hex_j : ∃ j ∈ Finset.range G, totalCharge l r K0 recs (gridPoint G j) ≤ 16 * W := by
      by_contra hall
      push Not at hall
      have hge : ∑ _j ∈ Finset.range G, (16 * W + 1) ≤
          ∑ j ∈ Finset.range G, totalCharge l r K0 recs (gridPoint G j) :=
        Finset.sum_le_sum fun j hj => hall j hj
      rw [Finset.sum_const, Finset.card_range, smul_eq_mul] at hge
      have hgt : 16 * G * W < G * (16 * W + 1) := by nlinarith
      omega
    rcases hex_j with ⟨jStar, hjStar_mem, hjStar_le⟩
    have hjStar_lt : jStar < G := Finset.mem_range.mp hjStar_mem
    let t := gridPoint G jStar
    have ht := gridPoint_mem_Ico hGpos hjStar_lt
    -- Build updated pair list
    let mkOut (rec : JoinPair n) : JoinPair n :=
      { p := rec.p
        q := rec.q
        ne := rec.ne
        w := max 1 (pairCharge l r K0 rec t)
        w_pos := le_max_left 1 _
        fromLeft := true }
    -- Actually `pairCharge ≥ rec.w ≥ 1` for every `rec ∈ recs`, so `max 1` equals `pairCharge`
    have hpc_ge : ∀ rec ∈ recs, rec.w ≤ pairCharge l r K0 rec t := by
      intro rec hrec
      have hle_tot : pairCharge l r K0 rec t ≤ totalCharge l r K0 recs t :=
        List.le_sum_of_mem (List.mem_map_of_mem hrec)
      exact (pairCharge_sep_ratio l r K0 W rec (hpos rec hrec) hK0 t (le_trans hle_tot hjStar_le)).1
    let outRecs := recs.map mkOut
    have hout_w : totalWeight outRecs = totalCharge l r K0 recs t := by
      unfold totalWeight totalCharge outRecs
      rw [List.map_map]
      congr 1
      refine List.map_congr_left fun rec hrec => ?_
      dsimp only [Function.comp_apply, mkOut]
      exact max_eq_right (le_trans rec.w_pos (hpc_ge rec hrec))
    refine ⟨t, outRecs, ht.1, ht.2, hout_w ▸ hjStar_le, List.length_map .., ?_⟩
    intro idx h1 h2
    have hget : outRecs[idx]'h2 = mkOut (recs[idx]'h1) := List.getElem_map ..
    have hmem : recs[idx]'h1 ∈ recs := List.getElem_mem h1
    have hle_tot : pairCharge l r K0 (recs[idx]'h1) t ≤ totalCharge l r K0 recs t :=
      List.le_sum_of_mem (List.mem_map_of_mem hmem)
    have hratio := pairCharge_sep_ratio l r K0 W (recs[idx]'h1) (hpos _ hmem) hK0 t
      (le_trans hle_tot hjStar_le)
    have hw_eq : (outRecs[idx]'h2).w = pairCharge l r K0 (recs[idx]'h1) t := by
      rw [hget]; dsimp only [mkOut]
      exact max_eq_right (le_trans (recs[idx]'h1).w_pos hratio.1)
    refine ⟨by rw [hget], by rw [hget], hw_eq ▸ hratio.1, ?_⟩
    rw [hw_eq]
    have hlin : (l + t • r) (recs[idx]'h1).p - (l + t • r) (recs[idx]'h1).q =
        (l (recs[idx]'h1).p - l (recs[idx]'h1).q) +
        t * (r (recs[idx]'h1).p - r (recs[idx]'h1).q) := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [hlin]
    exact hratio.2

/-! ### v1.1.0 Section 4 Sweep-Line Interval Equivalence (`sweepIntervalQ`) -/

/-- Exactness of Section 4 (v1.1.0) root sorting, clipping, and empty-interval discarding:
for any `G ≥ 1`, `a, b, thresh : ℚ` with `0 < thresh`, and any grid index `j < G`,
`j ∈ [lo, hi)` iff `|a + gridPointQ G j * b| < thresh`. -/
theorem sweepIntervalQ_iff {G : ℕ} (hG : 0 < G) (a b thresh : ℚ) (ht : 0 < thresh)
    {j : ℕ} (hj : j < G) :
    let (lo, hi) := sweepIntervalQ G a b thresh
    (lo ≤ j ∧ j < hi) ↔ |a + gridPointQ G j * b| < thresh := by
  dsimp only [sweepIntervalQ]
  have hGp : (0 : ℚ) < (G : ℚ) := by exact_mod_cast hG
  by_cases hb : b = 0
  · simp only [hb, ↓reduceIte, mul_zero, add_zero]
    split_ifs with ha
    · exact ⟨fun _ => ha, fun _ => ⟨Nat.zero_le j, hj⟩⟩
    · exact ⟨fun h => by omega, fun h => absurd h ha⟩
  · simp only [hb, ↓reduceIte]
    let r1 : ℚ := ((-thresh - a) * (2 * (G : ℚ))) / b - (G : ℚ)
    let r2 : ℚ := ((thresh - a) * (2 * (G : ℚ))) / b - (G : ℚ)
    let rMin := min r1 r2
    let rMax := max r1 r2
    let loInt : ℤ := max 0 (Int.floor rMin + 1)
    let hiInt : ℤ := min (G : ℤ) (Int.ceil rMax)
    -- Equivalence on real/rational interval: `|a + t_j b| < thresh ↔ rMin < j ∧ j < rMax`
    have hrat : |a + gridPointQ G j * b| < thresh ↔ rMin < (j : ℚ) ∧ (j : ℚ) < rMax := by
      rw [abs_lt]
      unfold gridPointQ
      have h2G : (0 : ℚ) < 2 * (G : ℚ) := by positivity
      rcases lt_or_gt_of_ne hb with hbneg | hbpos
      · have hr12 : r2 < r1 := by
          dsimp only [r1, r2]
          have hnum : (-thresh - a) * (2 * (G : ℚ)) < (thresh - a) * (2 * (G : ℚ)) := by nlinarith
          have hinv : b⁻¹ < 0 := inv_lt_zero.mpr hbneg
          have hdiv : ((thresh - a) * (2 * (G : ℚ))) / b < ((-thresh - a) * (2 * (G : ℚ))) / b := by
            rw [div_eq_mul_inv, div_eq_mul_inv]
            exact mul_lt_mul_of_neg_right hnum hinv
          linarith
        have hmin : rMin = r2 := min_eq_right (le_of_lt hr12)
        have hmax : rMax = r1 := max_eq_left (le_of_lt hr12)
        rw [hmin, hmax]
        dsimp only [r1, r2]
        constructor
        · rintro ⟨h1, h2⟩
          have h1' : (-thresh - a) * (2 * (G : ℚ)) < ((G + j : ℕ) : ℚ) * b := by
            have := (lt_div_iff₀ h2G).mp (show -thresh - a < ((G + j : ℕ) : ℚ) * b / (2 * (G : ℚ)) by
              rw [div_mul_eq_mul_div] at h1; linarith)
            exact this
          have h2' : ((G + j : ℕ) : ℚ) * b < (thresh - a) * (2 * (G : ℚ)) := by
            have := (div_lt_iff₀ h2G).mp (show ((G + j : ℕ) : ℚ) * b / (2 * (G : ℚ)) < thresh - a by
              rw [div_mul_eq_mul_div] at h2; linarith)
            exact this
          have hlt1 : ((thresh - a) * (2 * (G : ℚ))) / b < ((G + j : ℕ) : ℚ) :=
            (div_lt_iff_of_neg hbneg).mpr (by linarith)
          have hlt2 : ((G + j : ℕ) : ℚ) < ((-thresh - a) * (2 * (G : ℚ))) / b :=
            (lt_div_iff_of_neg hbneg).mpr (by linarith)
          push_cast at hlt1 hlt2
          constructor <;> linarith
        · rintro ⟨h1, h2⟩
          have hlt1 : ((thresh - a) * (2 * (G : ℚ))) / b < ((G + j : ℕ) : ℚ) := by push_cast; linarith
          have hlt2 : ((G + j : ℕ) : ℚ) < ((-thresh - a) * (2 * (G : ℚ))) / b := by push_cast; linarith
          have hm1 : ((G + j : ℕ) : ℚ) * b < (thresh - a) * (2 * (G : ℚ)) :=
            (div_lt_iff_of_neg hbneg).mp hlt1
          have hm2 : (-thresh - a) * (2 * (G : ℚ)) < ((G + j : ℕ) : ℚ) * b :=
            (lt_div_iff_of_neg hbneg).mp hlt2
          rw [div_mul_eq_mul_div]
          have hd1 := (lt_div_iff₀ h2G).mpr hm2
          have hd2 := (div_lt_iff₀ h2G).mpr hm1
          constructor <;> linarith
      · have hr12 : r1 < r2 := by
          dsimp only [r1, r2]
          have hnum : (-thresh - a) * (2 * (G : ℚ)) < (thresh - a) * (2 * (G : ℚ)) := by nlinarith
          have hdiv : ((-thresh - a) * (2 * (G : ℚ))) / b < ((thresh - a) * (2 * (G : ℚ))) / b :=
            div_lt_div_of_pos_right hnum hbpos
          linarith
        have hmin : rMin = r1 := min_eq_left (le_of_lt hr12)
        have hmax : rMax = r2 := max_eq_right (le_of_lt hr12)
        rw [hmin, hmax]
        dsimp only [r1, r2]
        constructor
        · rintro ⟨h1, h2⟩
          have h1' : (-thresh - a) * (2 * (G : ℚ)) < ((G + j : ℕ) : ℚ) * b :=
            (lt_div_iff₀ h2G).mp (by rw [div_mul_eq_mul_div] at h1; linarith)
          have h2' : ((G + j : ℕ) : ℚ) * b < (thresh - a) * (2 * (G : ℚ)) :=
            (div_lt_iff₀ h2G).mp (by rw [div_mul_eq_mul_div] at h2; linarith)
          have hlt1 : ((-thresh - a) * (2 * (G : ℚ))) / b < ((G + j : ℕ) : ℚ) :=
            (div_lt_iff₀ hbpos).mpr h1'
          have hlt2 : ((G + j : ℕ) : ℚ) < ((thresh - a) * (2 * (G : ℚ))) / b :=
            (lt_div_iff₀ hbpos).mpr h2'
          push_cast at hlt1 hlt2
          constructor <;> linarith
        · rintro ⟨h1, h2⟩
          have hlt1 : ((-thresh - a) * (2 * (G : ℚ))) / b < ((G + j : ℕ) : ℚ) := by push_cast; linarith
          have hlt2 : ((G + j : ℕ) : ℚ) < ((thresh - a) * (2 * (G : ℚ))) / b := by push_cast; linarith
          have hm1 : (-thresh - a) * (2 * (G : ℚ)) < ((G + j : ℕ) : ℚ) * b :=
            (div_lt_iff₀ hbpos).mp hlt1
          have hm2 : ((G + j : ℕ) : ℚ) * b < (thresh - a) * (2 * (G : ℚ)) :=
            (lt_div_iff₀ hbpos).mp hlt2
          rw [div_mul_eq_mul_div]
          have hd1 := (lt_div_iff₀ h2G).mpr hm1
          have hd2 := (div_lt_iff₀ h2G).mpr hm2
          constructor <;> linarith
    -- Integer clipping equivalence for `0 ≤ j < G`:
    have hint : (loInt ≤ (j : ℤ) ∧ (j : ℤ) < hiInt) ↔ rMin < (j : ℚ) ∧ (j : ℚ) < rMax := by
      have hjG : (j : ℤ) < (G : ℤ) := by exact_mod_cast hj
      have hj0 : (0 : ℤ) ≤ (j : ℤ) := Int.natCast_nonneg j
      dsimp only [loInt, hiInt]
      rw [max_le_iff, lt_min_iff]
      simp only [hj0, true_and, hjG]
      constructor
      · rintro ⟨hlo, hhi⟩
        refine ⟨?_, ?_⟩
        · have h1 : Int.floor rMin < (j : ℤ) := by omega
          exact (Int.floor_lt).mp h1
        · exact Int.lt_ceil.mp hhi
      · rintro ⟨h1, h2⟩
        refine ⟨?_, Int.lt_ceil.mpr h2⟩
        have hfl : Int.floor rMin < (j : ℤ) := Int.floor_lt.mpr h1
        omega
    rw [hrat, ← hint]
    have hlo_nn : 0 ≤ loInt := le_max_left 0 _
    split_ifs with hlt
    · have hhi_nn : 0 ≤ hiInt := le_of_lt (lt_of_le_of_lt hlo_nn hlt)
      change loInt.toNat ≤ j ∧ j < hiInt.toNat ↔ loInt ≤ (j : ℤ) ∧ (j : ℤ) < hiInt
      omega
    · constructor
      · intro h; omega
      · rintro ⟨h1, h2⟩; exact absurd (lt_of_le_of_lt h1 h2) hlt

/-! ### Proposition 8 (`prop:sep`): Balanced Binary Tree Coordinate Separation -/

/-- Tree-level representation: a list of nodes, each carrying a vector `v : Fin n → ℝ`,
a list of `JoinPair`s, and a witness that `v = ∑_i β_i leaf_i` with `β_i ∈ [0, 1]` and
disjoint support across nodes so summing all node norms stays `≤ η`. -/
private structure TreeNode (n m : ℕ) (K : Polytope n m) (z : Fin n → ℝ) where
  vec : Fin n → ℝ
  recs : List (JoinPair n)
  norm_budget : ℝ
  norm_le : metricNorm K z vec ≤ norm_budget
  desig_pos : ∀ rec ∈ recs, 0 < |vec rec.p - vec rec.q|
  ratio_inv : ∀ rec ∈ recs,
    eta / (32 * (n : ℝ) * (outerB m) ^ 2) / ((rec.w : ℝ) ^ 2) ≤ |vec rec.p - vec rec.q|

/-- Pairwise join of two `TreeNode`s using `weighted_join_exists`. -/
private lemma join_two_nodes {n m : ℕ} {K : Polytope n m} {z : Fin n → ℝ}
    (L R : TreeNode n m K z) :
    ∃ N : TreeNode n m K z,
      N.norm_budget = L.norm_budget + R.norm_budget ∧
      totalWeight N.recs ≤ 16 * (totalWeight L.recs + totalWeight R.recs) ∧
      (∀ p q : Fin n,
        ((∃ rec ∈ L.recs, rec.p = p ∧ rec.q = q) ∨ (∃ rec ∈ R.recs, rec.p = p ∧ rec.q = q)) →
        ∃ rec ∈ N.recs, rec.p = p ∧ rec.q = q) := by
  let taggedL : List (JoinPair n) := L.recs.map fun rec => { rec with fromLeft := true }
  let taggedR : List (JoinPair n) := R.recs.map fun rec => { rec with fromLeft := false }
  let combined := taggedL ++ taggedR
  have hpos : ∀ rec ∈ combined, 0 < pairDesig L.vec R.vec rec := by
    intro rec hrec
    rcases List.mem_append.mp hrec with hL | hR
    · rcases List.mem_map.mp hL with ⟨orig, horig, rfl⟩
      simpa [pairDesig] using L.desig_pos orig horig
    · rcases List.mem_map.mp hR with ⟨orig, horig, rfl⟩
      simpa [pairDesig] using R.desig_pos orig horig
  rcases weighted_join_exists L.vec R.vec combined hpos with
    ⟨t, outRecs, ht0, ht1, hWle, hlen, hspec⟩
  let v := L.vec + t • R.vec
  have hnorm : metricNorm K z v ≤ L.norm_budget + R.norm_budget := by
    calc
      metricNorm K z (L.vec + t • R.vec)
        ≤ metricNorm K z L.vec + metricNorm K z (t • R.vec) := metricNorm_add_le K z _ _
      _ = metricNorm K z L.vec + |t| * metricNorm K z R.vec := by rw [metricNorm_smul]
      _ ≤ L.norm_budget + 1 * R.norm_budget := by
          apply add_le_add L.norm_le
          have htabs : |t| ≤ 1 := by rw [abs_of_nonneg (by linarith)]; exact le_of_lt ht1
          exact mul_le_mul htabs R.norm_le (Real.sqrt_nonneg _) (by norm_num)
      _ = L.norm_budget + R.norm_budget := by ring
  have hWcomb : totalWeight combined = totalWeight L.recs + totalWeight R.recs := by
    simp only [totalWeight, combined, taggedL, taggedR, List.map_append, List.sum_append,
      List.map_map]
    rfl
  have hinv_out : ∀ rec' ∈ outRecs,
      0 < |v rec'.p - v rec'.q| ∧
      eta / (32 * (n : ℝ) * (outerB m) ^ 2) / ((rec'.w : ℝ) ^ 2) ≤ |v rec'.p - v rec'.q| := by
    intro rec' hrec'
    rcases List.mem_iff_getElem.mp hrec' with ⟨idx, h2, rfl⟩
    have h1 : idx < combined.length := hlen ▸ h2
    rcases hspec idx h1 h2 with ⟨hp, hq, hwle, hratio⟩
    have hmem_comb : combined[idx]'h1 ∈ combined := List.getElem_mem h1
    have hbase : eta / (32 * (n : ℝ) * (outerB m) ^ 2) / (((combined[idx]'h1).w : ℝ) ^ 2) ≤
        pairDesig L.vec R.vec (combined[idx]'h1) := by
      rcases List.mem_append.mp hmem_comb with hL | hR
      · rcases List.mem_map.mp hL with ⟨orig, horig, heq⟩
        rw [← heq]
        simpa [pairDesig] using L.ratio_inv orig horig
      · rcases List.mem_map.mp hR with ⟨orig, horig, heq⟩
        rw [← heq]
        simpa [pairDesig] using R.ratio_inv orig horig
    have hdesig_pos : 0 < pairDesig L.vec R.vec (combined[idx]'h1) := hpos _ hmem_comb
    have hw_pos : (0 : ℝ) < ((combined[idx]'h1).w : ℝ) := by
      exact_mod_cast (combined[idx]'h1).w_pos
    have hw'_pos : (0 : ℝ) < ((outRecs[idx]'h2).w : ℝ) := by
      exact_mod_cast (outRecs[idx]'h2).w_pos
    rw [hp, hq]
    have hpos_v : 0 < |v (combined[idx]'h1).p - v (combined[idx]'h1).q| := by
      have : 0 < pairDesig L.vec R.vec (combined[idx]'h1) *
          (((combined[idx]'h1).w : ℝ) / ((outRecs[idx]'h2).w : ℝ)) ^ 2 := by positivity
      exact lt_of_lt_of_le this hratio
    refine ⟨hpos_v, ?_⟩
    have hmul := mul_le_mul_of_nonneg_right hbase (sq_nonneg (((combined[idx]'h1).w : ℝ) / ((outRecs[idx]'h2).w : ℝ)))
    have hsimp : eta / (32 * (n : ℝ) * (outerB m) ^ 2) / (((combined[idx]'h1).w : ℝ) ^ 2) *
        (((combined[idx]'h1).w : ℝ) / ((outRecs[idx]'h2).w : ℝ)) ^ 2 =
        eta / (32 * (n : ℝ) * (outerB m) ^ 2) / (((outRecs[idx]'h2).w : ℝ) ^ 2) := by
      field_simp [ne_of_gt hw_pos, ne_of_gt hw'_pos]
    rw [hsimp] at hmul
    exact le_trans hmul hratio
  refine ⟨⟨v, outRecs, L.norm_budget + R.norm_budget, hnorm,
    fun rec' h => (hinv_out rec' h).1, fun rec' h => (hinv_out rec' h).2⟩,
    rfl, hWcomb ▸ hWle, ?_⟩
  intro p q hpair
  have hmem_comb : ∃ rec ∈ combined, rec.p = p ∧ rec.q = q := by
    rcases hpair with ⟨orig, horig, hp, hq⟩ | ⟨orig, horig, hp, hq⟩
    · exact ⟨{ orig with fromLeft := true },
        List.mem_append_left _ (List.mem_map_of_mem horig), hp, hq⟩
    · exact ⟨{ orig with fromLeft := false },
        List.mem_append_right _ (List.mem_map_of_mem horig), hp, hq⟩
  rcases hmem_comb with ⟨rec, hrec, hp, hq⟩
  rcases List.mem_iff_getElem.mp hrec with ⟨idx, h1, rfl⟩
  have h2 : idx < outRecs.length := hlen.symm ▸ h1
  rcases hspec idx h1 h2 with ⟨hp', hq', _, _⟩
  exact ⟨outRecs[idx]'h2, List.getElem_mem h2, hp'.trans hp, hq'.trans hq⟩

/-- Reduce one layer of `TreeNode`s pairwise, halving `length` (rounded up) while multiplying
total weight by at most `16` and preserving the sum of `norm_budget`s and all tracked pairs. -/
private lemma reduce_one_layer {n m : ℕ} {K : Polytope n m} {z : Fin n → ℝ}
    (layer : List (TreeNode n m K z)) :
    ∃ next : List (TreeNode n m K z),
      next.length = (layer.length + 1) / 2 ∧
      (next.map TreeNode.norm_budget).sum = (layer.map TreeNode.norm_budget).sum ∧
      (next.map (fun nd => totalWeight nd.recs)).sum ≤
        16 * (layer.map (fun nd => totalWeight nd.recs)).sum ∧
      (∀ p q : Fin n, (∃ nd ∈ layer, ∃ rec ∈ nd.recs, rec.p = p ∧ rec.q = q) →
        ∃ nd ∈ next, ∃ rec ∈ nd.recs, rec.p = p ∧ rec.q = q) := by
  match layer with
  | [] =>
    exact ⟨[], by simp, rfl, by simp, fun _ _ ⟨_, h, _⟩ => by simp at h⟩
  | [a] =>
    refine ⟨[a], by simp, rfl, ?_, fun _ _ h => h⟩
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    omega
  | a :: b :: rest =>
    rcases join_two_nodes a b with ⟨ab, hbud, hW, hcov⟩
    rcases reduce_one_layer rest with ⟨nextRest, hlen, hbudRest, hWRest, hcovRest⟩
    refine ⟨ab :: nextRest, ?_, ?_, ?_, ?_⟩
    · simp only [List.length_cons, hlen]; omega
    · simp only [List.map_cons, List.sum_cons, hbud, hbudRest]; ring
    · simp only [List.map_cons, List.sum_cons] at hWRest ⊢
      omega
    · intro p q ⟨nd, hnd, rec, hrec, hp, hq⟩
      rcases List.mem_cons.mp hnd with rfl | hnd'
      · rcases hcov p q (Or.inl ⟨rec, hrec, hp, hq⟩) with ⟨rec', hrec', hp', hq'⟩
        exact ⟨ab, List.mem_cons_self .., rec', hrec', hp', hq'⟩
      · rcases List.mem_cons.mp hnd' with rfl | hnd''
        · rcases hcov p q (Or.inr ⟨rec, hrec, hp, hq⟩) with ⟨rec', hrec', hp', hq'⟩
          exact ⟨ab, List.mem_cons_self .., rec', hrec', hp', hq'⟩
        · rcases hcovRest p q ⟨nd, hnd'', rec, hrec, hp, hq⟩ with ⟨nd', hnd', rec', hrec', hp', hq'⟩
          exact ⟨nd', List.mem_cons_of_mem _ hnd', rec', hrec', hp', hq'⟩
termination_by layer.length

/-- Repeatedly reduce `d` layers: if `layer.length ≤ 2^d` and `layer ≠ []`, we reach a single root
node whose total weight is at most `16^d` times the initial total weight! -/
private lemma reduce_tree_levels {n m : ℕ} {K : Polytope n m} {z : Fin n → ℝ} :
    ∀ (d : ℕ) (layer : List (TreeNode n m K z)),
      layer ≠ [] → layer.length ≤ 2 ^ d →
      ∃ root : TreeNode n m K z,
        root.norm_budget = (layer.map TreeNode.norm_budget).sum ∧
        totalWeight root.recs ≤ 16 ^ d * (layer.map (fun nd => totalWeight nd.recs)).sum ∧
        (∀ p q : Fin n, (∃ nd ∈ layer, ∃ rec ∈ nd.recs, rec.p = p ∧ rec.q = q) →
          ∃ rec ∈ root.recs, rec.p = p ∧ rec.q = q) := by
  intro d
  induction d with
  | zero =>
    intro layer hne hlen
    cases layer with
    | nil => exact absurd rfl hne
    | cons a tl =>
      cases tl with
      | nil =>
        refine ⟨a, by simp, by simp, ?_⟩
        intro p q ⟨nd, hnd, hrec⟩
        simp only [List.mem_singleton] at hnd
        exact hnd ▸ hrec
      | cons _ _ =>
        simp at hlen
  | succ d ih =>
    intro layer hne hlen
    rcases reduce_one_layer layer with ⟨next, hnextLen, hbud, hW, hcov⟩
    have hnextNe : next ≠ [] := by
      intro hnil
      rw [hnil, List.length_nil] at hnextLen
      have hpos : 0 < layer.length := List.length_pos_of_ne_nil hne
      omega
    have hnextLe : next.length ≤ 2 ^ d := by
      rw [pow_succ] at hlen
      rw [hnextLen]
      omega
    rcases ih next hnextNe hnextLe with ⟨root, hrootBud, hrootW, hrootCov⟩
    refine ⟨root, hrootBud.trans hbud, ?_, fun p q h => hrootCov p q (hcov p q h)⟩
    calc
      totalWeight root.recs
        ≤ 16 ^ d * (next.map (fun nd => totalWeight nd.recs)).sum := hrootW
      _ ≤ 16 ^ d * (16 * (layer.map (fun nd => totalWeight nd.recs)).sum) :=
          Nat.mul_le_mul_left _ hW
      _ = 16 ^ (d + 1) * (layer.map (fun nd => totalWeight nd.recs)).sum := by
          rw [pow_succ]; ring

private lemma totalWeight_map_const_one {α : Type} {n : ℕ} (l : List α) (f : α → JoinPair n)
    (hf : ∀ x ∈ l, (f x).w = 1) :
    totalWeight (l.map f) = l.length := by
  induction l with
  | nil => simp [totalWeight]
  | cons a tl ih =>
    have ha := hf a (List.mem_cons_self ..)
    have htl := ih (fun x hx => hf x (List.mem_cons_of_mem _ hx))
    simp only [totalWeight, List.map_cons, List.sum_cons, List.length_cons] at htl ⊢
    omega

private lemma sum_filter_owner_length {α : Type} {n : ℕ} (owner : α → Fin n) (ls : List α) :
    ∑ i : Fin n, (ls.filter (fun pr => decide (owner pr = i))).length = ls.length := by
  induction ls with
  | nil => simp
  | cons a tl ih =>
    simp only [List.filter_cons, List.length_cons]
    have heq : ∀ i : Fin n,
        (if (decide (owner a = i)) = true then a :: tl.filter (fun pr => decide (owner pr = i))
         else tl.filter (fun pr => decide (owner pr = i))).length =
        (if owner a = i then 1 else 0) + (tl.filter (fun pr => decide (owner pr = i))).length := by
      intro i; by_cases h : owner a = i <;> simp [h, Nat.add_comm]
    simp_rw [heq]
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq]
    simp only [Finset.mem_univ, ↓reduceIte, ih]
    omega

private lemma ordered_finPairs_length_le (k : ℕ) :
    ((List.finRange k).flatMap fun r₁ =>
      ((List.finRange k).filter (fun r₂ => decide (r₁.val < r₂.val))).map (fun r₂ => (r₁, r₂))).length ≤
      k * k := by
  have h1 : ((List.finRange k).flatMap fun r₁ =>
      ((List.finRange k).filter (fun r₂ => decide (r₁.val < r₂.val))).map (fun r₂ => (r₁, r₂))).length =
      ((List.finRange k).map fun r₁ =>
        ((List.finRange k).filter (fun r₂ => decide (r₁.val < r₂.val))).length).sum := by
    simp only [List.length_flatMap, List.length_map]
  rw [h1]
  have hle_each : ∀ r₁ ∈ List.finRange k,
      ((List.finRange k).filter (fun r₂ => decide (r₁.val < r₂.val))).length ≤ k := fun _ _ =>
    (List.length_filter_le _ _).trans (by simp)
  have hsum_le : ∀ (ls : List (Fin k)),
      (∀ x ∈ ls, ((List.finRange k).filter (fun r₂ => decide (x.val < r₂.val))).length ≤ k) →
      (ls.map fun r₁ => ((List.finRange k).filter (fun r₂ => decide (r₁.val < r₂.val))).length).sum ≤
        ls.length * k := by
    intro ls hls
    induction ls with
    | nil => simp
    | cons a tl ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
      have ha := hls a (List.mem_cons_self ..)
      have htl := ih (fun x hx => hls x (List.mem_cons_of_mem _ hx))
      omega
  simpa using hsum_le (List.finRange k) hle_each

/-- Helper for Proposition 8: build the `n`-leaf initial layer of `TreeNode`s and prove its
length, norm budget, total weight `≤ n^2`, and coverage of all ordered pairs `a < b`. -/
private lemma build_init_layer {n m k : ℕ} (hn : 2 ≤ n) {K : Polytope n m} {z : Fin n → ℝ}
    (hz : IsCertifiedCenter K z) (rep : Fin k → Fin n) (hrep_inj : Function.Injective rep)
    (hnomerge : ∀ r₁ r₂ : Fin k, r₁ ≠ r₂ →
      1 / (16 * (outerB m) ^ 2) ≤
        invMetricSq K z ((Pi.single (rep r₁) (1 : ℝ) : Fin n → ℝ) - Pi.single (rep r₂) (1 : ℝ))) :
    ∃ initLayer : List (TreeNode n m K z),
      initLayer.length = n ∧
      initLayer ≠ [] ∧
      (initLayer.map TreeNode.norm_budget).sum = eta ∧
      (initLayer.map (fun nd => totalWeight nd.recs)).sum ≤ n ^ 2 ∧
      (∀ a b : Fin k, a.val < b.val →
        ∃ nd ∈ initLayer, ∃ rec ∈ nd.recs, rec.p = rep a ∧ rec.q = rep b) := by
  have hm_pos : 1 ≤ m := by have := K.cube_ge; omega
  have hBpos : 0 < outerB m := by unfold outerB; positivity
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have heta_pos : 0 < eta := by unfold eta; norm_num
  have hHu := metricH_isUnit_det hz.1
  let leafVec (i : Fin n) : Fin n → ℝ :=
    (eta / (n : ℝ)) • (metricH K z)⁻¹.mulVec (Pi.single i (1 : ℝ))
  have hleaf_norm : ∀ i : Fin n, metricNorm K z (leafVec i) ≤ eta / (n : ℝ) := by
    intro i
    have hsq : metricSq K z ((metricH K z)⁻¹.mulVec (Pi.single i (1 : ℝ))) =
        invMetricSq K z (Pi.single i (1 : ℝ)) := by
      unfold metricSq invMetricSq
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hHu, Matrix.one_mulVec, dotProduct_comm]
    have hle_half : invMetricSq K z (Pi.single i (1 : ℝ)) ≤ 1 / 2 := by
      have := metricH_inv_le_half_I hz.1 (Pi.single i (1 : ℝ))
      simpa [Pi.single_apply] using this
    rw [metricNorm_smul, abs_of_pos (div_pos heta_pos hn_pos)]
    have hnorm_le1 : metricNorm K z ((metricH K z)⁻¹.mulVec (Pi.single i (1 : ℝ))) ≤ 1 := by
      unfold metricNorm
      rw [hsq]
      exact Real.sqrt_le_one.mpr (by linarith)
    nlinarith [div_pos heta_pos hn_pos]
  let allPairs : List (Fin k × Fin k) :=
    (List.finRange k).flatMap fun r₁ =>
      ((List.finRange k).filter (fun r₂ => decide (r₁.val < r₂.val))).map (fun r₂ => (r₁, r₂))
  have hpair_leaf : ∀ r₁ r₂ : Fin k, r₁ ≠ r₂ →
      ∃ i : Fin n, (i = rep r₁ ∨ i = rep r₂) ∧
        eta / (32 * (n : ℝ) * (outerB m) ^ 2) ≤ |leafVec i (rep r₁) - leafVec i (rep r₂)| := by
    intro r₁ r₂ hne
    let d : Fin n → ℝ := (Pi.single (rep r₁) (1 : ℝ) : Fin n → ℝ) - Pi.single (rep r₂) (1 : ℝ)
    have hdot_eq : ∀ i : Fin n, dotProduct d (leafVec i) = leafVec i (rep r₁) - leafVec i (rep r₂) := by
      intro i
      simp [d, dotProduct, Pi.single_apply, sub_mul, Finset.sum_sub_distrib]
    have hdiff_leaf : dotProduct d (leafVec (rep r₁) - leafVec (rep r₂)) =
        (eta / (n : ℝ)) * invMetricSq K z d := by
      unfold invMetricSq leafVec
      rw [← smul_sub, ← Matrix.mulVec_sub, dotProduct_smul, smul_eq_mul]
    have hsum_ge : eta / (16 * (n : ℝ) * (outerB m) ^ 2) ≤
        |leafVec (rep r₁) (rep r₁) - leafVec (rep r₁) (rep r₂)| +
        |leafVec (rep r₂) (rep r₁) - leafVec (rep r₂) (rep r₂)| := by
      have htri : |dotProduct d (leafVec (rep r₁) - leafVec (rep r₂))| ≤
          |dotProduct d (leafVec (rep r₁))| + |dotProduct d (leafVec (rep r₂))| := by
        rw [dotProduct_sub]; exact abs_sub _ _
      rw [hdiff_leaf, hdot_eq, hdot_eq,
        abs_of_nonneg (mul_nonneg (by positivity) (invMetricSq_nonneg hz.1 d))] at htri
      have hnm := hnomerge r₁ r₂ hne
      have hmul := mul_le_mul_of_nonneg_left hnm (le_of_lt (div_pos heta_pos hn_pos))
      have hsimp : eta / (n : ℝ) * (1 / (16 * (outerB m) ^ 2)) =
          eta / (16 * (n : ℝ) * (outerB m) ^ 2) := by ring
      rw [hsimp] at hmul
      exact le_trans hmul htri
    have hhalf : eta / (16 * (n : ℝ) * (outerB m) ^ 2) =
        2 * (eta / (32 * (n : ℝ) * (outerB m) ^ 2)) := by ring
    by_cases hcmp : |leafVec (rep r₂) (rep r₁) - leafVec (rep r₂) (rep r₂)| ≤
        |leafVec (rep r₁) (rep r₁) - leafVec (rep r₁) (rep r₂)|
    · exact ⟨rep r₁, Or.inl rfl, by linarith⟩
    · exact ⟨rep r₂, Or.inr rfl, by linarith⟩
  let owner (pr : Fin k × Fin k) : Fin n :=
    if |leafVec (rep pr.2) (rep pr.1) - leafVec (rep pr.2) (rep pr.2)| ≤
       |leafVec (rep pr.1) (rep pr.1) - leafVec (rep pr.1) (rep pr.2)| then
      rep pr.1
    else rep pr.2
  have howner_ge : ∀ pr ∈ allPairs,
      eta / (32 * (n : ℝ) * (outerB m) ^ 2) ≤
        |leafVec (owner pr) (rep pr.1) - leafVec (owner pr) (rep pr.2)| := by
    intro pr hpr
    have hlt : pr.1.val < pr.2.val := by
      simp only [allPairs, List.mem_flatMap, List.mem_map, List.mem_filter,
        List.mem_finRange, true_and, decide_eq_true_eq] at hpr
      rcases hpr with ⟨r₁, r₂, hlt, heq⟩
      cases heq; exact hlt
    have hne : pr.1 ≠ pr.2 := fun h => by have := congrArg Fin.val h; omega
    rcases hpair_leaf pr.1 pr.2 hne with ⟨i, hi | hi, hge⟩
    · dsimp only [owner]
      split_ifs with hcmp
      · exact hi ▸ hge
      · linarith [hi ▸ hge]
    · dsimp only [owner]
      split_ifs with hcmp
      · exact le_trans (hi ▸ hge) hcmp
      · exact hi ▸ hge
  -- Existentially construct each leaf node cleanly so `whnf` never unfolds `mkLeaf`
  have hleaf_exists : ∀ i : Fin n, ∃ nd : TreeNode n m K z,
      nd.norm_budget = eta / (n : ℝ) ∧
      totalWeight nd.recs = (allPairs.filter (fun pr => decide (owner pr = i))).length ∧
      (∀ a b : Fin k, a.val < b.val → owner (a, b) = i →
        ∃ rec ∈ nd.recs, rec.p = rep a ∧ rec.q = rep b) := by
    intro i
    let myPairs := allPairs.filter (fun pr => decide (owner pr = i))
    let mkRec (x : {pr // pr ∈ myPairs}) : JoinPair n :=
      have hmem : x.1 ∈ allPairs := (List.mem_filter.mp x.2).1
      have hlt : x.1.1.val < x.1.2.val := by
        simp only [allPairs, List.mem_flatMap, List.mem_map, List.mem_filter,
          List.mem_finRange, true_and, decide_eq_true_eq] at hmem
        rcases hmem with ⟨r₁, r₂, hlt, heq⟩; rw [← heq]; exact hlt
      { p := rep x.1.1
        q := rep x.1.2
        ne := fun h => by have := congrArg Fin.val (hrep_inj h); omega
        w := 1
        w_pos := le_refl 1
        fromLeft := true }
    let myRecs : List (JoinPair n) := myPairs.attach.map mkRec
    let hnd : TreeNode n m K z :=
      { vec := leafVec i
        recs := myRecs
        norm_budget := eta / (n : ℝ)
        norm_le := hleaf_norm i
        desig_pos := fun rec hrec => by
          rcases List.mem_map.mp hrec with ⟨⟨pr, hpr⟩, _, rfl⟩
          have hmem : pr ∈ allPairs := (List.mem_filter.mp hpr).1
          have hown : owner pr = i := of_decide_eq_true (List.mem_filter.mp hpr).2
          have hge := howner_ge pr hmem
          rw [hown] at hge
          have hpos' : 0 < eta / (32 * (n : ℝ) * (outerB m) ^ 2) := by positivity
          exact lt_of_lt_of_le hpos' hge
        ratio_inv := fun rec hrec => by
          rcases List.mem_map.mp hrec with ⟨⟨pr, hpr⟩, _, rfl⟩
          have hmem : pr ∈ allPairs := (List.mem_filter.mp hpr).1
          have hown : owner pr = i := of_decide_eq_true (List.mem_filter.mp hpr).2
          have hge := howner_ge pr hmem
          rw [hown] at hge
          simpa [mkRec] using hge }
    refine ⟨hnd, rfl, ?_, ?_⟩
    · change totalWeight (myPairs.attach.map mkRec) = myPairs.length
      rw [totalWeight_map_const_one myPairs.attach mkRec (fun _ _ => rfl), List.length_attach]
    · intro a b hab hown
      have hmem_all : (a, b) ∈ allPairs := by
        simp only [allPairs, List.mem_flatMap, List.mem_map, List.mem_filter,
          List.mem_finRange, true_and, decide_eq_true_eq]
        exact ⟨a, b, hab, rfl⟩
      have hf : (a, b) ∈ myPairs := List.mem_filter.mpr ⟨hmem_all, decide_eq_true hown⟩
      exact ⟨mkRec ⟨(a, b), hf⟩, List.mem_map.mpr ⟨⟨(a, b), hf⟩, List.mem_attach _ _, rfl⟩, rfl, rfl⟩
  classical
  let mkLeaf (i : Fin n) : TreeNode n m K z := Classical.choose (hleaf_exists i)
  have hmkLeaf_bud : ∀ i : Fin n, (mkLeaf i).norm_budget = eta / (n : ℝ) :=
    fun i => (Classical.choose_spec (hleaf_exists i)).1
  have hmkLeaf_w : ∀ i : Fin n, totalWeight (mkLeaf i).recs =
      (allPairs.filter (fun pr => decide (owner pr = i))).length :=
    fun i => (Classical.choose_spec (hleaf_exists i)).2.1
  have hmkLeaf_cov : ∀ i : Fin n, ∀ a b : Fin k, a.val < b.val → owner (a, b) = i →
      ∃ rec ∈ (mkLeaf i).recs, rec.p = rep a ∧ rec.q = rep b :=
    fun i => (Classical.choose_spec (hleaf_exists i)).2.2
  let initLayer : List (TreeNode n m K z) := (List.finRange n).map mkLeaf
  have hinit_len : initLayer.length = n := by simp [initLayer]
  have hinit_ne : initLayer ≠ [] := by
    intro h
    have := congrArg List.length h
    rw [hinit_len] at this
    simp at this
    omega
  have hinit_bud : (initLayer.map TreeNode.norm_budget).sum = eta := by
    simp only [initLayer, List.map_map]
    have heq : (List.finRange n).map (TreeNode.norm_budget ∘ mkLeaf) = List.replicate n (eta / (n : ℝ)) := by
      apply List.ext_getElem (by simp)
      intro i hi1 hi2
      simp only [List.getElem_map, Function.comp_apply, List.getElem_replicate]
      exact hmkLeaf_bud _
    rw [heq, List.sum_replicate, nsmul_eq_mul]
    field_simp [ne_of_gt hn_pos]
  have hinit_W : (initLayer.map (fun nd => totalWeight nd.recs)).sum ≤ n ^ 2 := by
    have hsum_eq : (initLayer.map (fun nd => totalWeight nd.recs)).sum = allPairs.length := by
      simp only [initLayer, List.map_map]
      have h1 : ((List.finRange n).map (fun i => totalWeight (mkLeaf i).recs)).sum =
          ∑ i : Fin n, (allPairs.filter (fun pr => decide (owner pr = i))).length := by
        rw [← Fin.sum_univ_def]
        exact congrArg List.sum (List.map_congr_left fun i _ => hmkLeaf_w i)
      change ((List.finRange n).map (fun i => totalWeight (mkLeaf i).recs)).sum = allPairs.length
      rw [h1]
      exact sum_filter_owner_length owner allPairs
    rw [hsum_eq]
    have hk_le_n : k ≤ n := by
      have := Fintype.card_le_of_injective rep hrep_inj
      simpa using this
    calc allPairs.length ≤ k * k := ordered_finPairs_length_le k
      _ ≤ n * n := Nat.mul_le_mul hk_le_n hk_le_n
      _ = n ^ 2 := (sq n).symm
  refine ⟨initLayer, hinit_len, hinit_ne, hinit_bud, hinit_W, ?_⟩
  intro a b hab
  exact ⟨mkLeaf (owner (a, b)), List.mem_map_of_mem (List.mem_finRange _),
    hmkLeaf_cov (owner (a, b)) a b hab rfl⟩

/-- Proposition 8 (`prop:sep`): Deterministic coordinate separation via the weighted binary tree.
Given a certified center `z` on `K` (`n ≥ 2`) and `k ≥ 2` distinct representatives none of whose
pairs satisfy the merge test `(6)`, there exists `x ∈ int(K)` satisfying
`‖x - z‖_{H(z)} ≤ η` and `|x_p - x_q| ≥ δ(n, m)` for all distinct representatives `p, q`. -/
theorem prop_sep {n m k : ℕ} (hn : 2 ≤ n) {K : Polytope n m} {z : Fin n → ℝ}
    (hz : IsCertifiedCenter K z) (rep : Fin k → Fin n) (hrep_inj : Function.Injective rep)
    (hnomerge : ∀ r₁ r₂ : Fin k, r₁ ≠ r₂ →
      1 / (16 * (outerB m) ^ 2) ≤
        invMetricSq K z ((Pi.single (rep r₁) (1 : ℝ) : Fin n → ℝ) - Pi.single (rep r₂) (1 : ℝ))) :
    ∃ x : Fin n → ℝ,
      InIntPolytope K x ∧
      metricNorm K z (x - z) ≤ eta ∧
      ∀ r₁ r₂ : Fin k, r₁ ≠ r₂ → sepDelta n m ≤ |x (rep r₁) - x (rep r₂)| := by
  have hm_pos : 1 ≤ m := by have := K.cube_ge; omega
  have hBpos : 0 < outerB m := by unfold outerB; positivity
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have heta_pos : 0 < eta := by unfold eta; norm_num
  rcases build_init_layer hn hz rep hrep_inj hnomerge with
    ⟨initLayer, hinit_len, hinit_ne, hinit_bud, hinit_W, hinit_cov⟩
  -- Reduce the `⌈log_2 n⌉` levels of the binary tree
  let d := Nat.clog 2 n
  have hlen_le : initLayer.length ≤ 2 ^ d := by
    rw [hinit_len]
    exact Nat.le_pow_clog (by norm_num : 1 < 2) n
  rcases reduce_tree_levels d initLayer hinit_ne hlen_le with ⟨root, hrootBud, hrootW, hrootCov⟩
  -- Perform the final root join combining `z` (left, empty pairs) with `root.vec` (right, `root.recs`)
  let taggedRoot : List (JoinPair n) := root.recs.map fun rec => { rec with fromLeft := false }
  have hroot_pos : ∀ rec ∈ taggedRoot, 0 < pairDesig z root.vec rec := by
    intro rec hrec
    rcases List.mem_map.mp hrec with ⟨orig, horig, rfl⟩
    simpa [pairDesig] using root.desig_pos orig horig
  rcases weighted_join_exists z root.vec taggedRoot hroot_pos with
    ⟨t, finalRecs, ht0, ht1, hWfinal, hlenFinal, hspecFinal⟩
  let x := z + t • root.vec
  have hx_norm : metricNorm K z (x - z) ≤ eta := by
    have hxz : x - z = t • root.vec := by funext r; simp [x]
    rw [hxz, metricNorm_smul, abs_of_nonneg (by linarith)]
    have hrb : root.norm_budget = eta := hrootBud.trans hinit_bud
    have hle1 : metricNorm K z root.vec ≤ eta := hrb ▸ root.norm_le
    nlinarith [Real.sqrt_nonneg (metricSq K z root.vec)]
  have hx_int : InIntPolytope K x := by
    intro i
    have hui : dotProduct (K.a i) (x - z) / slack K z i ≤ metricNorm K z (x - z) := by
      have hsq : ((scaledA K z).mulVec (x - z) i) ^ 2 ≤ metricSq K z (x - z) := by
        rw [metricSq_eq_sum_sq]
        exact Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
      rw [scaledA_mulVec_apply] at hsq
      unfold metricNorm
      exact le_trans (le_abs_self _) (by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hsq)
    have hlt1 : dotProduct (K.a i) (x - z) / slack K z i < 1 := by
      have heta1 : eta < 1 := by unfold eta; norm_num
      linarith
    have hmul := (div_lt_one (slack_pos hz.1 i)).mp hlt1
    unfold slack at hmul
    rw [dotProduct_sub] at hmul
    linarith
  have hW_bound : totalWeight finalRecs ≤ sepD n := by
    have hWt : totalWeight taggedRoot = totalWeight root.recs := by
      simp [totalWeight, taggedRoot, List.map_map]
      rfl
    calc
      totalWeight finalRecs ≤ 16 * totalWeight taggedRoot := hWfinal
      _ = 16 * totalWeight root.recs := by rw [hWt]
      _ ≤ 16 * (16 ^ d * (initLayer.map (fun nd => totalWeight nd.recs)).sum) :=
          Nat.mul_le_mul_left _ hrootW
      _ ≤ 16 * (16 ^ d * n ^ 2) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hinit_W)
      _ = sepD n := by unfold sepD; dsimp only [d]; rw [pow_succ']; ring
  refine ⟨x, hx_int, hx_norm, ?_⟩
  intro r₁ r₂ hne
  -- WLOG orient `(a, b)` with `a.val < b.val`
  have hsep_lt : ∀ a b : Fin k, a.val < b.val → sepDelta n m ≤ |x (rep a) - x (rep b)| := by
    intro a b hab
    have hmem_init := hinit_cov a b hab
    rcases hrootCov (rep a) (rep b) hmem_init with ⟨recR, hrecR, hpR, hqR⟩
    have hmem_tag : { recR with fromLeft := false } ∈ taggedRoot := List.mem_map_of_mem hrecR
    rcases List.mem_iff_getElem.mp hmem_tag with ⟨idx, h1, hget1⟩
    have h2 : idx < finalRecs.length := hlenFinal.symm ▸ h1
    rcases hspecFinal idx h1 h2 with ⟨hpF, hqF, _, hratioF⟩
    have hbaseR := root.ratio_inv recR hrecR
    have hdesig_eq : pairDesig z root.vec (taggedRoot[idx]'h1) = |root.vec recR.p - root.vec recR.q| := by
      rw [hget1]; simp [pairDesig]
    have hw_eq1 : (taggedRoot[idx]'h1).w = recR.w := by rw [hget1]
    have hp_eq1 : (taggedRoot[idx]'h1).p = rep a := by rw [hget1]; exact hpR
    have hq_eq1 : (taggedRoot[idx]'h1).q = rep b := by rw [hget1]; exact hqR
    rw [hdesig_eq, hw_eq1, hp_eq1, hq_eq1] at hratioF
    have hwR_pos : (0 : ℝ) < (recR.w : ℝ) := by exact_mod_cast recR.w_pos
    have hwF_pos : (0 : ℝ) < ((finalRecs[idx]'h2).w : ℝ) := by
      exact_mod_cast (finalRecs[idx]'h2).w_pos
    have hstep1 : eta / (32 * (n : ℝ) * (outerB m) ^ 2) / (((finalRecs[idx]'h2).w : ℝ) ^ 2) ≤
        |x (rep a) - x (rep b)| := by
      have hmul := mul_le_mul_of_nonneg_right hbaseR
        (sq_nonneg ((recR.w : ℝ) / ((finalRecs[idx]'h2).w : ℝ)))
      have hsimp : eta / (32 * (n : ℝ) * (outerB m) ^ 2) / ((recR.w : ℝ) ^ 2) *
          ((recR.w : ℝ) / ((finalRecs[idx]'h2).w : ℝ)) ^ 2 =
          eta / (32 * (n : ℝ) * (outerB m) ^ 2) / (((finalRecs[idx]'h2).w : ℝ) ^ 2) := by
        field_simp [ne_of_gt hwR_pos, ne_of_gt hwF_pos]
      rw [hsimp] at hmul
      exact le_trans hmul hratioF
    have hwF_le_D : ((finalRecs[idx]'h2).w : ℝ) ≤ (sepD n : ℝ) := by
      have h1 : (finalRecs[idx]'h2).w ≤ totalWeight finalRecs :=
        List.le_sum_of_mem (List.mem_map_of_mem (List.getElem_mem h2))
      exact_mod_cast le_trans h1 hW_bound
    have hdelta_le : sepDelta n m ≤
        eta / (32 * (n : ℝ) * (outerB m) ^ 2) / (((finalRecs[idx]'h2).w : ℝ) ^ 2) := by
      unfold sepDelta
      rw [div_div]
      apply div_le_div_of_nonneg_left (le_of_lt heta_pos) (by positivity)
      have hsq : ((finalRecs[idx]'h2).w : ℝ) ^ 2 ≤ (sepD n : ℝ) ^ 2 :=
        pow_le_pow_left₀ (le_of_lt hwF_pos) hwF_le_D 2
      exact mul_le_mul_of_nonneg_left hsq (by positivity)
    exact le_trans hdelta_le hstep1
  rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hgt
  · exact hsep_lt r₁ r₂ hlt
  · rw [abs_sub_comm]
    exact hsep_lt r₂ r₁ hgt

end StronglyPolySFM
