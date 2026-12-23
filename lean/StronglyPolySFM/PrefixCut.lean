module

public import StronglyPolySFM.Submodular
public import StronglyPolySFM.SpecDefs
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# StronglyPolySFM.PrefixCut

Section 2 of the manuscript:
- Lemma 2 (`lem:greedy`): Endpoint-lowered greedy inequality and zero-excess optimality certificate;
- Equation (2): Summation by parts for the unrounded lifted cut `b_0`;
- Lemma 3 (`lem:cut`): Short rational prefix cut `b` (`‖b‖_1 ≤ 1`, `∑ b_r = 0`,
  `bᵀ x ≥ δ / 3`, `bᵀ χ_* ≤ δ / 32`) and binary-search floor correctness;
- Example 4 (`ex:dircut`): Exact scale cancellation on a single directed cut of weight `W`
  and non-mergeable one-way implication.
-/

namespace StronglyPolySFM

open scoped BigOperators
open StronglyPolySFM.SpecDefs

/-! ### Standard Prefixes `P_j = {0, ..., j - 1}` -/

lemma stdPrefix_zero (k : ℕ) : stdPrefix k 0 = ∅ := by
  ext r; simp [stdPrefix]

lemma stdPrefix_self (k : ℕ) : stdPrefix k k = Finset.univ := by
  ext r; simp [stdPrefix]

lemma stdPrefix_succ (k j : ℕ) (hj : j < k) :
    stdPrefix k (j + 1) = insert ⟨j, hj⟩ (stdPrefix k j) := by
  ext r
  simp only [stdPrefix, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
    Fin.ext_iff]
  omega

lemma stdPrefix_subset {k i j : ℕ} (hij : i ≤ j) : stdPrefix k i ⊆ stdPrefix k j := by
  intro r hr
  simp only [stdPrefix, Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
  omega

lemma chainMin_le_prefix {k : ℕ} (F : Finset (Fin k) → ℝ) (j : ℕ) (hj : j ≤ k) :
    chainMin F ≤ F (stdPrefix k j) :=
  Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)))

lemma exists_prefix_eq_chainMin {k : ℕ} (F : Finset (Fin k) → ℝ) :
    ∃ j : ℕ, j ≤ k ∧ F (stdPrefix k j) = chainMin F := by
  have hmem : chainMin F ∈ (Finset.range (k + 1)).image (fun j => F (stdPrefix k j)) :=
    Finset.min'_mem _ _
  rcases Finset.mem_image.mp hmem with ⟨j, hj, hFj⟩
  exact ⟨j, Nat.le_of_lt_succ (Finset.mem_range.mp hj), hFj⟩

lemma chainMin_le_empty {k : ℕ} (F : Finset (Fin k) → ℝ) : chainMin F ≤ F ∅ := by
  have := chainMin_le_prefix F 0 (Nat.zero_le k)
  simpa [stdPrefix_zero] using this

lemma chainMin_le_univ {k : ℕ} (F : Finset (Fin k) → ℝ) : chainMin F ≤ F Finset.univ := by
  have := chainMin_le_prefix F k (le_refl k)
  simpa [stdPrefix_self] using this

/-! ### Lemma 2 (`lem:greedy`): Endpoint-Lowered Greedy Inequality -/

lemma endpointLowered_le_sub {k : ℕ} (F : Finset (Fin k) → ℝ) (X : Finset (Fin k)) :
    endpointLowered F X ≤ F X - chainMin F := by
  unfold endpointLowered
  split_ifs with h
  · rcases h with rfl | rfl
    · linarith [chainMin_le_empty F]
    · linarith [chainMin_le_univ F]
  · exact le_refl _

theorem endpointLowered_submodular {k : ℕ} {F : Finset (Fin k) → ℝ}
    (hF : IsSubmodular F) : IsSubmodular (endpointLowered F) := by
  intro A B
  by_cases hAB : A ⊆ B
  · have hu : A ∪ B = B := Finset.union_eq_right.mpr hAB
    have hi : A ∩ B = A := Finset.inter_eq_left.mpr hAB
    rw [hu, hi, add_comm]
  · by_cases hBA : B ⊆ A
    · have hu : A ∪ B = A := Finset.union_eq_left.mpr hBA
      have hi : A ∩ B = B := Finset.inter_eq_right.mpr hBA
      rw [hu, hi]
    · -- A and B are incomparable, so neither is ∅ or univ
      have hAne0 : A ≠ ∅ := fun h => hAB (h ▸ Finset.empty_subset B)
      have hBne0 : B ≠ ∅ := fun h => hBA (h ▸ Finset.empty_subset A)
      have hAneU : A ≠ Finset.univ := fun h => hBA (h ▸ Finset.subset_univ B)
      have hBneU : B ≠ Finset.univ := fun h => hAB (h ▸ Finset.subset_univ A)
      have hA : endpointLowered F A = F A - chainMin F := by
        simp [endpointLowered, hAne0, hAneU]
      have hB : endpointLowered F B = F B - chainMin F := by
        simp [endpointLowered, hBne0, hBneU]
      have hu := endpointLowered_le_sub F (A ∪ B)
      have hi := endpointLowered_le_sub F (A ∩ B)
      have hsm := hF A B
      linarith

theorem endpointLowered_minimizer_nonpos {k : ℕ} (F : Finset (Fin k) → ℝ)
    {X : Finset (Fin k)} (hX : IsMinimizer F X) : endpointLowered F X ≤ 0 := by
  rcases exists_prefix_eq_chainMin F with ⟨j, _, hj⟩
  have hle : F X ≤ chainMin F := hj ▸ hX (stdPrefix k j)
  have := endpointLowered_le_sub F X
  linarith

theorem prefixExcess_zero {k : ℕ} (F : Finset (Fin k) → ℝ) : prefixExcess F 0 = 0 := by
  simp [prefixExcess, stdPrefix_zero, endpointLowered]

theorem prefixExcess_self {k : ℕ} (F : Finset (Fin k) → ℝ) : prefixExcess F k = 0 := by
  simp [prefixExcess, stdPrefix_self, endpointLowered]

theorem prefixExcess_nonneg {k : ℕ} (F : Finset (Fin k) → ℝ) (j : ℕ) (hj : j ≤ k) :
    0 ≤ prefixExcess F j := by
  unfold prefixExcess endpointLowered
  split_ifs
  · exact le_refl 0
  · linarith [chainMin_le_prefix F j hj]

/-- Lemma 2 (`lem:greedy`): endpoint-lowered greedy inequality `∑_{j ∈ X} g_j ≤ h(X)`. -/
theorem lem_greedy {k : ℕ} {F : Finset (Fin k) → ℝ} (hF : IsSubmodular F) :
    IsSubmodular (endpointLowered F) ∧
    (∀ X, IsMinimizer F X → endpointLowered F X ≤ 0) ∧
    (∀ j, j ≤ k → 0 ≤ prefixExcess F j) ∧
    (∀ X : Finset (Fin k), ∑ j ∈ X, greedyMargin F j ≤ endpointLowered F X) := by
  have hh := endpointLowered_submodular hF
  refine ⟨hh, fun X hX => endpointLowered_minimizer_nonpos F hX,
    fun j hj => prefixExcess_nonneg F j hj, ?_⟩
  have hstep : ∀ m : ℕ, m ≤ k → ∀ X : Finset (Fin k),
      ∑ j ∈ X ∩ stdPrefix k m, greedyMargin F j ≤ endpointLowered F (X ∩ stdPrefix k m) := by
    intro m
    induction m with
    | zero =>
      intro _ X
      simp [stdPrefix_zero, endpointLowered]
    | succ m ih =>
      intro hm X
      have hmlt : m < k := Nat.lt_of_succ_le hm
      let r : Fin k := ⟨m, hmlt⟩
      have hrnot : r ∉ stdPrefix k m := by
        simp [stdPrefix, r]
      have hsucc := stdPrefix_succ k m hmlt
      by_cases hrX : r ∈ X
      · have hinter : X ∩ stdPrefix k (m + 1) = insert r (X ∩ stdPrefix k m) := by
          ext y
          simp only [Finset.mem_inter, hsucc, Finset.mem_insert]
          constructor
          · rintro ⟨hyX, rfl | hyP⟩
            · exact Or.inl rfl
            · exact Or.inr ⟨hyX, hyP⟩
          · rintro (rfl | ⟨hyX, hyP⟩)
            · exact ⟨hrX, Or.inl rfl⟩
            · exact ⟨hyX, Or.inr hyP⟩
        have hrnot' : r ∉ X ∩ stdPrefix k m := fun h => hrnot (Finset.mem_inter.mp h).2
        rw [hinter, Finset.sum_insert hrnot']
        have hun : insert r (X ∩ stdPrefix k m) ∪ stdPrefix k m = stdPrefix k (m + 1) := by
          ext y
          simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_inter, hsucc]
          tauto
        have hint2 : insert r (X ∩ stdPrefix k m) ∩ stdPrefix k m = X ∩ stdPrefix k m := by
          ext y
          simp only [Finset.mem_inter, Finset.mem_insert]
          constructor
          · rintro ⟨rfl | ⟨hyX, _⟩, hyP⟩
            · exact absurd hyP hrnot
            · exact ⟨hyX, hyP⟩
          · rintro ⟨hyX, hyP⟩
            exact ⟨Or.inr ⟨hyX, hyP⟩, hyP⟩
        have hsm := hh (insert r (X ∩ stdPrefix k m)) (stdPrefix k m)
        rw [hun, hint2] at hsm
        have hprev := ih (Nat.le_of_lt hmlt) X
        have hgr : greedyMargin F r =
            endpointLowered F (stdPrefix k (m + 1)) - endpointLowered F (stdPrefix k m) := rfl
        linarith
      · have hinter : X ∩ stdPrefix k (m + 1) = X ∩ stdPrefix k m := by
          ext y
          simp only [Finset.mem_inter, hsucc, Finset.mem_insert]
          constructor
          · rintro ⟨hyX, rfl | hyP⟩
            · exact absurd hyX hrX
            · exact ⟨hyX, hyP⟩
          · rintro ⟨hyX, hyP⟩
            exact ⟨hyX, Or.inr hyP⟩
        rw [hinter]
        exact ih (Nat.le_of_lt hmlt) X
  intro X
  have := hstep k (le_refl k) X
  simpa [stdPrefix_self] using this

/-- Zero-excess optimality certificate (Section 2): if `S = ∑_{j=1}^{k-1} h_j = 0`, then
`h(X) ≥ 0` for all `X`, `F(X) ≥ chainMin F` for all `X`, and `chainMin F = minVal F` is
attained at one of the queried prefixes `P_j`. -/
theorem zero_excess_certifies_optimal {k : ℕ} {F : Finset (Fin k) → ℝ}
    (hF : IsSubmodular F) (hS : totalPrefixExcess F = 0) :
    (∀ j, j ≤ k → prefixExcess F j = 0) ∧
    (∀ X : Finset (Fin k), 0 ≤ endpointLowered F X) ∧
    (∀ X : Finset (Fin k), chainMin F ≤ F X) ∧
    chainMin F = minVal F := by
  have hall0 : ∀ j, j ≤ k → prefixExcess F j = 0 := by
    intro j hj
    rcases eq_or_lt_of_le (Nat.zero_le j) with rfl | hjpos
    · exact prefixExcess_zero F
    · rcases eq_or_lt_of_le hj with rfl | hjlt
      · exact prefixExcess_self F
      · have hmem : j ∈ Finset.Ico 1 k := Finset.mem_Ico.mpr ⟨hjpos, hjlt⟩
        have hnonneg : ∀ r ∈ Finset.Ico 1 k, 0 ≤ prefixExcess F r := fun r hr =>
          prefixExcess_nonneg F r (le_of_lt (Finset.mem_Ico.mp hr).2)
        exact (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hS j hmem
  have hg0 : ∀ j : Fin k, greedyMargin F j = 0 := by
    intro j
    simp [greedyMargin, hall0 (j.val + 1) j.isLt, hall0 j.val (Nat.le_of_lt j.isLt)]
  have hge0 : ∀ X : Finset (Fin k), 0 ≤ endpointLowered F X := by
    intro X
    have := (lem_greedy hF).2.2.2 X
    simp only [hg0, Finset.sum_const_zero] at this
    exact this
  have hFge : ∀ X : Finset (Fin k), chainMin F ≤ F X := by
    intro X
    linarith [hge0 X, endpointLowered_le_sub F X]
  have hmin : chainMin F = minVal F := by
    rcases exists_prefix_eq_chainMin F with ⟨j, _, hj⟩
    apply le_antisymm
    · rcases exists_minimizer F with ⟨X, _, hX⟩
      exact hX ▸ hFge X
    · exact hj ▸ minVal_le F (stdPrefix k j)
  exact ⟨hall0, hge0, hFge, hmin⟩

/-! ### Summation by Parts (`eq:b0`) & Lemma 3 (`lem:cut`) -/

/-- Exact summation-by-parts identity for any function `v : Fin k → ℝ` when `h_0 = h_k = 0`:
`∑_{j : Fin k} (h_{j+1} - h_j) v_j = ∑_{j : Fin (k - 1)} h_{j+1} (v_j - v_{j+1})`. -/
lemma sum_by_parts_prefix {k : ℕ} (h : ℕ → ℝ) (h0 : h 0 = 0) (hk : h k = 0) (v : Fin k → ℝ) :
    ∑ j : Fin k, (h (j.val + 1) - h j.val) * v j =
      ∑ j : Fin (k - 1), h (j.val + 1) * (v ⟨j.val, by omega⟩ - v ⟨j.val + 1, by omega⟩) := by
  induction k with
  | zero => simp
  | succ k =>
    cases k with
    | zero =>
      simp [h0, hk]
    | succ k' =>
      -- Direct induction / telescoping on `Fin (k' + 2)` via `Fin.sum_univ_castSucc` and `Fin.sum_univ_succ`
      have h1 : ∑ j : Fin (k' + 2), (h (j.val + 1) - h j.val) * v j =
          (∑ j : Fin (k' + 2), h (j.val + 1) * v j) - ∑ j : Fin (k' + 2), h j.val * v j := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        ring
      rw [h1]
      rw [Fin.sum_univ_castSucc (n := k' + 1) (f := fun j : Fin (k' + 2) => h (j.val + 1) * v j)]
      rw [Fin.sum_univ_succ (n := k' + 1) (f := fun j : Fin (k' + 2) => h j.val * v j)]
      simp only [Fin.val_last, Fin.val_zero, h0, hk, zero_mul, add_zero, zero_add]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hc : j.castSucc = (⟨j.val, by omega⟩ : Fin (k' + 2)) := rfl
      have hs : j.succ = (⟨j.val + 1, by omega⟩ : Fin (k' + 2)) := rfl
      rw [hc, hs]
      ring

/-- Equation (2): Summation by parts for the unrounded lifted cut `b_0`. -/
theorem unroundedCut_eq_sum_by_parts {n k : ℕ} (P : BlockPartition n k)
    (F : Finset (Fin k) → ℝ) :
    unroundedCut P F =
      fun r => (1 / 2 : ℝ) * ∑ j : Fin (k - 1),
        (prefixExcess F (j.val + 1) / totalPrefixExcess F) *
          ((Pi.single (P.rep ⟨j.val, by omega⟩) (1 : ℝ) : Fin n → ℝ) r -
           (Pi.single (P.rep ⟨j.val + 1, by omega⟩) (1 : ℝ) : Fin n → ℝ) r) := by
  funext r
  unfold unroundedCut greedyMargin
  rw [sum_by_parts_prefix (prefixExcess F) (prefixExcess_zero F) (prefixExcess_self F)]
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

lemma totalPrefixExcess_eq_sum_fin {k : ℕ} (F : Finset (Fin k) → ℝ) :
    totalPrefixExcess F = ∑ j : Fin (k - 1), prefixExcess F (j.val + 1) := by
  unfold totalPrefixExcess
  cases k with
  | zero => simp
  | succ k' =>
    change ∑ j ∈ Finset.Ico 1 (k' + 1), prefixExcess F j = ∑ j : Fin k', prefixExcess F (j.val + 1)
    rw [Fin.sum_univ_eq_sum_range (fun j => prefixExcess F (j + 1)) k']
    have hgen : ∀ (g : ℕ → ℝ) (m : ℕ), ∑ j ∈ Finset.Ico 1 (m + 1), g j = ∑ j ∈ Finset.range m, g (j + 1) := by
      intro g m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ m + 1), Finset.sum_range_succ, ih]
    exact hgen (prefixExcess F) k'

/-- Helper: distinct block representatives are distinct ground-set elements (`P.rep` is injective). -/
lemma blockPartition_rep_injective {n k : ℕ} (P : BlockPartition n k) :
    Function.Injective P.rep := by
  intro r₁ r₂ h
  by_contra hne
  exact Finset.disjoint_left.mp (P.disjoint r₁ r₂ hne) (P.rep_mem r₁) (h ▸ P.rep_mem r₂)

lemma dotProduct_single_one {n : ℕ} (p : Fin n) (x : Fin n → ℝ) :
    dotProduct (Pi.single p (1 : ℝ)) x = x p := by
  simp [dotProduct, Pi.single_apply]

lemma dotProduct_unroundedCut {n k : ℕ} (P : BlockPartition n k)
    (F : Finset (Fin k) → ℝ) (y : Fin n → ℝ) :
    dotProduct (unroundedCut P F) y =
      (1 / (2 * totalPrefixExcess F)) * ∑ j : Fin k, greedyMargin F j * y (P.rep j) := by
  unfold dotProduct unroundedCut
  simp_rw [mul_assoc]
  rw [← Finset.mul_sum]
  congr 1
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_eq_single (P.rep j)]
  · simp
  · intro r _ hr
    simp [hr]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma dotProduct_unroundedCut_diff {n k : ℕ} (P : BlockPartition n k)
    (F : Finset (Fin k) → ℝ) (y : Fin n → ℝ) :
    dotProduct (unroundedCut P F) y =
      (1 / 2 : ℝ) * ∑ j : Fin (k - 1),
        (prefixExcess F (j.val + 1) / totalPrefixExcess F) *
          (y (P.rep ⟨j.val, by omega⟩) - y (P.rep ⟨j.val + 1, by omega⟩)) := by
  rw [dotProduct_unroundedCut]
  unfold greedyMargin
  rw [sum_by_parts_prefix (prefixExcess F) (prefixExcess_zero F) (prefixExcess_self F)
    (fun j => y (P.rep j))]
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

lemma dotProduct_roundedCut_diff {n k : ℕ} (P : BlockPartition n k)
    (F : Finset (Fin k) → ℝ) (T : ℕ) (y : Fin n → ℝ) :
    dotProduct (roundedCut P F T) y =
      (1 / 2 : ℝ) * ∑ j : Fin (k - 1),
        ((Int.floor ((T : ℝ) * prefixExcess F (j.val + 1) / totalPrefixExcess F) : ℝ) / (T : ℝ)) *
          (y (P.rep ⟨j.val, by omega⟩) - y (P.rep ⟨j.val + 1, by omega⟩)) := by
  unfold dotProduct roundedCut
  simp_rw [mul_assoc]
  rw [← Finset.mul_sum]
  congr 1
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp_rw [mul_sub, sub_mul, Finset.sum_sub_distrib]
  have h1 : ∑ r : Fin n,
      (↑⌊(T : ℝ) * prefixExcess F (j.val + 1) / totalPrefixExcess F⌋ / (T : ℝ)) *
        (Pi.single (P.rep ⟨j.val, by omega⟩) (1 : ℝ) : Fin n → ℝ) r * y r =
      (↑⌊(T : ℝ) * prefixExcess F (j.val + 1) / totalPrefixExcess F⌋ / (T : ℝ)) *
        y (P.rep ⟨j.val, by omega⟩) := by
    rw [Finset.sum_eq_single (P.rep ⟨j.val, by omega⟩)]
    · simp
    · intro r _ hr; simp [hr]
    · intro h; exact absurd (Finset.mem_univ _) h
  have h2 : ∑ r : Fin n,
      (↑⌊(T : ℝ) * prefixExcess F (j.val + 1) / totalPrefixExcess F⌋ / (T : ℝ)) *
        (Pi.single (P.rep ⟨j.val + 1, by omega⟩) (1 : ℝ) : Fin n → ℝ) r * y r =
      (↑⌊(T : ℝ) * prefixExcess F (j.val + 1) / totalPrefixExcess F⌋ / (T : ℝ)) *
        y (P.rep ⟨j.val + 1, by omega⟩) := by
    rw [Finset.sum_eq_single (P.rep ⟨j.val + 1, by omega⟩)]
    · simp
    · intro r _ hr; simp [hr]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [h1, h2, ← mul_sub]

/-- Unrounded cut bounds (Section 2): `b_0ᵀ χ_* ≤ 0` for every minimizer `S_*` of `f`,
and `b_0ᵀ x ≥ δ / 2` when consecutive representative coordinates decrease by at least `δ`. -/
theorem unroundedCut_bounds {n k : ℕ} (P : BlockPartition n k)
    {f : Finset (Fin n) → ℝ} (hf : IsSubmodular f)
    (hconst : ∀ S : Finset (Fin n), IsMinimizer f S → ConstOnBlocks P S)
    (hSpos : 0 < totalPrefixExcess (blockFn P f))
    {x : Fin n → ℝ} {δ : ℝ}
    (hgap : ∀ j : Fin (k - 1),
      δ ≤ x (P.rep ⟨j.val, by omega⟩) - x (P.rep ⟨j.val + 1, by omega⟩)) :
    (∀ S : Finset (Fin n), IsMinimizer f S → dotProduct (unroundedCut P (blockFn P f)) (chi S) ≤ 0) ∧
    δ / 2 ≤ dotProduct (unroundedCut P (blockFn P f)) x := by
  let F := blockFn P f
  have hF : IsSubmodular F := blockFn_submodular P hf
  constructor
  · intro S hS
    rcases (blockFn_minimizers_bijection P hconst).2.2 S hS with ⟨X, ⟨hXmin, hXeq⟩, _⟩
    rw [dotProduct_unroundedCut]
    have hsum_eq : ∑ j : Fin k, greedyMargin F j * chi S (P.rep j) =
        ∑ j ∈ X, greedyMargin F j := by
      have hchi : ∀ j : Fin k, chi S (P.rep j) = if j ∈ X then 1 else 0 := by
        intro j
        simp only [chi, ← hXeq, expandBlocks, Finset.mem_biUnion]
        by_cases hj : j ∈ X
        · simp only [hj, ↓reduceIte]
          have : ∃ a ∈ X, P.rep j ∈ P.block a := ⟨j, hj, P.rep_mem j⟩
          simp [this]
        · simp only [hj, ↓reduceIte]
          have : ¬ ∃ a ∈ X, P.rep j ∈ P.block a := by
            rintro ⟨a, ha, hmem⟩
            have hEq : a = j := by
              by_contra hne
              exact Finset.disjoint_left.mp (P.disjoint a j hne) hmem (P.rep_mem j)
            exact hj (hEq ▸ ha)
          simp [this]
      simp_rw [hchi, mul_ite, mul_one, mul_zero, Finset.sum_ite_mem, Finset.univ_inter]
    rw [hsum_eq]
    have hle1 := (lem_greedy hF).2.2.2 X
    have hle2 := endpointLowered_minimizer_nonpos F hXmin
    have hle0 : ∑ j ∈ X, greedyMargin F j ≤ 0 := le_trans hle1 hle2
    have hpos : 0 < 1 / (2 * totalPrefixExcess F) := by positivity
    exact mul_nonpos_of_nonneg_of_nonpos (le_of_lt hpos) hle0
  · rw [dotProduct_unroundedCut_diff]
    have hge : ∑ j : Fin (k - 1),
        (prefixExcess F (j.val + 1) / totalPrefixExcess F) * δ ≤
      ∑ j : Fin (k - 1),
        (prefixExcess F (j.val + 1) / totalPrefixExcess F) *
          (x (P.rep ⟨j.val, by omega⟩) - x (P.rep ⟨j.val + 1, by omega⟩)) := by
      refine Finset.sum_le_sum fun j _ => ?_
      have hhj : 0 ≤ prefixExcess F (j.val + 1) := prefixExcess_nonneg F (j.val + 1) (by omega)
      have hrat : 0 ≤ prefixExcess F (j.val + 1) / totalPrefixExcess F :=
        div_nonneg hhj (le_of_lt hSpos)
      exact mul_le_mul_of_nonneg_left (hgap j) hrat
    have hsum1 : ∑ j : Fin (k - 1), (prefixExcess F (j.val + 1) / totalPrefixExcess F) = 1 := by
      simp_rw [div_eq_mul_inv]
      rw [← Finset.sum_mul, ← totalPrefixExcess_eq_sum_fin F, mul_inv_cancel₀ (ne_of_gt hSpos)]
    rw [← Finset.sum_mul, hsum1, one_mul] at hge
    linarith

lemma blockPartition_card_le {n k : ℕ} (P : BlockPartition n k) : k ≤ n := by
  have := Fintype.card_le_of_injective P.rep (blockPartition_rep_injective P)
  simpa using this

/-- Lemma 3 (`lem:cut`): Short rational prefix cut `b` satisfies `‖b‖_1 ≤ 1`,
`∑_r b_r = 0`, `bᵀ x ≥ δ / 3`, and `bᵀ χ_* ≤ δ / 32` for every minimizer `S_*` of `f`. -/
theorem lem_cut {n k : ℕ} (P : BlockPartition n k)
    {f : Finset (Fin n) → ℝ} (hf : IsSubmodular f)
    (hconst : ∀ S : Finset (Fin n), IsMinimizer f S → ConstOnBlocks P S)
    (hSpos : 0 < totalPrefixExcess (blockFn P f))
    {x : Fin n → ℝ} {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hgap : ∀ j : Fin (k - 1),
      δ ≤ x (P.rep ⟨j.val, by omega⟩) - x (P.rep ⟨j.val + 1, by omega⟩))
    {T : ℕ} (hT : (16 * (n : ℝ)) / δ ≤ (T : ℝ)) :
    (∑ r : Fin n, |roundedCut P (blockFn P f) T r| ≤ 1) ∧
    (∑ r : Fin n, roundedCut P (blockFn P f) T r = 0) ∧
    (δ / 3 ≤ dotProduct (roundedCut P (blockFn P f) T) x) ∧
    (∀ S : Finset (Fin n), IsMinimizer f S →
      dotProduct (roundedCut P (blockFn P f) T) (chi S) ≤ δ / 32) := by
  let F := blockFn P f
  have hkn : k ≤ n := blockPartition_card_le P
  have hk2 : 2 ≤ k := by
    by_contra hklt
    have : totalPrefixExcess F = 0 := by
      rw [totalPrefixExcess_eq_sum_fin]
      have hk1 : k - 1 = 0 := by omega
      simp [hk1]
    linarith
  have hn1 : 1 ≤ n := by omega
  have hTpos : (0 : ℝ) < (T : ℝ) := by
    have hnum : (0 : ℝ) < 16 * (n : ℝ) / δ := by positivity
    linarith
  let w : Fin (k - 1) → ℝ := fun j =>
    (Int.floor ((T : ℝ) * prefixExcess F (j.val + 1) / totalPrefixExcess F) : ℝ) / (T : ℝ)
  have hw_nonneg : ∀ j : Fin (k - 1), 0 ≤ w j := by
    intro j
    have hhj : 0 ≤ prefixExcess F (j.val + 1) := prefixExcess_nonneg F (j.val + 1) (by omega)
    have hq : 0 ≤ (T : ℝ) * prefixExcess F (j.val + 1) / totalPrefixExcess F := by positivity
    have hfl : (0 : ℝ) ≤ (Int.floor ((T : ℝ) * prefixExcess F (j.val + 1) / totalPrefixExcess F) : ℝ) := by
      exact_mod_cast Int.floor_nonneg.mpr hq
    exact div_nonneg hfl (le_of_lt hTpos)
  have hw_le : ∀ j : Fin (k - 1), w j ≤ prefixExcess F (j.val + 1) / totalPrefixExcess F := by
    intro j
    have hfl := Int.floor_le ((T : ℝ) * prefixExcess F (j.val + 1) / totalPrefixExcess F)
    dsimp only [w]
    rw [div_le_iff₀ hTpos]
    have : (T : ℝ) * prefixExcess F (j.val + 1) / totalPrefixExcess F =
        prefixExcess F (j.val + 1) / totalPrefixExcess F * (T : ℝ) := by ring
    linarith
  have hw_gt : ∀ j : Fin (k - 1),
      prefixExcess F (j.val + 1) / totalPrefixExcess F - 1 / (T : ℝ) < w j := by
    intro j
    have hfl := Int.sub_one_lt_floor ((T : ℝ) * prefixExcess F (j.val + 1) / totalPrefixExcess F)
    dsimp only [w]
    rw [lt_div_iff₀ hTpos]
    have : (prefixExcess F (j.val + 1) / totalPrefixExcess F - 1 / (T : ℝ)) * (T : ℝ) =
        (T : ℝ) * prefixExcess F (j.val + 1) / totalPrefixExcess F - 1 := by
      field_simp [ne_of_gt hTpos]
    linarith
  have hsum_ratio : ∑ j : Fin (k - 1), prefixExcess F (j.val + 1) / totalPrefixExcess F = 1 := by
    simp_rw [div_eq_mul_inv]
    rw [← Finset.sum_mul, ← totalPrefixExcess_eq_sum_fin F, mul_inv_cancel₀ (ne_of_gt hSpos)]
  -- Part 1: ‖b‖_1 ≤ 1
  have hl1 : ∑ r : Fin n, |roundedCut P F T r| ≤ 1 := by
    have htri : ∀ r : Fin n, |roundedCut P F T r| ≤
        (1 / 2 : ℝ) * ∑ j : Fin (k - 1), w j *
          (|(Pi.single (P.rep ⟨j.val, by omega⟩) (1 : ℝ) : Fin n → ℝ) r| +
           |(Pi.single (P.rep ⟨j.val + 1, by omega⟩) (1 : ℝ) : Fin n → ℝ) r|) := by
      intro r
      unfold roundedCut
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      calc
        |∑ j : Fin (k - 1), w j *
            ((Pi.single (P.rep ⟨j.val, by omega⟩) (1 : ℝ) : Fin n → ℝ) r -
             (Pi.single (P.rep ⟨j.val + 1, by omega⟩) (1 : ℝ) : Fin n → ℝ) r)|
          ≤ ∑ j : Fin (k - 1), |w j *
            ((Pi.single (P.rep ⟨j.val, by omega⟩) (1 : ℝ) : Fin n → ℝ) r -
             (Pi.single (P.rep ⟨j.val + 1, by omega⟩) (1 : ℝ) : Fin n → ℝ) r)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j : Fin (k - 1), w j *
            (|(Pi.single (P.rep ⟨j.val, by omega⟩) (1 : ℝ) : Fin n → ℝ) r| +
             |(Pi.single (P.rep ⟨j.val + 1, by omega⟩) (1 : ℝ) : Fin n → ℝ) r|) := by
            refine Finset.sum_le_sum fun j _ => ?_
            rw [abs_mul, abs_of_nonneg (hw_nonneg j)]
            exact mul_le_mul_of_nonneg_left (abs_sub _ _) (hw_nonneg j)
    calc
      ∑ r : Fin n, |roundedCut P F T r|
        ≤ ∑ r : Fin n, (1 / 2 : ℝ) * ∑ j : Fin (k - 1), w j *
            (|(Pi.single (P.rep ⟨j.val, by omega⟩) (1 : ℝ) : Fin n → ℝ) r| +
             |(Pi.single (P.rep ⟨j.val + 1, by omega⟩) (1 : ℝ) : Fin n → ℝ) r|) :=
          Finset.sum_le_sum fun r _ => htri r
      _ = (1 / 2 : ℝ) * ∑ j : Fin (k - 1), w j *
            ((∑ r : Fin n, |(Pi.single (P.rep ⟨j.val, by omega⟩) (1 : ℝ) : Fin n → ℝ) r|) +
             (∑ r : Fin n, |(Pi.single (P.rep ⟨j.val + 1, by omega⟩) (1 : ℝ) : Fin n → ℝ) r|)) := by
          rw [← Finset.mul_sum, Finset.sum_comm]
          congr 1
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [← Finset.mul_sum, Finset.sum_add_distrib]
      _ = (1 / 2 : ℝ) * ∑ j : Fin (k - 1), w j * (1 + 1) := by
          congr 1
          refine Finset.sum_congr rfl fun j _ => ?_
          have hs1 : ∑ r : Fin n, |(Pi.single (P.rep ⟨j.val, by omega⟩) (1 : ℝ) : Fin n → ℝ) r| = 1 := by
            rw [Finset.sum_eq_single (P.rep ⟨j.val, by omega⟩)]
            · simp
            · intro r _ hr; simp [hr]
            · intro h; exact absurd (Finset.mem_univ _) h
          have hs2 : ∑ r : Fin n, |(Pi.single (P.rep ⟨j.val + 1, by omega⟩) (1 : ℝ) : Fin n → ℝ) r| = 1 := by
            rw [Finset.sum_eq_single (P.rep ⟨j.val + 1, by omega⟩)]
            · simp
            · intro r _ hr; simp [hr]
            · intro h; exact absurd (Finset.mem_univ _) h
          rw [hs1, hs2]
      _ = ∑ j : Fin (k - 1), w j := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by ring
      _ ≤ ∑ j : Fin (k - 1), prefixExcess F (j.val + 1) / totalPrefixExcess F :=
          Finset.sum_le_sum fun j _ => hw_le j
      _ = 1 := hsum_ratio
  -- Part 2: ∑ b_r = 0
  have hsum0 : ∑ r : Fin n, roundedCut P F T r = 0 := by
    have hdot : ∑ r : Fin n, roundedCut P F T r = dotProduct (roundedCut P F T) (fun _ => 1) := by
      simp [dotProduct]
    rw [hdot, dotProduct_roundedCut_diff]
    simp
  -- Helper bound n / T ≤ δ / 16
  have hnT : (n : ℝ) / (T : ℝ) ≤ δ / 16 := by
    rw [div_le_iff₀ hTpos]
    have hT' : 16 * (n : ℝ) ≤ (T : ℝ) * δ := by
      have := (div_le_iff₀ hδ0).mp hT
      linarith
    linarith
  -- Part 3: bᵀ x ≥ δ / 3
  have hdotx : δ / 3 ≤ dotProduct (roundedCut P F T) x := by
    rw [dotProduct_roundedCut_diff]
    have hsumw : 1 - (n : ℝ) / (T : ℝ) < ∑ j : Fin (k - 1), w j := by
      have h1 : ∑ j : Fin (k - 1), (prefixExcess F (j.val + 1) / totalPrefixExcess F - 1 / (T : ℝ)) <
          ∑ j : Fin (k - 1), w j := by
        apply Finset.sum_lt_sum_of_nonempty
        · exact ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
        · intro j _; exact hw_gt j
      rw [Finset.sum_sub_distrib, hsum_ratio, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul] at h1
      have hk_le : ((k - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : k - 1 ≤ n)
      have h2 : ((k - 1 : ℕ) : ℝ) * (1 / (T : ℝ)) ≤ (n : ℝ) / (T : ℝ) := by
        rw [mul_one_div]
        exact div_le_div_of_nonneg_right hk_le (le_of_lt hTpos)
      linarith
    have hsumw15 : (15 / 16 : ℝ) ≤ ∑ j : Fin (k - 1), w j := by linarith
    have hge : (∑ j : Fin (k - 1), w j) * δ ≤
        ∑ j : Fin (k - 1), w j *
          (x (P.rep ⟨j.val, by omega⟩) - x (P.rep ⟨j.val + 1, by omega⟩)) := by
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hgap j) (hw_nonneg j)
    have hmul : (15 / 16 : ℝ) * δ ≤ (∑ j : Fin (k - 1), w j) * δ :=
      mul_le_mul_of_nonneg_right hsumw15 (le_of_lt hδ0)
    linarith
  -- Part 4: bᵀ χ_* ≤ δ / 32
  have hmin : ∀ S : Finset (Fin n), IsMinimizer f S →
      dotProduct (roundedCut P F T) (chi S) ≤ δ / 32 := by
    intro S hS
    have hb0 : dotProduct (unroundedCut P F) (chi S) ≤ 0 :=
      (unroundedCut_bounds P hf hconst hSpos hgap).1 S hS
    have hdiff : dotProduct (roundedCut P F T) (chi S) - dotProduct (unroundedCut P F) (chi S) =
        (1 / 2 : ℝ) * ∑ j : Fin (k - 1),
          (w j - prefixExcess F (j.val + 1) / totalPrefixExcess F) *
            (chi S (P.rep ⟨j.val, by omega⟩) - chi S (P.rep ⟨j.val + 1, by omega⟩)) := by
      rw [dotProduct_roundedCut_diff, dotProduct_unroundedCut_diff]
      rw [← mul_sub, ← Finset.sum_sub_distrib]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      dsimp only [w]
      ring
    have hchi_abs : ∀ j : Fin (k - 1),
        |chi S (P.rep ⟨j.val, by omega⟩) - chi S (P.rep ⟨j.val + 1, by omega⟩)| ≤ 1 := by
      intro j
      unfold chi
      split_ifs <;> norm_num
    have hterm : ∀ j : Fin (k - 1),
        (w j - prefixExcess F (j.val + 1) / totalPrefixExcess F) *
          (chi S (P.rep ⟨j.val, by omega⟩) - chi S (P.rep ⟨j.val + 1, by omega⟩)) ≤
        1 / (T : ℝ) := by
      intro j
      have h1 : |w j - prefixExcess F (j.val + 1) / totalPrefixExcess F| ≤ 1 / (T : ℝ) := by
        rw [abs_le]
        constructor <;> linarith [hw_le j, hw_gt j]
      calc
        (w j - prefixExcess F (j.val + 1) / totalPrefixExcess F) *
            (chi S (P.rep ⟨j.val, by omega⟩) - chi S (P.rep ⟨j.val + 1, by omega⟩))
          ≤ |(w j - prefixExcess F (j.val + 1) / totalPrefixExcess F) *
            (chi S (P.rep ⟨j.val, by omega⟩) - chi S (P.rep ⟨j.val + 1, by omega⟩))| := le_abs_self _
        _ = |w j - prefixExcess F (j.val + 1) / totalPrefixExcess F| *
            |chi S (P.rep ⟨j.val, by omega⟩) - chi S (P.rep ⟨j.val + 1, by omega⟩)| := abs_mul _ _
        _ ≤ (1 / (T : ℝ)) * 1 := mul_le_mul h1 (hchi_abs j) (abs_nonneg _) (by positivity)
        _ = 1 / (T : ℝ) := mul_one _
    have hsum_le : ∑ j : Fin (k - 1),
        (w j - prefixExcess F (j.val + 1) / totalPrefixExcess F) *
          (chi S (P.rep ⟨j.val, by omega⟩) - chi S (P.rep ⟨j.val + 1, by omega⟩)) ≤
        (n : ℝ) / (T : ℝ) := by
      calc
        _ ≤ ∑ _j : Fin (k - 1), (1 / (T : ℝ)) := Finset.sum_le_sum fun j _ => hterm j
        _ = ((k - 1 : ℕ) : ℝ) / (T : ℝ) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one_div]
        _ ≤ (n : ℝ) / (T : ℝ) := by
            apply div_le_div_of_nonneg_right _ (le_of_lt hTpos)
            exact_mod_cast (by omega : k - 1 ≤ n)
    linarith
  exact ⟨hl1, hsum0, hdotx, hmin⟩

/-! ### Example 4 (`ex:dircut`): Scale Cancellation & Non-Mergeable Implications -/

theorem dirCutFn_submodular {n : ℕ} (hn : 2 ≤ n) {W : ℝ} (hW : 0 ≤ W) :
    IsSubmodular (dirCutFn hn W) := by
  intro A B
  unfold dirCutFn
  by_cases h0A : (⟨0, by omega⟩ : Fin n) ∈ A <;>
  by_cases h1A : (⟨1, by omega⟩ : Fin n) ∈ A <;>
  by_cases h0B : (⟨0, by omega⟩ : Fin n) ∈ B <;>
  by_cases h1B : (⟨1, by omega⟩ : Fin n) ∈ B <;>
  simp [h0A, h1A, h0B, h1B, Finset.mem_union, Finset.mem_inter] <;>
  linarith

/-- Example 4 (`ex:dircut`): For the single directed cut `f(S) = W · 1_{0 ∈ S, 1 ∉ S}` with `W > 0`,
`f` is submodular, `minVal f = 0`, all three of `∅`, `{1}`, and `Finset.univ` minimize `f`
(so `0` and `1` cannot be merged), and under the identity singleton ordering where `0` precedes `1`
at gap `r = 1`, the unrounded cut `b_0` equals `(e_0 - e_1) / 2` completely independent of `W`. -/
theorem ex_dircut {n : ℕ} (hn : 2 ≤ n) {W : ℝ} (hW : 0 < W) :
    IsSubmodular (dirCutFn hn W) ∧
    minVal (dirCutFn hn W) = 0 ∧
    IsMinimizer (dirCutFn hn W) ∅ ∧
    IsMinimizer (dirCutFn hn W) {⟨1, by omega⟩} ∧
    IsMinimizer (dirCutFn hn W) Finset.univ ∧
    unroundedCut (singletonPartition n) (blockFn (singletonPartition n) (dirCutFn hn W)) =
      fun r => (1 / 2 : ℝ) * ((Pi.single (⟨0, by omega⟩ : Fin n) (1 : ℝ) : Fin n → ℝ) r -
                              (Pi.single (⟨1, by omega⟩ : Fin n) (1 : ℝ) : Fin n → ℝ) r) := by
  have hsm := dirCutFn_submodular hn (le_of_lt hW)
  have hnonneg : ∀ S, 0 ≤ dirCutFn hn W S := by
    intro S; unfold dirCutFn; split_ifs <;> linarith
  have hempty : dirCutFn hn W ∅ = 0 := by simp [dirCutFn]
  have h1set : dirCutFn hn W {⟨1, by omega⟩} = 0 := by simp [dirCutFn]
  have huniv : dirCutFn hn W Finset.univ = 0 := by simp [dirCutFn]
  have hmin0 : minVal (dirCutFn hn W) = 0 := by
    apply le_antisymm
    · exact hempty ▸ minVal_le (dirCutFn hn W) ∅
    · rcases exists_minimizer (dirCutFn hn W) with ⟨S, _, hS⟩
      exact hS ▸ hnonneg S
  have hminE : IsMinimizer (dirCutFn hn W) ∅ := (isMinimizer_iff_eq_minVal _ _).mpr (by rw [hempty, hmin0])
  have hmin1 : IsMinimizer (dirCutFn hn W) {⟨1, by omega⟩} :=
    (isMinimizer_iff_eq_minVal _ _).mpr (by rw [h1set, hmin0])
  have hminU : IsMinimizer (dirCutFn hn W) Finset.univ :=
    (isMinimizer_iff_eq_minVal _ _).mpr (by rw [huniv, hmin0])
  refine ⟨hsm, hmin0, hminE, hmin1, hminU, ?_⟩
  let P := singletonPartition n
  let F := blockFn P (dirCutFn hn W)
  have hF_eq : ∀ X : Finset (Fin n), F X = dirCutFn hn W X := by
    intro X
    simp [F, blockFn, expandBlocks, P, singletonPartition]
  have hchain : chainMin F = 0 := by
    apply le_antisymm
    · have := chainMin_le_empty F
      rwa [hF_eq, hempty] at this
    · rcases exists_prefix_eq_chainMin F with ⟨j, _, hj⟩
      rw [← hj, hF_eq]
      exact hnonneg _
  have hpref1 : prefixExcess F 1 = W := by
    unfold prefixExcess endpointLowered
    have hne0 : stdPrefix n 1 ≠ ∅ := by
      intro h
      have : (⟨0, by omega⟩ : Fin n) ∈ stdPrefix n 1 := by simp [stdPrefix]
      rw [h] at this; exact Finset.notMem_empty _ this
    have hneU : stdPrefix n 1 ≠ Finset.univ := by
      intro h
      have : (⟨1, by omega⟩ : Fin n) ∈ stdPrefix n 1 := by rw [h]; exact Finset.mem_univ _
      simp [stdPrefix] at this
    simp only [hne0, hneU, or_self, ↓reduceIte, hF_eq, hchain, sub_zero]
    have h0in : (⟨0, by omega⟩ : Fin n) ∈ stdPrefix n 1 := by simp [stdPrefix]
    have h1not : (⟨1, by omega⟩ : Fin n) ∉ stdPrefix n 1 := by simp [stdPrefix]
    simp [dirCutFn, h0in, h1not]
  have hpref_gt1 : ∀ j : ℕ, 2 ≤ j → prefixExcess F j = 0 := by
    intro j hj
    unfold prefixExcess endpointLowered
    split_ifs
    · rfl
    · rw [hF_eq, hchain, sub_zero]
      have h1in : (⟨1, by omega⟩ : Fin n) ∈ stdPrefix n j := by
        simp [stdPrefix]; omega
      simp [dirCutFn, h1in]
  have hS : totalPrefixExcess F = W := by
    rw [totalPrefixExcess_eq_sum_fin]
    rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin (n - 1))]
    · exact hpref1
    · intro j _ hjne
      have hj1 : 2 ≤ j.val + 1 := by
        have : j.val ≠ 0 := fun h0 => hjne (Fin.ext h0)
        omega
      exact hpref_gt1 (j.val + 1) hj1
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [unroundedCut_eq_sum_by_parts]
  funext r
  congr 1
  rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin (n - 1))]
  · rw [hpref1, hS, div_self (ne_of_gt hW), one_mul]
    rfl
  · intro j _ hjne
    have hj1 : 2 ≤ j.val + 1 := by
      have : j.val ≠ 0 := fun h0 => hjne (Fin.ext h0)
      omega
    rw [hpref_gt1 (j.val + 1) hj1, zero_div, zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

end StronglyPolySFM
