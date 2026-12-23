module

public import StronglyPolySFM.Defs
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# StronglyPolySFM.Submodular

Section 1 and Section 2 submodular foundations:
- Minimum value and existence of minimizers;
- Fujishige ring family of minimizers (closed under union and intersection, with unique
  minimum and maximum minimizers);
- Edmonds' greedy algorithm and base polyhedron `B(f)`;
- Block-partition reduction and bijection between minimizers of `F = blockFn P f` and `f`.
-/

namespace StronglyPolySFM

open scoped BigOperators

/-! ### Minimum Value & Fujishige Ring Family of Minimizers -/

theorem minVal_le {n : ℕ} (f : Finset (Fin n) → ℝ) (S : Finset (Fin n)) :
    minVal f ≤ f S :=
  Finset.min'_le _ _ (Finset.mem_image_of_mem f (Finset.mem_univ S))

theorem exists_minimizer {n : ℕ} (f : Finset (Fin n) → ℝ) :
    ∃ S : Finset (Fin n), IsMinimizer f S ∧ f S = minVal f := by
  have hmem : minVal f ∈ Finset.univ.image f := Finset.min'_mem _ _
  rcases Finset.mem_image.mp hmem with ⟨S, _, hS⟩
  exact ⟨S, fun T => hS.symm ▸ minVal_le f T, hS⟩

theorem isMinimizer_iff_eq_minVal {n : ℕ} (f : Finset (Fin n) → ℝ) (S : Finset (Fin n)) :
    IsMinimizer f S ↔ f S = minVal f := by
  constructor
  · intro h
    rcases exists_minimizer f with ⟨T, _, hT⟩
    exact le_antisymm (hT ▸ h T) (minVal_le f S)
  · intro h T
    rw [h]
    exact minVal_le f T

/-- Fujishige's ring family theorem: for any submodular function `f : 2^{Fin n} → ℝ`,
the set of all minimizers of `f` is a nonempty ring family (closed under `∪` and `∩`),
and admits a unique minimum minimizer `S_min` and unique maximum minimizer `S_max`. -/
theorem minimizers_ringFamily {n : ℕ} {f : Finset (Fin n) → ℝ} (hf : IsSubmodular f) :
    IsRingFamily {S : Finset (Fin n) | IsMinimizer f S} ∧
    (∃ Smin : Finset (Fin n), IsMinimizer f Smin ∧ ∀ S, IsMinimizer f S → Smin ⊆ S) ∧
    (∃ Smax : Finset (Fin n), IsMinimizer f Smax ∧ ∀ S, IsMinimizer f S → S ⊆ Smax) := by
  have hring : IsRingFamily {S : Finset (Fin n) | IsMinimizer f S} := by
    intro A hA B hB
    have hsub := hf A B
    have hA' : f A = minVal f := (isMinimizer_iff_eq_minVal f A).mp hA
    have hB' : f B = minVal f := (isMinimizer_iff_eq_minVal f B).mp hB
    have hu : minVal f ≤ f (A ∪ B) := minVal_le f (A ∪ B)
    have hi : minVal f ≤ f (A ∩ B) := minVal_le f (A ∩ B)
    constructor
    · rw [Set.mem_ofPred_eq, isMinimizer_iff_eq_minVal]
      linarith
    · rw [Set.mem_ofPred_eq, isMinimizer_iff_eq_minVal]
      linarith
  refine ⟨hring, ?_, ?_⟩
  · classical
    let M : Finset (Finset (Fin n)) := Finset.univ.filter (fun S => IsMinimizer f S)
    rcases exists_minimizer f with ⟨S0, hS0, _⟩
    have hMne : M.Nonempty := ⟨S0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS0⟩⟩
    -- Take a minimizer of minimal cardinality
    rcases Finset.exists_min_image M Finset.card hMne with ⟨Smin, hSminM, hcard⟩
    have hSmin : IsMinimizer f Smin := (Finset.mem_filter.mp hSminM).2
    refine ⟨Smin, hSmin, fun S hS => ?_⟩
    have hint : IsMinimizer f (Smin ∩ S) := (hring Smin hSmin S hS).2
    have hintM : Smin ∩ S ∈ M := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hint⟩
    have hle : Smin.card ≤ (Smin ∩ S).card := hcard (Smin ∩ S) hintM
    have heq : Smin ∩ S = Smin :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_left hle
    exact heq ▸ Finset.inter_subset_right
  · classical
    let M : Finset (Finset (Fin n)) := Finset.univ.filter (fun S => IsMinimizer f S)
    rcases exists_minimizer f with ⟨S0, hS0, _⟩
    have hMne : M.Nonempty := ⟨S0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS0⟩⟩
    rcases Finset.exists_max_image M Finset.card hMne with ⟨Smax, hSmaxM, hcard⟩
    have hSmax : IsMinimizer f Smax := (Finset.mem_filter.mp hSmaxM).2
    refine ⟨Smax, hSmax, fun S hS => ?_⟩
    have hun : IsMinimizer f (Smax ∪ S) := (hring Smax hSmax S hS).1
    have hunM : Smax ∪ S ∈ M := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hun⟩
    have hle : (Smax ∪ S).card ≤ Smax.card := hcard (Smax ∪ S) hunM
    have heq : Smax = Smax ∪ S :=
      Finset.eq_of_subset_of_card_le Finset.subset_union_left hle
    exact heq ▸ Finset.subset_union_right

/-! ### Edmonds' Greedy Algorithm and Base Polyhedron `B(f)` -/

lemma permPrefix_zero {n : ℕ} (π : Equiv.Perm (Fin n)) : permPrefix π 0 = ∅ := by
  ext x
  simp [permPrefix]

lemma permPrefix_n {n : ℕ} (π : Equiv.Perm (Fin n)) : permPrefix π n = Finset.univ := by
  ext x
  simp only [permPrefix, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
  exact ⟨π.symm x, (π.symm x).isLt, π.apply_symm_apply x⟩

lemma permPrefix_succ {n : ℕ} (π : Equiv.Perm (Fin n)) (j : ℕ) (hj : j < n) :
    permPrefix π (j + 1) = insert (π ⟨j, hj⟩) (permPrefix π j) := by
  ext x
  simp only [permPrefix, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_insert]
  constructor
  · rintro ⟨r, hr, rfl⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hr with hlt | heq
    · right; exact ⟨r, hlt, rfl⟩
    · left; congr 1; exact Fin.ext heq
  · rintro (rfl | ⟨r, hr, rfl⟩)
    · exact ⟨⟨j, hj⟩, Nat.lt_succ_self j, rfl⟩
    · exact ⟨r, Nat.lt_succ_of_lt hr, rfl⟩

lemma mem_permPrefix_iff {n : ℕ} (π : Equiv.Perm (Fin n)) (j : ℕ) (x : Fin n) :
    x ∈ permPrefix π j ↔ (π.symm x).val < j := by
  simp only [permPrefix, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨r, hr, rfl⟩
    simpa using hr
  · intro h
    exact ⟨π.symm x, h, π.apply_symm_apply x⟩

/-- Edmonds' greedy theorem: for every submodular `f` and permutation `π`,
the greedy vector lies in the base polyhedron `B(f)` and is tight on every prefix `P_j`. -/
theorem edmonds_greedy_mem_basePolyhedron {n : ℕ} {f : Finset (Fin n) → ℝ}
    (hf : IsSubmodular f) (π : Equiv.Perm (Fin n)) :
    greedyBase f π ∈ basePolyhedron f ∧
    ∀ j : ℕ, j ≤ n → ∑ i ∈ permPrefix π j, greedyBase f π i = f (permPrefix π j) - f ∅ := by
  have hpref : ∀ j : ℕ, j ≤ n →
      ∑ i ∈ permPrefix π j, greedyBase f π i = f (permPrefix π j) - f ∅ := by
    intro j
    induction j with
    | zero =>
      intro _
      simp [permPrefix_zero]
    | succ j ih =>
      intro hj
      have hjlt : j < n := Nat.lt_of_succ_le hj
      have hnotmem : π ⟨j, hjlt⟩ ∉ permPrefix π j := by
        rw [mem_permPrefix_iff]
        simp
      rw [permPrefix_succ π j hjlt, Finset.sum_insert hnotmem, ih (Nat.le_of_lt hjlt)]
      simp only [greedyBase, Equiv.symm_apply_apply]
      rw [permPrefix_succ π j hjlt]
      ring
  have hsub : ∀ j : ℕ, j ≤ n → ∀ S : Finset (Fin n),
      ∑ i ∈ S ∩ permPrefix π j, greedyBase f π i ≤ f (S ∩ permPrefix π j) - f ∅ := by
    intro j
    induction j with
    | zero =>
      intro _ S
      simp [permPrefix_zero]
    | succ j ih =>
      intro hj S
      have hjlt : j < n := Nat.lt_of_succ_le hj
      let x := π ⟨j, hjlt⟩
      have hxnot : x ∉ permPrefix π j := by
        rw [mem_permPrefix_iff]
        simp [x]
      have hsucc := permPrefix_succ π j hjlt
      by_cases hxS : x ∈ S
      · have hinter : S ∩ permPrefix π (j + 1) = insert x (S ∩ permPrefix π j) := by
          ext y
          simp only [Finset.mem_inter, hsucc, Finset.mem_insert]
          constructor
          · rintro ⟨hyS, rfl | hyP⟩
            · exact Or.inl rfl
            · exact Or.inr ⟨hyS, hyP⟩
          · rintro (rfl | ⟨hyS, hyP⟩)
            · exact ⟨hxS, Or.inl rfl⟩
            · exact ⟨hyS, Or.inr hyP⟩
        have hxnot' : x ∉ S ∩ permPrefix π j := fun h => hxnot (Finset.mem_inter.mp h).2
        rw [hinter, Finset.sum_insert hxnot']
        have hstep : f (insert x (S ∩ permPrefix π j)) - f (S ∩ permPrefix π j) ≥
            greedyBase f π x := by
          have hun : insert x (S ∩ permPrefix π j) ∪ permPrefix π j = permPrefix π (j + 1) := by
            ext y
            simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_inter, hsucc]
            tauto
          have hint2 : insert x (S ∩ permPrefix π j) ∩ permPrefix π j = S ∩ permPrefix π j := by
            ext y
            simp only [Finset.mem_inter, Finset.mem_insert]
            constructor
            · rintro ⟨rfl | ⟨hyS, hyP⟩, hyP'⟩
              · exact absurd hyP' hxnot
              · exact ⟨hyS, hyP'⟩
            · rintro ⟨hyS, hyP⟩
              exact ⟨Or.inr ⟨hyS, hyP⟩, hyP⟩
          have hsm := hf (insert x (S ∩ permPrefix π j)) (permPrefix π j)
          rw [hun, hint2] at hsm
          simp only [greedyBase, x, Equiv.symm_apply_apply]
          linarith
        have hprev := ih (Nat.le_of_lt hjlt) S
        linarith
      · have hinter : S ∩ permPrefix π (j + 1) = S ∩ permPrefix π j := by
          ext y
          simp only [Finset.mem_inter, hsucc, Finset.mem_insert]
          constructor
          · rintro ⟨hyS, rfl | hyP⟩
            · exact absurd hyS hxS
            · exact ⟨hyS, hyP⟩
          · rintro ⟨hyS, hyP⟩
            exact ⟨hyS, Or.inr hyP⟩
        rw [hinter]
        exact ih (Nat.le_of_lt hjlt) S
  refine ⟨⟨fun S => ?_, ?_⟩, hpref⟩
  · have := hsub n (le_refl n) S
    simpa [permPrefix_n] using this
  · have := hpref n (le_refl n)
    simpa [permPrefix_n] using this

/-! ### Section 2: Block Partition Reduction & Minimizer Bijection -/

lemma expandBlocks_empty {n k : ℕ} (P : BlockPartition n k) :
    expandBlocks P ∅ = ∅ := by
  simp [expandBlocks]

lemma expandBlocks_univ {n k : ℕ} (P : BlockPartition n k) :
    expandBlocks P Finset.univ = Finset.univ := by
  ext i
  simp only [expandBlocks, Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
  exact P.cover i

lemma expandBlocks_union {n k : ℕ} (P : BlockPartition n k) (X Y : Finset (Fin k)) :
    expandBlocks P (X ∪ Y) = expandBlocks P X ∪ expandBlocks P Y := by
  ext i
  simp only [expandBlocks, Finset.mem_biUnion, Finset.mem_union]
  constructor
  · rintro ⟨r, hr | hr, hi⟩
    · exact Or.inl ⟨r, hr, hi⟩
    · exact Or.inr ⟨r, hr, hi⟩
  · rintro (⟨r, hr, hi⟩ | ⟨r, hr, hi⟩)
    · exact ⟨r, Or.inl hr, hi⟩
    · exact ⟨r, Or.inr hr, hi⟩

lemma expandBlocks_inter {n k : ℕ} (P : BlockPartition n k) (X Y : Finset (Fin k)) :
    expandBlocks P (X ∩ Y) = expandBlocks P X ∩ expandBlocks P Y := by
  ext i
  simp only [expandBlocks, Finset.mem_biUnion, Finset.mem_inter]
  constructor
  · rintro ⟨r, ⟨hrX, hrY⟩, hi⟩
    exact ⟨⟨r, hrX, hi⟩, ⟨r, hrY, hi⟩⟩
  · rintro ⟨⟨r₁, hr₁, hi₁⟩, ⟨r₂, hr₂, hi₂⟩⟩
    have hEq : r₁ = r₂ := by
      by_contra hne
      exact Finset.disjoint_left.mp (P.disjoint r₁ r₂ hne) hi₁ hi₂
    subst hEq
    exact ⟨r₁, ⟨hr₁, hr₂⟩, hi₁⟩

lemma expandBlocks_injective {n k : ℕ} (P : BlockPartition n k) :
    Function.Injective (expandBlocks P) := by
  intro X Y hXY
  ext r
  constructor
  · intro hr
    have hmem : P.rep r ∈ expandBlocks P Y := by
      rw [← hXY]
      exact Finset.mem_biUnion.mpr ⟨r, hr, P.rep_mem r⟩
    rcases Finset.mem_biUnion.mp hmem with ⟨r', hr', hrep⟩
    have hEq : r = r' := by
      by_contra hne
      exact Finset.disjoint_left.mp (P.disjoint r r' hne) (P.rep_mem r) hrep
    exact hEq ▸ hr'
  · intro hr
    have hmem : P.rep r ∈ expandBlocks P X := by
      rw [hXY]
      exact Finset.mem_biUnion.mpr ⟨r, hr, P.rep_mem r⟩
    rcases Finset.mem_biUnion.mp hmem with ⟨r', hr', hrep⟩
    have hEq : r = r' := by
      by_contra hne
      exact Finset.disjoint_left.mp (P.disjoint r r' hne) (P.rep_mem r) hrep
    exact hEq ▸ hr'

lemma expandBlocks_constOnBlocks {n k : ℕ} (P : BlockPartition n k) (X : Finset (Fin k)) :
    ConstOnBlocks P (expandBlocks P X) := by
  intro r
  by_cases hr : r ∈ X
  · right
    ext i
    simp only [Finset.mem_inter, expandBlocks, Finset.mem_biUnion]
    exact ⟨fun h => h.2, fun hi => ⟨⟨r, hr, hi⟩, hi⟩⟩
  · left
    ext i
    simp only [Finset.mem_inter, expandBlocks, Finset.mem_biUnion, Finset.notMem_empty, iff_false,
      not_and]
    rintro ⟨r', hr', hi'⟩ hi
    have hEq : r' = r := by
      by_contra hne
      exact Finset.disjoint_left.mp (P.disjoint r' r hne) hi' hi
    exact hr (hEq ▸ hr')

lemma constOnBlocks_iff_exists_expand {n k : ℕ} (P : BlockPartition n k) (S : Finset (Fin n)) :
    ConstOnBlocks P S ↔ ∃ X : Finset (Fin k), S = expandBlocks P X := by
  constructor
  · intro hS
    refine ⟨Finset.univ.filter (fun r : Fin k => P.rep r ∈ S), ?_⟩
    ext i
    simp only [expandBlocks, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hi
      rcases P.cover i with ⟨r, hir⟩
      refine ⟨r, ?_, hir⟩
      rcases hS r with hemp | hfull
      · have : i ∈ S ∩ P.block r := Finset.mem_inter.mpr ⟨hi, hir⟩
        rw [hemp] at this
        exact absurd this (Finset.notMem_empty i)
      · have : P.rep r ∈ S ∩ P.block r := by rw [hfull]; exact P.rep_mem r
        exact (Finset.mem_inter.mp this).1
    · rintro ⟨r, hrep, hir⟩
      rcases hS r with hemp | hfull
      · have : P.rep r ∈ S ∩ P.block r := Finset.mem_inter.mpr ⟨hrep, P.rep_mem r⟩
        rw [hemp] at this
        exact absurd this (Finset.notMem_empty _)
      · have : i ∈ S ∩ P.block r := by rw [hfull]; exact hir
        exact (Finset.mem_inter.mp this).1
  · rintro ⟨X, rfl⟩
    exact expandBlocks_constOnBlocks P X

/-- The induced block function `F(X) = f(⋃_{r ∈ X} C_r)` preserves submodularity. -/
theorem blockFn_submodular {n k : ℕ} (P : BlockPartition n k) {f : Finset (Fin n) → ℝ}
    (hf : IsSubmodular f) : IsSubmodular (blockFn P f) := by
  intro X Y
  simp only [blockFn, expandBlocks_union, expandBlocks_inter]
  exact hf (expandBlocks P X) (expandBlocks P Y)

/-- Under invariant (I2) (every minimizer of `f` is constant on blocks), `expandBlocks P`
is a bijection between minimizers of `F = blockFn P f` and minimizers of `f`, and
`minVal (blockFn P f) = minVal f`. -/
theorem blockFn_minimizers_bijection {n k : ℕ} (P : BlockPartition n k)
    {f : Finset (Fin n) → ℝ}
    (hconst : ∀ S : Finset (Fin n), IsMinimizer f S → ConstOnBlocks P S) :
    minVal (blockFn P f) = minVal f ∧
    (∀ X : Finset (Fin k), IsMinimizer (blockFn P f) X ↔ IsMinimizer f (expandBlocks P X)) ∧
    (∀ S : Finset (Fin n), IsMinimizer f S → ∃! X : Finset (Fin k),
      IsMinimizer (blockFn P f) X ∧ expandBlocks P X = S) := by
  have hmin : minVal (blockFn P f) = minVal f := by
    apply le_antisymm
    · rcases exists_minimizer f with ⟨S, hS, hSval⟩
      rcases (constOnBlocks_iff_exists_expand P S).mp (hconst S hS) with ⟨X, hX⟩
      have hle : minVal (blockFn P f) ≤ blockFn P f X := minVal_le (blockFn P f) X
      simp only [blockFn, ← hX, hSval] at hle
      exact hle
    · rcases exists_minimizer (blockFn P f) with ⟨X, _, hXval⟩
      rw [← hXval]
      exact minVal_le f (expandBlocks P X)
  have hiff : ∀ X : Finset (Fin k),
      IsMinimizer (blockFn P f) X ↔ IsMinimizer f (expandBlocks P X) := by
    intro X
    rw [isMinimizer_iff_eq_minVal, isMinimizer_iff_eq_minVal, hmin]
    rfl
  refine ⟨hmin, hiff, fun S hS => ?_⟩
  rcases (constOnBlocks_iff_exists_expand P S).mp (hconst S hS) with ⟨X, hX⟩
  refine ⟨X, ⟨(hiff X).mpr (hX ▸ hS), hX.symm⟩, ?_⟩
  rintro Y ⟨_, hY⟩
  exact expandBlocks_injective P (hY.trans hX)

end StronglyPolySFM
