module

public import StronglyPolySFM.SpecDefs
public import StronglyPolySFM.TerminationAndDecode
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# StronglyPolySFM.ExecutableProofs

Soundness and exactness theorems for the genuinely computable executable Lean 4 solvers
defined in `StronglyPolySFM.SpecDefs` (`Lean.isNoncomputable == false`):
- `isSubmodularComp_iff`: `isSubmodularComp f = true ↔ IsSubmodularQ f`;
- `minValComp_spec` & `minimizersComp_iff`: exact computable minimum value & minimizer set;
- `pow2AtLeastComp_spec`: exact least-power-of-two doubling search (`x ≤ 2^k` and minimality);
- `floorRatioComp_spec`: exact binary-search floor `⌊T * num / den⌋` using only comparisons
  `a * den ≤ T * num` (Lemma 3 algorithmic certificate!);
- `terminalBirkhoffComp_exact`: soundness & exactness of the computable rational terminal
  Birkhoff decoder (`terminalDecodeComp` / `terminalBirkhoffComp`) matching the real decoder
  `terminalBirkhoffRep` via `Rat.cast` under the terminal hypotheses;
- Concrete finite witness theorem (`concrete_submodular_witnesses`) checking submodularity
  and exact minima on `dirCut3Q`, `endpointRestore3Q`, and `diamondCut3Q`.
  (End-to-end `sfmSolveComp` runs are exercised via concrete `#eval` tests in `check_lean.py`.)
-/

namespace StronglyPolySFM

open scoped BigOperators
open StronglyPolySFM.SpecDefs

/-! ### Soundness of Computable Submodularity & Minimizer Checkers -/

theorem isSubmodularComp_iff {n : ℕ} (f : Finset (Fin n) → ℚ) :
    isSubmodularComp f = true ↔ IsSubmodularQ f := by
  unfold isSubmodularComp IsSubmodularQ
  simp

theorem minValComp_le {n : ℕ} (f : Finset (Fin n) → ℚ) (S : Finset (Fin n)) :
    minValComp f ≤ f S :=
  Finset.min'_le _ _ (Finset.mem_image_of_mem f (Finset.mem_univ S))

theorem exists_minimizerComp {n : ℕ} (f : Finset (Fin n) → ℚ) :
    ∃ S : Finset (Fin n), IsMinimizerQ f S ∧ f S = minValComp f := by
  have hmem : minValComp f ∈ Finset.univ.image f := Finset.min'_mem _ _
  rcases Finset.mem_image.mp hmem with ⟨S, _, hS⟩
  exact ⟨S, fun T => hS.symm ▸ minValComp_le f T, hS⟩

theorem minimizersComp_iff {n : ℕ} (f : Finset (Fin n) → ℚ) (S : Finset (Fin n)) :
    S ∈ minimizersComp f ↔ IsMinimizerQ f S := by
  unfold minimizersComp
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h T; rw [h]; exact minValComp_le f T
  · intro h
    rcases exists_minimizerComp f with ⟨T, _, hT⟩
    exact le_antisymm (hT ▸ h T) (minValComp_le f S)

/-! ### Soundness of Computable Power-of-Two Search (`pow2AtLeastComp`) -/

private lemma pow2Loop_spec (x : ℚ) :
    ∀ (fuel cur : ℕ), 0 < cur → (∃ k : ℕ, cur = 2 ^ k) →
      x ≤ ((cur * 2 ^ fuel : ℕ) : ℚ) →
      (∀ m : ℕ, x ≤ ((2 ^ m : ℕ) : ℚ) → cur ≤ 2 ^ m) →
      (x ≤ (pow2Loop x cur fuel : ℚ) ∧ (∃ k : ℕ, pow2Loop x cur fuel = 2 ^ k) ∧
        (∀ m : ℕ, x ≤ ((2 ^ m : ℕ) : ℚ) → pow2Loop x cur fuel ≤ 2 ^ m)) := by
  intro fuel
  induction fuel with
  | zero =>
    intro cur _ hpow hx hmin
    simp only [pow_zero, mul_one] at hx
    simp only [pow2Loop]
    exact ⟨hx, hpow, hmin⟩
  | succ fuel ih =>
    intro cur hpos hpow hx hmin
    unfold pow2Loop
    split_ifs with hle
    · exact ⟨hle, hpow, hmin⟩
    · push Not at hle
      rcases hpow with ⟨k, rfl⟩
      have hpow' : ∃ k' : ℕ, 2 * 2 ^ k = 2 ^ k' := ⟨k + 1, by rw [pow_succ']⟩
      have hx' : x ≤ (((2 * 2 ^ k) * 2 ^ fuel : ℕ) : ℚ) := by
        have heq : 2 * 2 ^ k * 2 ^ fuel = 2 ^ k * 2 ^ (fuel + 1) := by rw [pow_succ']; ring
        rwa [heq]
      have hmin' : ∀ m : ℕ, x ≤ ((2 ^ m : ℕ) : ℚ) → 2 * 2 ^ k ≤ 2 ^ m := by
        intro m hm
        have hltQ : ((2 ^ k : ℕ) : ℚ) < ((2 ^ m : ℕ) : ℚ) := lt_of_lt_of_le hle hm
        have hltN : 2 ^ k < 2 ^ m := by exact_mod_cast hltQ
        have hkm : k < m := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp hltN
        calc 2 * 2 ^ k = 2 ^ (k + 1) := (pow_succ' 2 k).symm
          _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hkm
      exact ih (2 * 2 ^ k) (by positivity) hpow' hx' hmin'

theorem pow2AtLeastComp_spec (x : ℚ) :
    x ≤ (pow2AtLeastComp x : ℚ) ∧ (∃ k : ℕ, pow2AtLeastComp x = 2 ^ k) ∧
    (∀ m : ℕ, x ≤ ((2 ^ m : ℕ) : ℚ) → pow2AtLeastComp x ≤ 2 ^ m) := by
  unfold pow2AtLeastComp
  split_ifs with hx1
  · exact ⟨hx1, ⟨0, by norm_num⟩, fun m _ => Nat.one_le_two_pow⟩
  · push Not at hx1
    have hceil_pos : 0 < Int.ceil x := Int.ceil_pos.mpr (by linarith)
    let b := (Int.ceil x).toNat
    have hb : x ≤ (b : ℚ) := by
      have h1 : (b : ℤ) = Int.ceil x := Int.toNat_of_nonneg (le_of_lt hceil_pos)
      have h2 : x ≤ (Int.ceil x : ℚ) := Int.le_ceil x
      exact_mod_cast (by rwa [← h1] at h2 : x ≤ ((b : ℤ) : ℚ))
    have h2b : b ≤ 2 ^ (b + 1) := by
      have hlt := Nat.lt_two_pow_self (n := b)
      have hle : 2 ^ b ≤ 2 ^ (b + 1) := Nat.pow_le_pow_right (by norm_num) (Nat.le_succ b)
      omega
    have hxpow : x ≤ ((1 * 2 ^ (b + 1) : ℕ) : ℚ) := by
      rw [one_mul]
      exact le_trans hb (by exact_mod_cast h2b)
    exact pow2Loop_spec x (b + 1) 1 one_pos ⟨0, rfl⟩ hxpow (fun m _ => Nat.one_le_two_pow)

/-! ### Soundness of Computable Comparison-Only Floor Binary Search (`floorRatioComp`) -/

private lemma binSearchFloorLoop_spec (num den : ℚ) (T : ℕ) :
    ∀ (fuel lo hi : ℕ),
      lo < hi → hi - lo ≤ fuel + 1 →
      (lo : ℚ) * den ≤ (T : ℚ) * num →
      (T : ℚ) * num < (hi : ℚ) * den →
      let a := binSearchFloorLoop num den T lo hi fuel
      (a : ℚ) * den ≤ (T : ℚ) * num ∧ (T : ℚ) * num < ((a + 1 : ℕ) : ℚ) * den := by
  intro fuel
  induction fuel with
  | zero =>
    intro lo hi hlt hdiff hlo hhi
    have heq : hi = lo + 1 := by omega
    subst heq
    exact ⟨hlo, hhi⟩
  | succ fuel ih =>
    intro lo hi hlt hdiff hlo hhi
    unfold binSearchFloorLoop
    split_ifs with hstop
    · have heq : hi = lo + 1 := by omega
      subst heq; exact ⟨hlo, hhi⟩
    · dsimp only
      split_ifs with hcmp
      · let mid := (lo + hi) / 2
        have hmid_lt : mid < hi := by omega
        exact ih mid hi hmid_lt (by omega) hcmp hhi
      · let mid := (lo + hi) / 2
        have hmid_gt : lo < mid := by omega
        push Not at hcmp
        exact ih lo mid hmid_gt (by omega) hlo hcmp

/-- Lemma 3 algorithmic certificate: `floorRatioComp num den T` computes the exact integer
`a = ⌊T * num / den⌋ ∈ {0, ..., T}` using ONLY comparisons of the form `mid * den ≤ T * num`. -/
theorem floorRatioComp_spec {num den : ℚ} (hnum0 : 0 ≤ num) (hden : 0 < den)
    (hle : num ≤ den) (T : ℕ) :
    let a := floorRatioComp num den T
    a ≤ T ∧
    (a : ℚ) * den ≤ (T : ℚ) * num ∧
    (T : ℚ) * num < ((a + 1 : ℕ) : ℚ) * den ∧
    (a : ℤ) = Int.floor ((T : ℚ) * num / den) := by
  have h0 : ((0 : ℕ) : ℚ) * den ≤ (T : ℚ) * num := by simp; positivity
  have htop : (T : ℚ) * num < ((T + 1 : ℕ) : ℚ) * den := by
    push_cast
    have h1 : (T : ℚ) * num ≤ (T : ℚ) * den := mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg T)
    linarith
  have hspec := binSearchFloorLoop_spec num den T (T + 2) 0 (T + 1) (Nat.zero_lt_succ T) (by omega) h0 htop
  dsimp only [floorRatioComp]
  set a := binSearchFloorLoop num den T 0 (T + 1) (T + 2)
  have hleT : a ≤ T := by
    by_contra hgt
    push Not at hgt
    have h1 : ((T + 1 : ℕ) : ℚ) * den ≤ (a : ℚ) * den :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hgt) (le_of_lt hden)
    linarith [hspec.1]
  have hfloor : (a : ℤ) = Int.floor ((T : ℚ) * num / den) := by
    symm
    rw [Int.floor_eq_iff]
    refine ⟨?_, ?_⟩
    · rw [le_div_iff₀ hden]; exact_mod_cast hspec.1
    · rw [div_lt_iff₀ hden]; exact_mod_cast hspec.2
  exact ⟨hleT, hspec.1, hspec.2, hfloor⟩

/-! ### Exactness of Computable Terminal Birkhoff Decoder (`terminalBirkhoffComp`) -/

private lemma cast_min_range_eq {k : ℕ} (F : Finset (Fin k) → ℚ) :
    ((((Finset.range (k + 1)).image (fun j => F (stdPrefix k j))).min'
      ⟨F (stdPrefix k 0), Finset.mem_image_of_mem _ (Finset.mem_range.mpr (Nat.zero_lt_succ k))⟩ : ℚ) : ℝ) =
    chainMin (fun X => (F X : ℝ)) := by
  let sQ := (Finset.range (k + 1)).image (fun j => F (stdPrefix k j))
  let hneQ : sQ.Nonempty := ⟨F (stdPrefix k 0), Finset.mem_image_of_mem _ (Finset.mem_range.mpr (Nat.zero_lt_succ k))⟩
  apply le_antisymm
  · rcases exists_prefix_eq_chainMin (fun X => (F X : ℝ)) with ⟨j, hj, hFj⟩
    rw [← hFj]
    exact_mod_cast Finset.min'_le sQ (F (stdPrefix k j))
      (Finset.mem_image_of_mem _ (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)))
  · rcases Finset.mem_image.mp (Finset.min'_mem sQ hneQ) with ⟨j, hj, hFj⟩
    rw [← hFj]
    exact chainMin_le_prefix (fun X => (F X : ℝ)) j (Nat.le_of_lt_succ (Finset.mem_range.mp hj))

/-- The computable rational Birkhoff decoder `terminalBirkhoffComp` agrees identically
with the real analytic decoder `terminalBirkhoffRep` on `f ↦ (f · : ℝ)`, and therefore
characterizes ALL minimizers of any rational submodular function `f` whenever `S = 0`! -/
theorem terminalBirkhoffComp_exact {n k : ℕ} (hk : 1 ≤ k) (P : BlockPartition n k)
    {f : Finset (Fin n) → ℚ} (hf : IsSubmodularQ f)
    (hconst : ∀ S : Finset (Fin n), IsMinimizerQ f S → ConstOnBlocks P S)
    (hS : totalPrefixExcess (blockFn P (fun S => (f S : ℝ))) = 0) :
    ∀ S : Finset (Fin n),
      IsMinimizerQ f S ↔
        satisfiesBirkhoffBool (terminalBirkhoffComp hk P f) S = true := by
  let fR : Finset (Fin n) → ℝ := fun S => (f S : ℝ)
  have hfR : IsSubmodular fR := fun A B => by
    change ((f (A ∪ B) : ℝ) + (f (A ∩ B) : ℝ)) ≤ (f A : ℝ) + (f B : ℝ)
    exact_mod_cast hf A B
  have hmin_iff : ∀ S : Finset (Fin n), IsMinimizerQ f S ↔ IsMinimizer fR S := fun S => by
    constructor
    · intro h T; exact Rat.cast_le.mpr (h T)
    · intro h T; exact Rat.cast_le.mp (h T)
  have hconstR : ∀ S : Finset (Fin n), IsMinimizer fR S → ConstOnBlocks P S :=
    fun S hS => hconst S ((hmin_iff S).mpr hS)
  let FQ : Finset (Fin k) → ℚ := fun X => f (expandBlocks P X)
  let cQ := ((Finset.range (k + 1)).image (fun j => FQ (stdPrefix k j))).min'
    ⟨FQ (stdPrefix k 0), Finset.mem_image_of_mem _ (Finset.mem_range.mpr (Nat.zero_lt_succ k))⟩
  have hmin_eq : (cQ : ℝ) = chainMin (blockFn P fR) := cast_min_range_eq FQ
  have hlt_iff : ∀ X : Finset (Fin k), cQ < FQ X ↔ chainMin (blockFn P fR) < blockFn P fR X := by
    intro X
    rw [← hmin_eq]
    exact Rat.cast_lt.symm
  -- Show `terminalDecodeComp FQ = terminalDecodeBlocks (blockFn P fR)`
  have hdec_eq : terminalDecodeComp FQ = terminalDecodeBlocks (blockFn P fR) := by
    let stepQ : Fin k → (Fin k → Finset (Fin k)) → Fin k → Finset (Fin k) :=
      fun j R i =>
        if j.val < i.val then
          if cQ < FQ (stdPrefix k j.val ∪ R i) then insert j (R i) else R i
        else R i
    have hstep_eq : ∀ s : ℕ,
        terminalDecodeComp.go stepQ s = decodeFrom (blockFn P fR) (chainMin (blockFn P fR)) s := by
      intro s
      induction s with
      | zero => rfl
      | succ s ih =>
        unfold terminalDecodeComp.go decodeFrom
        rw [ih]
        split_ifs with hgt
        · funext i
          dsimp only [stepQ, decodeStepR]
          simp only [hlt_iff]
        · rfl
    exact hstep_eq (k - 1)
  have hrep_eq : terminalBirkhoffComp hk P f = terminalBirkhoffRep hk P (blockFn P fR) := by
    unfold terminalBirkhoffComp terminalBirkhoffRep
    change BirkhoffRep.mk _ _ _ = BirkhoffRep.mk _ _ _
    congr 1
    · change (if cQ < FQ ∅ then _ else _) = _; simp only [hlt_iff]
    · change (if cQ < FQ Finset.univ then _ else _) = _; simp only [hlt_iff]
    · funext u
      cases findBlock P u with
      | none => rfl
      | some r => exact congrArg (expandBlocks P) (congrFun hdec_eq r)
  intro S
  rw [hmin_iff S, satisfiesBirkhoffBool, decide_eq_true_eq, hrep_eq]
  have hdec := prop_decode hk P hfR hconstR hS
  exact hdec.1 ▸ hdec.2.1 S

/-! ### Concrete Computable Finite Witnesses (Verified by Kernel Reduction!) -/

/-- Example 4 concrete 3-element rational directed cut (`W = 2^32`). -/
def dirCut3Q (S : Finset (Fin 3)) : ℚ :=
  if (0 : Fin 3) ∈ S ∧ (1 : Fin 3) ∉ S then ((2 ^ 32 : ℕ) : ℚ) else 0

/-- Simultaneous endpoint restoration test case from `verify.py` (line 687):
`f(S) = 1_{0 ∉ S} + 1_{1 ∈ S}` on `Fin 3`, where `0` is forced-in and `1` is forced-out. -/
def endpointRestore3Q (S : Finset (Fin 3)) : ℚ :=
  (if (0 : Fin 3) ∉ S then 1 else 0) + (if (1 : Fin 3) ∈ S then 1 else 0)

/-- Concrete non-trivial 3-element submodular cut+modular test case. -/
def diamondCut3Q (S : Finset (Fin 3)) : ℚ :=
  (if (0 : Fin 3) ∈ S ∧ (1 : Fin 3) ∉ S then 5 else 0) +
  (if (1 : Fin 3) ∈ S ∧ (2 : Fin 3) ∉ S then 7 else 0) -
  (if (0 : Fin 3) ∈ S then 2 else 0) +
  (if (2 : Fin 3) ∈ S then 1 else 0)

theorem concrete_submodular_witnesses :
    isSubmodularComp dirCut3Q = true ∧
    isSubmodularComp endpointRestore3Q = true ∧
    isSubmodularComp diamondCut3Q = true ∧
    minValComp dirCut3Q = 0 ∧
    minValComp endpointRestore3Q = 0 ∧
    minValComp diamondCut3Q = -1 := by
  have h1 : IsSubmodularQ dirCut3Q := by
    intro A B
    unfold dirCut3Q
    by_cases h0A : (0 : Fin 3) ∈ A <;> by_cases h1A : (1 : Fin 3) ∈ A <;>
    by_cases h0B : (0 : Fin 3) ∈ B <;> by_cases h1B : (1 : Fin 3) ∈ B <;>
    simp [h0A, h1A, h0B, h1B, Finset.mem_union, Finset.mem_inter]
  have h2 : IsSubmodularQ endpointRestore3Q := by
    intro A B
    unfold endpointRestore3Q
    by_cases h0A : (0 : Fin 3) ∈ A <;> by_cases h1A : (1 : Fin 3) ∈ A <;>
    by_cases h0B : (0 : Fin 3) ∈ B <;> by_cases h1B : (1 : Fin 3) ∈ B <;>
    simp [h0A, h1A, h0B, h1B, Finset.mem_union, Finset.mem_inter] <;> norm_num
  have h3 : IsSubmodularQ diamondCut3Q := by
    intro A B
    unfold diamondCut3Q
    by_cases h0A : (0 : Fin 3) ∈ A <;> by_cases h1A : (1 : Fin 3) ∈ A <;> by_cases h2A : (2 : Fin 3) ∈ A <;>
    by_cases h0B : (0 : Fin 3) ∈ B <;> by_cases h1B : (1 : Fin 3) ∈ B <;> by_cases h2B : (2 : Fin 3) ∈ B <;>
    simp [h0A, h1A, h2A, h0B, h1B, h2B, Finset.mem_union, Finset.mem_inter] <;> norm_num
  have hm1 : minValComp dirCut3Q = 0 := by
    apply le_antisymm
    · have := minValComp_le dirCut3Q ∅
      simpa [dirCut3Q] using this
    · rcases exists_minimizerComp dirCut3Q with ⟨S, _, hS⟩
      rw [← hS]; unfold dirCut3Q; split_ifs <;> norm_num
  have hm2 : minValComp endpointRestore3Q = 0 := by
    apply le_antisymm
    · have := minValComp_le endpointRestore3Q {(0 : Fin 3)}
      simpa [endpointRestore3Q] using this
    · rcases exists_minimizerComp endpointRestore3Q with ⟨S, _, hS⟩
      rw [← hS]; unfold endpointRestore3Q; split_ifs <;> norm_num
  have hm3 : minValComp diamondCut3Q = -1 := by
    apply le_antisymm
    · have := minValComp_le diamondCut3Q Finset.univ
      simp [diamondCut3Q] at this; linarith
    · rcases exists_minimizerComp diamondCut3Q with ⟨S, _, hS⟩
      rw [← hS]; unfold diamondCut3Q
      by_cases h0 : (0 : Fin 3) ∈ S <;> by_cases h1 : (1 : Fin 3) ∈ S <;> by_cases h2 : (2 : Fin 3) ∈ S <;>
      simp [h0, h1, h2] <;> norm_num
  exact ⟨(isSubmodularComp_iff _).mpr h1, (isSubmodularComp_iff _).mpr h2,
    (isSubmodularComp_iff _).mpr h3, hm1, hm2, hm3⟩

end StronglyPolySFM
