module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Int.Basic
public import Mathlib.Data.Rat.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Data.Nat.Log
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

@[expose] public section

/-!
# StronglyPolySFM.Defs

Pure mathematical definitions for the Lean 4 formalization of
*Deterministic Near-Linear Adaptive Depth for Strongly Polynomial Submodular Minimization*
(v1.1.0, `10.5281/zenodo.25540655`).

**Pure-Specification Import Firewall**: This module imports ONLY Mathlib (zero proof
modules). All core definitions used by `StronglyPolySFM.SpecGate` live here and in
`StronglyPolySFM.SpecDefs`.
-/

namespace StronglyPolySFM

open scoped BigOperators Matrix

/-! ### Section 1: Submodular Functions, Minimizers, Ring Families & Base Polyhedron -/

/-- A real-valued set function `f : 2^{Fin n} → ℝ` is submodular if
`f (A ∪ B) + f (A ∩ B) ≤ f A + f B` for all `A, B ⊆ Fin n`. -/
def IsSubmodular {n : ℕ} (f : Finset (Fin n) → ℝ) : Prop :=
  ∀ A B : Finset (Fin n), f (A ∪ B) + f (A ∩ B) ≤ f A + f B

/-- A rational-valued set function `f : 2^{Fin n} → ℚ` is submodular. -/
def IsSubmodularQ {n : ℕ} (f : Finset (Fin n) → ℚ) : Prop :=
  ∀ A B : Finset (Fin n), f (A ∪ B) + f (A ∩ B) ≤ f A + f B

/-- `S` is a global minimizer of `f : 2^{Fin n} → ℝ`. -/
def IsMinimizer {n : ℕ} (f : Finset (Fin n) → ℝ) (S : Finset (Fin n)) : Prop :=
  ∀ T : Finset (Fin n), f S ≤ f T

/-- `S` is a global minimizer of `f : 2^{Fin n} → ℚ`. -/
def IsMinimizerQ {n : ℕ} (f : Finset (Fin n) → ℚ) (S : Finset (Fin n)) : Prop :=
  ∀ T : Finset (Fin n), f S ≤ f T

/-- The exact minimum value `min_{S ⊆ Fin n} f(S)` of a real-valued set function. -/
noncomputable def minVal {n : ℕ} (f : Finset (Fin n) → ℝ) : ℝ :=
  (Finset.univ.image f).min' ⟨f ∅, Finset.mem_image_of_mem f (Finset.mem_univ ∅)⟩

/-- A ring family (distributive sublattice of `2^{Fin n}`) is closed under union and intersection. -/
def IsRingFamily {n : ℕ} (F : Set (Finset (Fin n))) : Prop :=
  ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F ∧ A ∩ B ∈ F

/-- The indicator vector `χ_S ∈ {0, 1}^n` of a subset `S ⊆ Fin n`. -/
def chi {n : ℕ} (S : Finset (Fin n)) : Fin n → ℝ :=
  fun i => if i ∈ S then 1 else 0

/-- The rational indicator vector `χ_S ∈ {0, 1}^n` of a subset `S ⊆ Fin n`. -/
def chiQ {n : ℕ} (S : Finset (Fin n)) : Fin n → ℚ :=
  fun i => if i ∈ S then 1 else 0

/-- The Edmonds base polyhedron `B(f) ⊆ ℝ^n` (shifted by `f ∅` so `f ∅ = 0` is not required). -/
def basePolyhedron {n : ℕ} (f : Finset (Fin n) → ℝ) : Set (Fin n → ℝ) :=
  {x | (∀ S : Finset (Fin n), ∑ i ∈ S, x i ≤ f S - f ∅) ∧
       (∑ i : Fin n, x i = f Finset.univ - f ∅)}

/-- Prefix of the first `j` elements under a permutation `π : Equiv.Perm (Fin n)`. -/
def permPrefix {n : ℕ} (π : Equiv.Perm (Fin n)) (j : ℕ) : Finset (Fin n) :=
  (Finset.univ.filter (fun r : Fin n => r.val < j)).image π

/-- Edmonds' greedy base vector associated to permutation `π`. -/
def greedyBase {n : ℕ} (f : Finset (Fin n) → ℝ) (π : Equiv.Perm (Fin n)) : Fin n → ℝ :=
  fun i => f (permPrefix π ((π.symm i).val + 1)) - f (permPrefix π (π.symm i).val)

/-! ### Section 2: Block Partitions, Induced Block Function & Prefix Cuts -/

/-- A partition of `Fin n` into `k` nonempty pairwise disjoint blocks with designated
representatives `rep r ∈ block r`. -/
structure BlockPartition (n k : ℕ) where
  block : Fin k → Finset (Fin n)
  rep : Fin k → Fin n
  rep_mem : ∀ r : Fin k, rep r ∈ block r
  disjoint : ∀ r₁ r₂ : Fin k, r₁ ≠ r₂ → Disjoint (block r₁) (block r₂)
  cover : ∀ i : Fin n, ∃ r : Fin k, i ∈ block r

/-- Initial singleton partition of `Fin n` into `n` blocks. -/
def singletonPartition (n : ℕ) : BlockPartition n n where
  block r := {r}
  rep r := r
  rep_mem r := Finset.mem_singleton_self r
  disjoint _ _ h := Finset.disjoint_singleton.mpr h
  cover i := ⟨i, Finset.mem_singleton_self i⟩

/-- Expand a block subset `X ⊆ Fin k` back to a ground-set subset `⋃_{r ∈ X} C_r ⊆ Fin n`. -/
def expandBlocks {n k : ℕ} (P : BlockPartition n k) (X : Finset (Fin k)) : Finset (Fin n) :=
  X.biUnion P.block

/-- The induced block submodular function `F(X) = f(⋃_{r ∈ X} C_r)`. -/
def blockFn {n k : ℕ} (P : BlockPartition n k) (f : Finset (Fin n) → ℝ)
    (X : Finset (Fin k)) : ℝ :=
  f (expandBlocks P X)

/-- A ground-set subset `S ⊆ Fin n` is constant on every block of `P`. -/
def ConstOnBlocks {n k : ℕ} (P : BlockPartition n k) (S : Finset (Fin n)) : Prop :=
  ∀ r : Fin k, S ∩ P.block r = ∅ ∨ S ∩ P.block r = P.block r

/-- Partition `P'` coarsens `P` if every block of `P` is contained in some block of `P'`. -/
def Coarsens {n k k' : ℕ} (P : BlockPartition n k) (P' : BlockPartition n k') : Prop :=
  ∀ r : Fin k, ∃ r' : Fin k', P.block r ⊆ P'.block r'

/-- Standard prefix `P_j = {0, ..., j-1} ⊆ Fin k` for `0 ≤ j ≤ k`. -/
def stdPrefix (k : ℕ) (j : ℕ) : Finset (Fin k) :=
  Finset.univ.filter (fun r : Fin k => r.val < j)

/-- Minimum of `F` over the `k + 1` standard prefixes `P_0, ..., P_k`. -/
noncomputable def chainMin {k : ℕ} (F : Finset (Fin k) → ℝ) : ℝ :=
  ((Finset.range (k + 1)).image (fun j => F (stdPrefix k j))).min'
    ⟨F (stdPrefix k 0), Finset.mem_image_of_mem _ (Finset.mem_range.mpr (Nat.zero_lt_succ k))⟩

/-- Endpoint-lowered excess function `h(X)` from Section 2: `0` at `∅` and `Finset.univ`,
and `F(X) - chainMin F` on all proper nonempty block subsets. -/
noncomputable def endpointLowered {k : ℕ} (F : Finset (Fin k) → ℝ)
    (X : Finset (Fin k)) : ℝ :=
  if X = ∅ ∨ X = Finset.univ then 0 else F X - chainMin F

/-- Prefix excess `h_j = h(P_j)` for `0 ≤ j ≤ k`. -/
noncomputable def prefixExcess {k : ℕ} (F : Finset (Fin k) → ℝ) (j : ℕ) : ℝ :=
  endpointLowered F (stdPrefix k j)

/-- Greedy margin `g_j = h_{j+1} - h_j` for `j : Fin k`. -/
noncomputable def greedyMargin {k : ℕ} (F : Finset (Fin k) → ℝ) (j : Fin k) : ℝ :=
  prefixExcess F (j.val + 1) - prefixExcess F j.val

/-- Total proper-prefix excess `S = ∑_{j=1}^{k-1} h_j`. -/
noncomputable def totalPrefixExcess {k : ℕ} (F : Finset (Fin k) → ℝ) : ℝ :=
  ∑ j ∈ Finset.Ico 1 k, prefixExcess F j

/-- Representative difference vector `d_j = e_{p_j} - e_{p_{j+1}}` for `0 ≤ j < k - 1`. -/
def repDiff {n k : ℕ} (P : BlockPartition n k) (j : ℕ) (hj : j + 1 < k) : Fin n → ℝ :=
  Pi.single (P.rep ⟨j, Nat.lt_of_succ_lt hj⟩) 1 - Pi.single (P.rep ⟨j + 1, hj⟩) 1

/-- Unrounded lifted cut direction `b_0 = (1 / (2 S)) ∑_{j=0}^{k-1} g_j e_{p_j}`. -/
noncomputable def unroundedCut {n k : ℕ} (P : BlockPartition n k)
    (F : Finset (Fin k) → ℝ) : Fin n → ℝ :=
  fun r => (1 / (2 * totalPrefixExcess F)) *
    ∑ j : Fin k, greedyMargin F j * ((Pi.single (P.rep j) (1 : ℝ) : Fin n → ℝ) r)

/-- Rounded short dyadic cut vector `b = (1/2) ∑_{j=1}^{k-1} (⌊T h_j / S⌋ / T) (e_{p_{j-1}} - e_{p_j})`. -/
noncomputable def roundedCut {n k : ℕ} (P : BlockPartition n k)
    (F : Finset (Fin k) → ℝ) (T : ℕ) : Fin n → ℝ :=
  fun r => (1 / 2 : ℝ) * ∑ j : Fin (k - 1),
    ((Int.floor ((T : ℝ) * prefixExcess F (j.val + 1) / totalPrefixExcess F) : ℝ) / (T : ℝ)) *
      ((Pi.single (P.rep ⟨j.val, by omega⟩) (1 : ℝ) : Fin n → ℝ) r -
       (Pi.single (P.rep ⟨j.val + 1, by omega⟩) (1 : ℝ) : Fin n → ℝ) r)

/-! ### Section 3: Polytope, Absolute Constants, Hybrid Barrier & Certified Centers -/

/-- Absolute hybrid barrier weight `λ = 1/16`. -/
noncomputable def lam : ℝ := 1 / 16

/-- Certification tolerance `τ = 2^{-16}`. -/
noncomputable def tau : ℝ := 1 / 65536

/-- Separation perturbation radius `η = 2^{-16}`. -/
noncomputable def eta : ℝ := 1 / 65536

/-- Outer Dikin radius `B = 64 m`. -/
def outerB (m : ℕ) : ℝ := 64 * (m : ℝ)

/-- Tree weight budget `D(n) = n^2 · 16^{⌈log_2 n⌉ + 1}`. -/
def sepD (n : ℕ) : ℕ := n ^ 2 * 16 ^ (Nat.clog 2 n + 1)

/-- Separation margin `δ(n, m) = η / (32 n B^2 D^2)`. -/
noncomputable def sepDelta (n m : ℕ) : ℝ :=
  eta / (32 * (n : ℝ) * (outerB m) ^ 2 * (sepD n : ℝ) ^ 2)

/-- A localization polytope `K = {y ∈ ℝ^n : a_iᵀ y ≤ ρ_i, 1 ≤ i ≤ m}` retaining the
`2n` unit-cube inequalities `± e_rᵀ y ≤ 1` in its first `2n` rows. -/
structure Polytope (n m : ℕ) where
  a : Fin m → Fin n → ℝ
  rho : Fin m → ℝ
  rho_pos : ∀ i : Fin m, 0 < rho i
  l1_le_one : ∀ i : Fin m, ∑ r : Fin n, |a i r| ≤ 1
  cube_ge : 2 * n ≤ m
  cube_pos : ∀ r : Fin n,
    a ⟨2 * r.val, by omega⟩ = Pi.single r 1 ∧ rho ⟨2 * r.val, by omega⟩ = 1
  cube_neg : ∀ r : Fin n,
    a ⟨2 * r.val + 1, by omega⟩ = Pi.single r (-1) ∧ rho ⟨2 * r.val + 1, by omega⟩ = 1

/-- Closed polytope membership `y ∈ K`. -/
def InPolytope {n m : ℕ} (K : Polytope n m) (y : Fin n → ℝ) : Prop :=
  ∀ i : Fin m, dotProduct (K.a i) y ≤ K.rho i

/-- Strict interior membership `y ∈ int(K)`. -/
def InIntPolytope {n m : ℕ} (K : Polytope n m) (y : Fin n → ℝ) : Prop :=
  ∀ i : Fin m, dotProduct (K.a i) y < K.rho i

/-- Invariant (I2): every minimizer `S_*` of `f` has `χ_{S_*} ∈ K` and is constant on blocks. -/
def InvMin {n m k : ℕ} (K : Polytope n m) (P : BlockPartition n k)
    (f : Finset (Fin n) → ℝ) : Prop :=
  ∀ S : Finset (Fin n), IsMinimizer f S → InPolytope K (chi S) ∧ ConstOnBlocks P S

/-- Initial cube polytope `[-1, 1]^n` with `2n` rows. -/
def cubePolytope (n : ℕ) : Polytope n (2 * n) where
  a i :=
    if i.val % 2 = 0 then Pi.single ⟨i.val / 2, by omega⟩ 1
    else Pi.single ⟨i.val / 2, by omega⟩ (-1)
  rho _ := 1
  rho_pos _ := one_pos
  l1_le_one i := by
    split_ifs
    · simp [Pi.single_apply, apply_ite abs]
    · simp [Pi.single_apply, apply_ite abs]
  cube_ge := le_refl (2 * n)
  cube_pos r := by
    refine ⟨?_, rfl⟩
    have hmod : (2 * r.val) % 2 = 0 := by omega
    have hdiv : (2 * r.val) / 2 = r.val := by omega
    simp [hmod, hdiv]
  cube_neg r := by
    refine ⟨?_, rfl⟩
    have hdiv : (2 * r.val + 1) / 2 = r.val := by omega
    simp [hdiv]

/-- Inserting a new linear inequality `bᵀ y ≤ ρ` with `ρ > 0` and `‖b‖_1 ≤ 1` into `K`. -/
def insertRow {n m : ℕ} (K : Polytope n m) (b : Fin n → ℝ) (ρ : ℝ)
    (hρ : 0 < ρ) (hb : ∑ r : Fin n, |b r| ≤ 1) : Polytope n (m + 1) where
  a := Fin.snoc K.a b
  rho := Fin.snoc K.rho ρ
  rho_pos i := by
    refine Fin.lastCases ?_ ?_ i
    · simpa using hρ
    · intro j; simpa using K.rho_pos j
  l1_le_one i := by
    refine Fin.lastCases ?_ ?_ i
    · simpa using hb
    · intro j; simpa using K.l1_le_one j
  cube_ge := Nat.le_succ_of_le K.cube_ge
  cube_pos r := by
    have h1 : (⟨2 * r.val, by have := K.cube_ge; omega⟩ : Fin (m + 1)) =
        Fin.castSucc ⟨2 * r.val, by have := K.cube_ge; omega⟩ := rfl
    rw [h1, Fin.snoc_castSucc, Fin.snoc_castSucc]
    exact K.cube_pos r
  cube_neg r := by
    have h1 : (⟨2 * r.val + 1, by have := K.cube_ge; omega⟩ : Fin (m + 1)) =
        Fin.castSucc ⟨2 * r.val + 1, by have := K.cube_ge; omega⟩ := rfl
    rw [h1, Fin.snoc_castSucc, Fin.snoc_castSucc]
    exact K.cube_neg r

/-- Slack `s_i(z) = ρ_i - a_iᵀ z`. -/
def slack {n m : ℕ} (K : Polytope n m) (z : Fin n → ℝ) (i : Fin m) : ℝ :=
  K.rho i - dotProduct (K.a i) z

/-- Scaled constraint matrix `A(z)_{i, r} = a_{i, r} / s_i(z)`. -/
noncomputable def scaledA {n m : ℕ} (K : Polytope n m) (z : Fin n → ℝ) : Matrix (Fin m) (Fin n) ℝ :=
  fun i r => K.a i r / slack K z i

/-- Local metric matrix `H(z) = A(z)ᵀ A(z)`. -/
noncomputable def metricH {n m : ℕ} (K : Polytope n m) (z : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  (scaledA K z)ᵀ * scaledA K z

/-- Leverage projection matrix `Π(z) = A(z) H(z)⁻¹ A(z)ᵀ`. -/
noncomputable def projPi {n m : ℕ} (K : Polytope n m) (z : Fin n → ℝ) :
    Matrix (Fin m) (Fin m) ℝ :=
  scaledA K z * (metricH K z)⁻¹ * (scaledA K z)ᵀ

/-- Leverage score `ℓ_i(z) = Π(z)_{i, i}`. -/
noncomputable def lev {n m : ℕ} (K : Polytope n m) (z : Fin n → ℝ) (i : Fin m) : ℝ :=
  projPi K z i i

/-- Barrier gradient `∇Ψ(z) = A(z)ᵀ (ℓ(z) + λ 1)`. -/
noncomputable def gradPsi {n m : ℕ} (K : Polytope n m) (z : Fin n → ℝ) : Fin n → ℝ :=
  (scaledA K z)ᵀ.mulVec (fun i => lev K z i + lam)

/-- Normalized hybrid barrier `Ψ(z) = (1/2) log det H(z) - λ ∑_i log (s_i(z) / ρ_i)`. -/
noncomputable def psi {n m : ℕ} (K : Polytope n m) (z : Fin n → ℝ) : ℝ :=
  (1 / 2 : ℝ) * Real.log (metricH K z).det -
    lam * ∑ i : Fin m, Real.log (slack K z i / K.rho i)

/-- Barrier minimum `Φ(K) = inf_{y ∈ int(K)} Ψ(y)`. -/
noncomputable def phiMin {n m : ℕ} (K : Polytope n m) : ℝ :=
  sInf (psi K '' {y : Fin n → ℝ | InIntPolytope K y})

/-- Squared local dual norm `‖v‖_{H(z)⁻¹}^2 = vᵀ H(z)⁻¹ v`. -/
noncomputable def invMetricSq {n m : ℕ} (K : Polytope n m) (z : Fin n → ℝ)
    (v : Fin n → ℝ) : ℝ :=
  dotProduct v ((metricH K z)⁻¹.mulVec v)

/-- Squared local primal norm `‖v‖_{H(z)}^2 = vᵀ H(z) v`. -/
noncomputable def metricSq {n m : ℕ} (K : Polytope n m) (z : Fin n → ℝ) (v : Fin n → ℝ) : ℝ :=
  dotProduct v ((metricH K z).mulVec v)

/-- Local primal norm `‖v‖_{H(z)} = √(vᵀ H(z) v)`. -/
noncomputable def metricNorm {n m : ℕ} (K : Polytope n m) (z : Fin n → ℝ)
    (v : Fin n → ℝ) : ℝ :=
  Real.sqrt (metricSq K z v)

/-- Certified center (Definition 4): `z ∈ int(K)` with `‖∇Ψ(z)‖_{H(z)⁻¹}^2 ≤ τ^2`. -/
def IsCertifiedCenter {n m : ℕ} (K : Polytope n m) (z : Fin n → ℝ) : Prop :=
  InIntPolytope K z ∧ invMetricSq K z (gradPsi K z) ≤ tau ^ 2

/-- Positive barrier score `Q_K(y) = (det H(y))^8 ∏_i (ρ_i / s_i(y)) = exp(16 Ψ(y))`
(exact rational whenever `K` and `y` have rational entries). -/
noncomputable def scoreQ {n m : ℕ} (K : Polytope n m) (y : Fin n → ℝ) : ℝ :=
  ((metricH K y).det) ^ 8 * ∏ i : Fin m, (K.rho i / slack K y i)

/-- Scalar auxiliary function `φ(s) = -log(1 - s) - s` (Section 5). -/
noncomputable def phiAux (s : ℝ) : ℝ := -Real.log (1 - s) - s

/-- Scalar auxiliary function `L(t) = t - log(1 + t)` (Section 5). -/
noncomputable def LAux (t : ℝ) : ℝ := t - Real.log (1 + t)

/-- Minimum right-hand side `ρ_min = min_i ρ_i` for nonempty row sets (`m > 0`). -/
noncomputable def rhoMin {n m : ℕ} (K : Polytope n m) (hm : 0 < m) : ℝ :=
  (Finset.univ.image K.rho).min'
    ⟨K.rho ⟨0, hm⟩, Finset.mem_image_of_mem K.rho (Finset.mem_univ _)⟩

/-! ### Section 7: Birkhoff Representation of All Minimizers -/

/-- A Birkhoff representation `(L, U, Req)` of a ring family of subsets of `Fin n`:
`L` = forced-in elements, `U` = allowed elements (complement of forced-out),
`Req u` = implication set (`u ∈ S → Req u ⊆ S`). -/
structure BirkhoffRep (n : ℕ) where
  forcedIn : Finset (Fin n)
  allowed : Finset (Fin n)
  req : Fin n → Finset (Fin n)

/-- Whether subset `S ⊆ Fin n` satisfies the Birkhoff representation `(L, U, Req)`. -/
def SatisfiesBirkhoff {n : ℕ} (B : BirkhoffRep n) (S : Finset (Fin n)) : Prop :=
  B.forcedIn ⊆ S ∧ S ⊆ B.allowed ∧ ∀ u ∈ S, B.req u ⊆ S

instance instDecidableSatisfiesBirkhoff {n : ℕ} (B : BirkhoffRep n) (S : Finset (Fin n)) :
    Decidable (SatisfiesBirkhoff B S) :=
  inferInstanceAs (Decidable (B.forcedIn ⊆ S ∧ S ⊆ B.allowed ∧ ∀ u ∈ S, B.req u ⊆ S))

/-- Decidable Boolean check for Birkhoff representation membership. -/
def satisfiesBirkhoffBool {n : ℕ} (B : BirkhoffRep n) (S : Finset (Fin n)) : Bool :=
  decide (SatisfiesBirkhoff B S)

/-- A deterministic adaptive parallel value-oracle algorithm trace on `Fin n`:
a list of parallel batches, each a list of subsets of `Fin n` queried simultaneously. -/
structure ParallelOracleTrace (n : ℕ) where
  batches : List (List (Finset (Fin n)))

/-- Adaptive depth (number of parallel rounds). -/
def ParallelOracleTrace.rounds {n : ℕ} (tr : ParallelOracleTrace n) : ℕ :=
  tr.batches.length

/-- Maximum batch width across all rounds. -/
def ParallelOracleTrace.maxWidth {n : ℕ} (tr : ParallelOracleTrace n) : ℕ :=
  tr.batches.foldl (fun acc b => max acc b.length) 0

/-- Total number of value-oracle queries across all rounds. -/
def ParallelOracleTrace.totalQueries {n : ℕ} (tr : ParallelOracleTrace n) : ℕ :=
  tr.batches.foldl (fun acc b => acc + b.length) 0

/-- A genuine deterministic adaptive parallel value-oracle algorithm on ground set `Fin n`
returning an output of type `α`:
- `done out`: halt immediately with output `out` (0 additional rounds);
- `query batch next`: submit a finite list `batch` of subsets of `Fin n` in parallel, receive
  the exact reply vector `batch.map f : List ℝ`, and deterministically branch via `next`.
Because the algorithm is fixed prior to receiving any oracle `f`, its queries and output can
depend on `f` ONLY through oracle replies to previously submitted batches. -/
inductive ParallelOracleAlg (n : ℕ) (α : Type) where
  | done (out : α) : ParallelOracleAlg n α
  | query (batch : List (Finset (Fin n))) (next : List ℝ → ParallelOracleAlg n α) :
      ParallelOracleAlg n α

/-- Execute deterministic parallel algorithm `alg` against oracle `f`, returning the coupled
pair `(output, trace)` of its computed output and the exact sequence of query batches submitted. -/
def ParallelOracleAlg.run {n : ℕ} {α : Type} (f : Finset (Fin n) → ℝ) :
    ParallelOracleAlg n α → α × ParallelOracleTrace n
  | .done out => (out, ⟨[]⟩)
  | .query batch next =>
    let replies := batch.map f
    let (out, rest) := (next replies).run f
    (out, ⟨batch :: rest.batches⟩)

/-- Post-process the final output of a `ParallelOracleAlg` without altering any query batch. -/
def ParallelOracleAlg.map {n : ℕ} {α β : Type} (g : α → β) :
    ParallelOracleAlg n α → ParallelOracleAlg n β
  | .done out => .done (g out)
  | .query batch next => .query batch (fun replies => (next replies).map g)

end StronglyPolySFM
