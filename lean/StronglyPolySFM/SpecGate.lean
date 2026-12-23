module

public import StronglyPolySFM.Defs
public import StronglyPolySFM.SpecDefs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# StronglyPolySFM.SpecGate

Pure specification gate for *Deterministic Near-Linear Adaptive Depth for Strongly
Polynomial Submodular Minimization* (`v1.1.0`, `10.5281/zenodo.25540655`).

**Pure-Specification Import Firewall**: This file imports ONLY `StronglyPolySFM.Defs`
and `StronglyPolySFM.SpecDefs` (which import ONLY Mathlib) — ZERO proof modules.
Every headline theorem, lemma, proposition, example, v1.1.0 refinement, and computable
solver soundness guarantee is stated here as a closed `Prop` definition (`*Stmt`), proved
in `StronglyPolySFM.MainTheorem`, and read back character-for-character via native `rfl`.
-/

namespace StronglyPolySFM.SpecGate

open scoped BigOperators Matrix
open StronglyPolySFM StronglyPolySFM.SpecDefs

/-! ### Part 1: Submodular Foundations, Ring Family, Edmonds Base Polyhedron & Block Reduction -/

def minimizersRingFamilyStmt : Prop :=
  ∀ {n : ℕ} {f : Finset (Fin n) → ℝ}, IsSubmodular f →
    IsRingFamily {S : Finset (Fin n) | IsMinimizer f S} ∧
    (∃ Smin : Finset (Fin n), IsMinimizer f Smin ∧ ∀ S, IsMinimizer f S → Smin ⊆ S) ∧
    (∃ Smax : Finset (Fin n), IsMinimizer f Smax ∧ ∀ S, IsMinimizer f S → S ⊆ Smax)

def edmondsGreedyBaseStmt : Prop :=
  ∀ {n : ℕ} {f : Finset (Fin n) → ℝ}, IsSubmodular f →
    ∀ π : Equiv.Perm (Fin n),
      greedyBase f π ∈ basePolyhedron f ∧
      ∀ j : ℕ, j ≤ n → ∑ i ∈ permPrefix π j, greedyBase f π i = f (permPrefix π j) - f ∅

def blockFnReductionStmt : Prop :=
  ∀ {n k : ℕ} (P : BlockPartition n k) {f : Finset (Fin n) → ℝ},
    (IsSubmodular f → IsSubmodular (blockFn P f)) ∧
    ((∀ S : Finset (Fin n), IsMinimizer f S → ConstOnBlocks P S) →
      minVal (blockFn P f) = minVal f ∧
      (∀ X : Finset (Fin k), IsMinimizer (blockFn P f) X ↔ IsMinimizer f (expandBlocks P X)) ∧
      (∀ S : Finset (Fin n), IsMinimizer f S → ∃! X : Finset (Fin k),
        IsMinimizer (blockFn P f) X ∧ expandBlocks P X = S))

/-! ### Part 2: Section 2 — One-Round Circuit, Endpoint-Lowered Greedy & Prefix Cuts -/

def lemGreedyStmt : Prop :=
  ∀ {k : ℕ} {F : Finset (Fin k) → ℝ}, IsSubmodular F →
    IsSubmodular (endpointLowered F) ∧
    (∀ X, IsMinimizer F X → endpointLowered F X ≤ 0) ∧
    (∀ j, j ≤ k → 0 ≤ prefixExcess F j) ∧
    (∀ X : Finset (Fin k), ∑ j ∈ X, greedyMargin F j ≤ endpointLowered F X)

def zeroExcessOptimalStmt : Prop :=
  ∀ {k : ℕ} {F : Finset (Fin k) → ℝ}, IsSubmodular F →
    totalPrefixExcess F = 0 →
      (∀ j, j ≤ k → prefixExcess F j = 0) ∧
      (∀ X : Finset (Fin k), 0 ≤ endpointLowered F X) ∧
      (∀ X : Finset (Fin k), chainMin F ≤ F X) ∧
      chainMin F = minVal F

def unroundedCutSumByPartsStmt : Prop :=
  ∀ {n k : ℕ} (P : BlockPartition n k) {f : Finset (Fin n) → ℝ},
    IsSubmodular f →
    (∀ S : Finset (Fin n), IsMinimizer f S → ConstOnBlocks P S) →
    0 < totalPrefixExcess (blockFn P f) →
    ∀ {x : Fin n → ℝ} {δ : ℝ},
      (∀ j : Fin (k - 1),
        δ ≤ x (P.rep ⟨j.val, by omega⟩) - x (P.rep ⟨j.val + 1, by omega⟩)) →
      (unroundedCut P (blockFn P f) =
        fun r => (1 / 2 : ℝ) * ∑ j : Fin (k - 1),
          (prefixExcess (blockFn P f) (j.val + 1) / totalPrefixExcess (blockFn P f)) *
            ((Pi.single (P.rep ⟨j.val, by omega⟩) (1 : ℝ) : Fin n → ℝ) r -
             (Pi.single (P.rep ⟨j.val + 1, by omega⟩) (1 : ℝ) : Fin n → ℝ) r)) ∧
      (∀ S : Finset (Fin n), IsMinimizer f S → dotProduct (unroundedCut P (blockFn P f)) (chi S) ≤ 0) ∧
      (δ / 2 ≤ dotProduct (unroundedCut P (blockFn P f)) x)

def lemCutStmt : Prop :=
  ∀ {n k : ℕ} (P : BlockPartition n k) {f : Finset (Fin n) → ℝ},
    IsSubmodular f →
    (∀ S : Finset (Fin n), IsMinimizer f S → ConstOnBlocks P S) →
    0 < totalPrefixExcess (blockFn P f) →
    ∀ {x : Fin n → ℝ} {δ : ℝ}, 0 < δ → δ ≤ 1 →
      (∀ j : Fin (k - 1),
        δ ≤ x (P.rep ⟨j.val, by omega⟩) - x (P.rep ⟨j.val + 1, by omega⟩)) →
      ∀ {T : ℕ}, (16 * (n : ℝ)) / δ ≤ (T : ℝ) →
        (∑ r : Fin n, |roundedCut P (blockFn P f) T r| ≤ 1) ∧
        (∑ r : Fin n, roundedCut P (blockFn P f) T r = 0) ∧
        (δ / 3 ≤ dotProduct (roundedCut P (blockFn P f) T) x) ∧
        (∀ S : Finset (Fin n), IsMinimizer f S →
          dotProduct (roundedCut P (blockFn P f) T) (chi S) ≤ δ / 32)

def exDirCutStmt : Prop :=
  ∀ {n : ℕ} (hn : 2 ≤ n) {W : ℝ}, 0 < W →
    IsSubmodular (dirCutFn hn W) ∧
    minVal (dirCutFn hn W) = 0 ∧
    IsMinimizer (dirCutFn hn W) ∅ ∧
    IsMinimizer (dirCutFn hn W) {⟨1, by omega⟩} ∧
    IsMinimizer (dirCutFn hn W) Finset.univ ∧
    unroundedCut (singletonPartition n) (blockFn (singletonPartition n) (dirCutFn hn W)) =
      fun r => (1 / 2 : ℝ) * ((Pi.single (⟨0, by omega⟩ : Fin n) (1 : ℝ) : Fin n → ℝ) r -
                              (Pi.single (⟨1, by omega⟩ : Fin n) (1 : ℝ) : Fin n → ℝ) r)

/-! ### Part 3: Section 3 — Local Metric, Hybrid Barrier & Agreement Merging -/

def metricCubeAndDualBoundStmt : Prop :=
  ∀ {n m : ℕ} {K : Polytope n m} {z : Fin n → ℝ}, InIntPolytope K z →
    (∀ v : Fin n → ℝ, 2 * ∑ r : Fin n, (v r) ^ 2 ≤ metricSq K z v) ∧
    (metricH K z).PosDef ∧
    (2 : ℝ) ^ n ≤ (metricH K z).det ∧
    (∀ v : Fin n → ℝ, invMetricSq K z v ≤ (1 / 2 : ℝ) * ∑ r : Fin n, (v r) ^ 2)

def cubeZeroCertifiedStmt : Prop :=
  ∀ n : ℕ,
    InIntPolytope (cubePolytope n) 0 ∧
    metricH (cubePolytope n) 0 = (2 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) ∧
    gradPsi (cubePolytope n) 0 = 0 ∧
    psi (cubePolytope n) 0 = ((n : ℝ) / 2) * Real.log 2 ∧
    IsCertifiedCenter (cubePolytope n) 0

def lemHessianProjAndDerivsStmt : Prop :=
  ∀ {n m : ℕ} {K : Polytope n m} {z : Fin n → ℝ}, InIntPolytope K z →
    ((projPi K z)ᵀ = projPi K z ∧
     projPi K z * projPi K z = projPi K z ∧
     (∀ i : Fin m, ∑ j : Fin m, (projPi K z i j) ^ 2 = lev K z i) ∧
     (∀ i : Fin m, 0 ≤ lev K z i ∧ lev K z i ≤ 1) ∧
     (∑ i : Fin m, lev K z i = (n : ℝ))) ∧
    (∀ v : Fin n → ℝ,
      let u := (scaledA K z).mulVec v
      let f1 : ℝ → ℝ := fun t => (1 / 2 : ℝ) * Real.log (metricH K (z + t • v)).det
      let f2 : ℝ → ℝ := fun t => -lam * ∑ i : Fin m, Real.log (slack K (z + t • v) i / K.rho i)
      let df1 : ℝ → ℝ := fun t => dotProduct ((scaledA K (z + t • v))ᵀ.mulVec (lev K (z + t • v))) v
      let df2 : ℝ → ℝ := fun t => lam * ∑ i : Fin m, (scaledA K (z + t • v)).mulVec v i
      HasDerivAt f1 (df1 0) 0 ∧
      HasDerivAt f2 (df2 0) 0 ∧
      HasDerivAt df1 (3 * ∑ i : Fin m, lev K z i * (u i) ^ 2 -
        2 * ∑ i : Fin m, ∑ j : Fin m, (projPi K z i j) ^ 2 * u i * u j) 0 ∧
      HasDerivAt df2 (lam * ∑ i : Fin m, (u i) ^ 2) 0)

def lemHessianSandwichAndMinStmt : Prop :=
  (∀ {n m : ℕ} {K : Polytope n m} {z : Fin n → ℝ}, InIntPolytope K z →
    ∀ v : Fin n → ℝ,
      let u := (scaledA K z).mulVec v
      let d2Psi1 := 3 * ∑ i : Fin m, lev K z i * (u i) ^ 2 -
        2 * ∑ i : Fin m, ∑ j : Fin m, (projPi K z i j) ^ 2 * u i * u j
      let d2Psi := d2Psi1 + lam * ∑ i : Fin m, (u i) ^ 2
      (∑ i : Fin m, lev K z i * (u i) ^ 2 ≤ d2Psi1) ∧
      (d2Psi1 ≤ 5 * ∑ i : Fin m, lev K z i * (u i) ^ 2) ∧
      (lam * metricSq K z v ≤ d2Psi) ∧
      (d2Psi ≤ (5 + lam) * metricSq K z v)) ∧
  (∀ {n m : ℕ} (K : Polytope n m),
    ∃! zstar : Fin n → ℝ,
      InIntPolytope K zstar ∧
      (∀ y : Fin n → ℝ, InIntPolytope K y → psi K zstar ≤ psi K y) ∧
      psi K zstar = phiMin K)

def lemOuterDikinStmt : Prop :=
  ∀ {n m : ℕ} {K : Polytope n m} {z : Fin n → ℝ}, IsCertifiedCenter K z →
    (∀ y : Fin n → ℝ, InPolytope K y → metricNorm K z (y - z) ≤ outerB m) ∧
    (∀ i : Fin m, K.rho i / (1 + outerB m) ≤ slack K z i)

def lemMergeSoundAndPassStmt : Prop :=
  (∀ {n m k : ℕ} {K : Polytope n m} {P : BlockPartition n k}
    {f : Finset (Fin n) → ℝ} {z : Fin n → ℝ},
    IsCertifiedCenter K z → InvMin K P f →
    ∀ {p q : Fin n},
      invMetricSq K z ((Pi.single p (1 : ℝ) : Fin n → ℝ) - Pi.single q (1 : ℝ)) <
        1 / (16 * (outerB m) ^ 2) →
      ∀ S : Finset (Fin n), IsMinimizer f S → chi S p = chi S q) ∧
  (∀ {n m k : ℕ}, 1 ≤ k → ∀ {K : Polytope n m} (P : BlockPartition n k)
    {f : Finset (Fin n) → ℝ} {z : Fin n → ℝ},
    IsCertifiedCenter K z → InvMin K P f →
    ∃ (k' : ℕ) (P' : BlockPartition n k'),
      1 ≤ k' ∧ k' ≤ k ∧ Coarsens P P' ∧ InvMin K P' f ∧
      ∀ r₁ r₂ : Fin k', r₁ ≠ r₂ →
        1 / (16 * (outerB m) ^ 2) ≤
          invMetricSq K z ((Pi.single (P'.rep r₁) (1 : ℝ) : Fin n → ℝ) -
            Pi.single (P'.rep r₂) (1 : ℝ)))

/-! ### Part 4: Section 4 — Deterministic Coordinate Separation -/

def sepParametersBoundsStmt : Prop :=
  (∀ {n : ℕ}, 2 ≤ n → sepD n ≤ 256 * n ^ 6) ∧
  (∀ {n m : ℕ}, 1 ≤ n → 1 ≤ m → 0 < sepDelta n m ∧ sepDelta n m < 1)

def weightedJoinRuleStmt : Prop :=
  ∀ {n : ℕ} (l r : Fin n → ℝ) (recs : List (JoinPair n)),
    (∀ rec ∈ recs, 0 < pairDesig l r rec) →
    ∃ (t : ℝ) (outRecs : List (JoinPair n)),
      (1 / 2 : ℝ) ≤ t ∧ t < 1 ∧
      totalWeight outRecs ≤ 16 * totalWeight recs ∧
      outRecs.length = recs.length ∧
      (∀ idx (h1 : idx < recs.length) (h2 : idx < outRecs.length),
        let r1 := recs[idx]'h1
        let r2 := outRecs[idx]'h2
        r2.p = r1.p ∧ r2.q = r1.q ∧ r1.w ≤ r2.w ∧
        pairDesig l r r1 * ((r1.w : ℝ) / (r2.w : ℝ)) ^ 2 ≤
          |(l + t • r) r1.p - (l + t • r) r1.q|)

def sweepIntervalExactStmt : Prop :=
  ∀ {G : ℕ}, 0 < G → ∀ (a b thresh : ℚ), 0 < thresh → ∀ {j : ℕ}, j < G →
    let (lo, hi) := sweepIntervalQ G a b thresh
    (lo ≤ j ∧ j < hi) ↔ |a + gridPointQ G j * b| < thresh

def propSepStmt : Prop :=
  ∀ {n m k : ℕ}, 2 ≤ n → ∀ {K : Polytope n m} {z : Fin n → ℝ},
    IsCertifiedCenter K z →
    ∀ (rep : Fin k → Fin n), Function.Injective rep →
      (∀ r₁ r₂ : Fin k, r₁ ≠ r₂ →
        1 / (16 * (outerB m) ^ 2) ≤
          invMetricSq K z ((Pi.single (rep r₁) (1 : ℝ) : Fin n → ℝ) - Pi.single (rep r₂) (1 : ℝ))) →
      ∃ x : Fin n → ℝ,
        InIntPolytope K x ∧
        metricNorm K z (x - z) ≤ eta ∧
        ∀ r₁ r₂ : Fin k, r₁ ≠ r₂ → sepDelta n m ≤ |x (rep r₁) - x (rep r₂)|

/-! ### Part 5: Section 5 — Barrier Potential Progress -/

def elementaryLogExpBoundsStmt : Prop :=
  Real.log 2 < 7 / 10 ∧
  Real.log (4 / 3 : ℝ) < 288 / 1000 ∧
  Real.exp (1 / 64 : ℝ) < 64 / 63

def lemOffsetStmt : Prop :=
  ∀ {n m k : ℕ} {K : Polytope n m} {P : BlockPartition n k}
    {f : Finset (Fin n) → ℝ} {z x b : Fin n → ℝ} {δ : ℝ},
    IsCertifiedCenter K z → InvMin K P f →
    metricNorm K z (x - z) ≤ eta →
    0 < δ →
    (hb_l1 : ∑ r : Fin n, |b r| ≤ 1) →
    (δ / 3 ≤ dotProduct b x) →
    (∀ S : Finset (Fin n), IsMinimizer f S → dotProduct b (chi S) ≤ δ / 32) →
    ∀ {J : ℕ}, 16 * (outerB m + 1) / δ ≤ (J : ℝ) →
      let σ := Real.sqrt (invMetricSq K z b)
      let j := offsetIndex K z b J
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
        slack (insertRow K b ρ hρp hb_l1) z (Fin.last m) = u)

def lemOldBarStmt : Prop :=
  ∀ {n m : ℕ} {K : Polytope n m} {z y : Fin n → ℝ},
    IsCertifiedCenter K z → InIntPolytope K y →
      let p := (scaledA K z).mulVec (y - z)
      let t := metricNorm K z (y - z)
      (∀ i : Fin m, p i < 1) ∧
      (-tau * t + lam * ∑ i : Fin m, phiAux (p i) ≤ psi K y - psi K z) ∧
      ∀ q : ℝ, 0 ≤ q → (∀ i : Fin m, p i ≤ q) → (q = 0 ∨ ∃ i : Fin m, p i = q) →
        LAux t + q ^ 3 / 3 + q ^ 4 / 4 ≤ ∑ i : Fin m, phiAux (p i)

def lemNewRowStmt : Prop :=
  ∀ {n m : ℕ} {K : Polytope n m} {b : Fin n → ℝ} {ρ u : ℝ}
    (hρ : 0 < ρ) (hb : ∑ r : Fin n, |b r| ≤ 1)
    {z y : Fin n → ℝ}, InIntPolytope K z →
    InIntPolytope (insertRow K b ρ hρ hb) y →
    0 < u → ρ = dotProduct b z + u →
    1 - eta * (Real.sqrt (invMetricSq K z b) / u) ≤ ρ / u →
    Real.sqrt (invMetricSq K z b) / u ≤ 1 / 4 →
    ∀ {q : ℝ}, q < 1 →
      (∀ i : Fin m, (scaledA K z).mulVec (y - z) i ≤ q) →
      let Kplus := insertRow K b ρ hρ hb
      let splus := slack Kplus y (Fin.last m)
      let t := metricNorm K z (y - z)
      let r := Real.sqrt (invMetricSq K z b) / u
      (psi Kplus y - psi K y =
        (1 / 2 : ℝ) * Real.log (1 + invMetricSq K y b / splus ^ 2) +
          lam * Real.log (ρ / splus)) ∧
      ((1 / 2 : ℝ) * Real.log (1 + (r * (1 - q) / (1 + r * t)) ^ 2) -
        lam * r * t - 2 * lam * eta * r ≤ psi Kplus y - psi K y)

def propProgressAndRationalScoreStmt : Prop :=
  (∀ {n m : ℕ} {K : Polytope n m} {b : Fin n → ℝ} {ρ u : ℝ}
    (hρ : 0 < ρ) (hb : ∑ r : Fin n, |b r| ≤ 1)
    {z : Fin n → ℝ}, IsCertifiedCenter K z →
    0 < u → ρ = dotProduct b z + u →
    (1 / 5 : ℝ) ≤ Real.sqrt (invMetricSq K z b) / u →
    Real.sqrt (invMetricSq K z b) / u ≤ 1 / 4 →
    1 - eta * (Real.sqrt (invMetricSq K z b) / u) ≤ ρ / u →
      let Kplus := insertRow K b ρ hρ hb
      (∀ y : Fin n → ℝ, InIntPolytope Kplus y → psi K z + 1 / 1024 ≤ psi Kplus y) ∧
      psi K z + 1 / 1024 ≤ phiMin Kplus ∧
      phiMin K + 1 / 1024 ≤ phiMin Kplus) ∧
  (∀ {n m : ℕ} {K : Polytope n m} {y : Fin n → ℝ}, InIntPolytope K y →
    0 < scoreQ K y ∧ Real.log (scoreQ K y) = 16 * psi K y) ∧
  (∀ {n m m' : ℕ} {K : Polytope n m} {K' : Polytope n m'} {z y : Fin n → ℝ},
    InIntPolytope K z → InIntPolytope K' y →
    64 * scoreQ K z ≤ 63 * scoreQ K' y →
    psi K z + 1 / 1024 < psi K' y)

/-! ### Part 6: Section 6 — Rational Recentering via Bounded-Step Descent -/

def lemSublevelStmt : Prop :=
  (∀ {t : ℝ}, 0 ≤ t → Real.log (1 + t) ≤ t / 2 + Real.log 2 - 1 / 2 ∧ Real.log (1 + t) < t / 2 + 1 / 2) ∧
  (∀ {n m : ℕ} {K : Polytope n m} {b : Fin n → ℝ} {ρ u : ℝ}
    (hρ : 0 < ρ) (hb : ∑ r : Fin n, |b r| ≤ 1)
    {z : Fin n → ℝ}, IsCertifiedCenter K z →
    0 < u → ρ = dotProduct b z + u →
    Real.sqrt (invMetricSq K z b) / u ≤ 1 / 4 →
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
        ∀ i : Fin (m + 1), smin < slack Kplus y i))

def propRecenterStmt : Prop :=
  (∀ {n m : ℕ} {K : Polytope n m} {y ynext : Fin n → ℝ},
    InIntPolytope K y → InIntPolytope K ynext →
    4 * scoreQ K ynext ≤ (4 - tau ^ 2) * scoreQ K y →
    psi K ynext - psi K y < -(tau ^ 2 / 64)) ∧
  (∀ {n m : ℕ} {K : Polytope n m} {b : Fin n → ℝ} {ρ u : ℝ}
    (hρ : 0 < ρ) (hb : ∑ r : Fin n, |b r| ≤ 1)
    {z : Fin n → ℝ}, IsCertifiedCenter K z →
    0 < u → ρ = dotProduct b z + u →
    Real.sqrt (invMetricSq K z b) / u ≤ 1 / 4 →
    ∀ {N : ℕ}, (65536 : ℝ) * (1 + outerB m) * ((m + 1 : ℕ) : ℝ) ^ 2 /
      (tau * rhoMin (insertRow K b ρ hρ hb) (Nat.succ_pos m)) ≤ (N : ℝ) →
      let Kplus := insertRow K b ρ hρ hb
      ∃ (steps : ℕ) (traj : Fin (steps + 1) → Fin n → ℝ),
        (steps : ℝ) < 4 / tau ^ 2 ∧
        traj 0 = z ∧
        IsCertifiedCenter Kplus (traj (Fin.last steps)) ∧
        (IsCertifiedCenter Kplus z → steps = 0) ∧
        (∀ t : Fin (steps + 1), InIntPolytope Kplus (traj t) ∧ psi Kplus (traj t) ≤ psi Kplus z) ∧
        (∀ t : Fin steps, RecenterStep Kplus N (traj t.castSucc) (traj t.succ)) ∧
        (∀ t : Fin steps, ∀ r : Fin n, ∃ q : ℤ, traj t.succ r = (q : ℝ) / (N : ℝ)))

/-! ### Part 7: Section 7 & Theorem 1 — Termination, Birkhoff Decoding & End-to-End SFM -/

def amgmOriginBarrierStmt : Prop :=
  ∀ {n m : ℕ}, 1 ≤ n → ∀ (K : Polytope n m),
    (metricH K 0).det ≤ (Matrix.trace (metricH K 0) / (n : ℝ)) ^ n ∧
    ((∀ i : Fin m, sepDelta n m / 4 ≤ K.rho i) →
      Matrix.trace (metricH K 0) ≤ 16 * (m : ℝ) / (sepDelta n m) ^ 2 ∧
      psi K 0 ≤ ((n : ℝ) / 2) * Real.log (16 * (m : ℝ) / ((n : ℝ) * (sepDelta n m) ^ 2)))

def thmRoundsBoundStmt : Prop :=
  ∀ {n k' : ℕ}, 2 ≤ n →
    (((n : ℝ) / 2) * Real.log 2 + (k' : ℝ) / 1024 ≤
      ((n : ℝ) / 2) * Real.log (16 * ((2 * n + k' : ℕ) : ℝ) / ((n : ℝ) * (sepDelta n (2 * n + k')) ^ 2))) →
    (k' : ℝ) ≤ 120000 * (n : ℝ) * Real.log ((n : ℝ) + 2)

def propDecodeStmt : Prop :=
  ∀ {n k : ℕ} (hk : 1 ≤ k) (P : BlockPartition n k) {f : Finset (Fin n) → ℝ},
    IsSubmodular f →
    (∀ S : Finset (Fin n), IsMinimizer f S → ConstOnBlocks P S) →
    totalPrefixExcess (blockFn P f) = 0 →
      let F := blockFn P f
      let res := (terminalDecodeAlg hk P (chainMin F) (F ∅) (F Finset.univ)).run f
      res.1 = terminalBirkhoffRep hk P F ∧
      (∀ S : Finset (Fin n), IsMinimizer f S ↔ SatisfiesBirkhoff res.1 S) ∧
      res.2.rounds = k - 1 ∧
      res.2.batches.map List.length = (List.range (k - 1)).map (fun s => s + 1) ∧
      res.2.maxWidth = k - 1 ∧
      res.2.totalQueries = k * (k - 1) / 2

def thmMainStmt : Prop :=
  (∀ {n : ℕ} {α : Type} (alg : ParallelOracleAlg n α) (f₁ f₂ : Finset (Fin n) → ℝ),
    (∀ b ∈ (alg.run f₁).2.batches, ∀ S ∈ b, f₁ S = f₂ S) →
    alg.run f₁ = alg.run f₂) ∧
  (∀ {n : ℕ}, 2 ≤ n →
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
        tr.totalQueries ≤ (n + 1) * tr.rounds)

/-! ### Part 8: Sections 8–10 — Joint Clearing, Bit-Lengths, Shortcuts & Harvey Lower Bound -/

def jointRowSlackClearingStmt : Prop :=
  ∀ {n m : ℕ} {K : Polytope n m} {z : Fin n → ℝ}, InIntPolytope K z →
    ∀ (cd : JointClearingData K z),
      0 < clearedDenom cd ∧
      (clearedIntH cd)ᵀ = clearedIntH cd ∧
      ((clearedDenom cd : ℝ) • metricH K z = (clearedIntH cd).map (Int.cast : ℤ → ℝ)) ∧
      0 < (clearedIntH cd).det ∧
      (((clearedIntH cd).det : ℝ) • (metricH K z)⁻¹ =
        (clearedDenom cd : ℝ) • ((Matrix.adjugate (clearedIntH cd)).map (Int.cast : ℤ → ℝ))) ∧
      (∀ {Pmax Cmax : ℕ},
        (∀ i : Fin m, (cd.p i).natAbs ≤ Pmax) →
        (∀ i : Fin m, ∀ r : Fin n, (cd.c i r).natAbs ≤ Cmax) →
        (∀ r s : Fin n,
          (clearedIntH cd r s).natAbs ≤ m * Pmax ^ (2 * (m - 1)) * Cmax ^ 2) ∧
        (clearedIntH cd).det.natAbs ≤
          Nat.factorial n * (m * Pmax ^ (2 * (m - 1)) * Cmax ^ 2) ^ n)

def section9NewtonClearingStmt : Prop :=
  ∀ {n m : ℕ} {K : Polytope n m} {z : Fin n → ℝ}, InIntPolytope K z →
    ∀ (cd : JointClearingData K z),
      (∀ i j : Fin m, cd.p i * cd.p j ∣ clearedDenom cd) ∧
      (∀ i j : Fin m, ∃ zPi : ℤ,
        ((clearedIntH cd).det : ℝ) * projPi K z i j = (zPi : ℝ)) ∧
      ∃ HhessInt : Matrix (Fin n) (Fin n) ℤ,
        ∀ r s : Fin n,
          16 * (clearedDenom cd : ℝ) * ((clearedIntH cd).det : ℝ) ^ 2 *
            (∑ i : Fin m, (3 * lev K z i + lam) * scaledA K z i r * scaledA K z i s -
             2 * ∑ i : Fin m, ∑ j : Fin m, (projPi K z i j) ^ 2 * scaledA K z i r * scaledA K z j s) =
            (HhessInt r s : ℝ)

def arithmeticEnvelopesStmt : Prop :=
  ∀ {n k' : ℕ}, 2 ≤ n → ∀ {C : ℝ}, 0 ≤ C →
    ((k' : ℝ) ≤ C * (n : ℝ) * Real.log ((n : ℝ) + 2)) →
      let m : ℝ := (2 * n + k' : ℕ)
      ((k' : ℝ) + 1) * (m * (n : ℝ) ^ 2) ≤
        (C + 1) * (C + 2) * (n : ℝ) ^ 4 * (Real.log ((n : ℝ) + 2)) ^ 2 ∧
      ∀ ω' : ℝ, 2 ≤ ω' →
        ((k' : ℝ) + 1) * (m * (n : ℝ) ^ (ω' - 1)) ≤
          (C + 1) * (C + 2) * (n : ℝ) ^ (ω' + 1) * (Real.log ((n : ℝ) + 2)) ^ 2

def lemCertGapAndShortcutStmt : Prop :=
  (∀ {n m : ℕ} {K : Polytope n m} {w : Fin n → ℝ}, IsCertifiedCenter K w →
    0 ≤ psi K w - phiMin K ∧ psi K w - phiMin K ≤ tau ^ 2 / lam) ∧
  (∀ {n m k : ℕ} {K : Polytope n m} {P : BlockPartition n k}
    {f : Finset (Fin n) → ℝ} {z w b : Fin n → ℝ} {δ ρ : ℝ},
    IsCertifiedCenter K z → InvMin K P f →
    (hδ0 : 0 < δ) → (hρ_ge : δ / 4 ≤ ρ) →
    (hb_l1 : ∑ r : Fin n, |b r| ≤ 1) →
    (∀ S : Finset (Fin n), IsMinimizer f S → dotProduct b (chi S) ≤ δ / 32) →
    IsCertifiedCenter (insertRow K b ρ (by linarith) hb_l1) w →
    33 * scoreQ K z ≤ 32 * scoreQ (insertRow K b ρ (by linarith) hb_l1) w →
      let Kplus := insertRow K b ρ (by linarith) hb_l1
      InvMin Kplus P f ∧ phiMin K + 1 / 1024 ≤ phiMin Kplus)

def propHarveyLowerBoundStmt : Prop :=
  ∀ n d : ℕ,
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
      (2 / 3 : ℝ) * (2 : ℝ) ^ p ≤ ((p + 1 : ℕ) : ℝ) ^ d)

def verifyPyConstantsStmt : Prop :=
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
  (2 * (1 / 2 + lamQ) < 64 * (lamQ - tauQ))

/-! ### Part 9: Computable Executable Solver Soundness & Exactness -/

def computableCoreSolversSoundStmt : Prop :=
  (∀ {n : ℕ} (f : Finset (Fin n) → ℚ), isSubmodularComp f = true ↔ IsSubmodularQ f) ∧
  (∀ {n : ℕ} (f : Finset (Fin n) → ℚ) (S : Finset (Fin n)), S ∈ minimizersComp f ↔ IsMinimizerQ f S) ∧
  (∀ x : ℚ, x ≤ (pow2AtLeastComp x : ℚ) ∧ (∃ k : ℕ, pow2AtLeastComp x = 2 ^ k) ∧
    (∀ m : ℕ, x ≤ ((2 ^ m : ℕ) : ℚ) → pow2AtLeastComp x ≤ 2 ^ m)) ∧
  (∀ {num den : ℚ}, 0 ≤ num → 0 < den → num ≤ den → ∀ T : ℕ,
    let a := floorRatioComp num den T
    a ≤ T ∧ (a : ℚ) * den ≤ (T : ℚ) * num ∧ (T : ℚ) * num < ((a + 1 : ℕ) : ℚ) * den ∧
    (a : ℤ) = Int.floor ((T : ℚ) * num / den))

def computableTerminalBirkhoffSoundStmt : Prop :=
  ∀ {n k : ℕ} (hk : 1 ≤ k) (P : BlockPartition n k) {f : Finset (Fin n) → ℚ},
    IsSubmodularQ f →
    (∀ S : Finset (Fin n), IsMinimizerQ f S → ConstOnBlocks P S) →
    totalPrefixExcess (blockFn P (fun S => (f S : ℝ))) = 0 →
    ∀ S : Finset (Fin n),
      IsMinimizerQ f S ↔
        satisfiesBirkhoffBool (terminalBirkhoffComp hk P f) S = true

end StronglyPolySFM.SpecGate
