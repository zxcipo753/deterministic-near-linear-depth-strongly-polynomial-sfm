module

public import StronglyPolySFM.Defs
public import Mathlib.Data.Rat.Floor
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.List.Sort
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# StronglyPolySFM.SpecDefs

Additional pure mathematical specification objects and genuinely computable executable
rational (`ℚ`) solvers for `StronglyPolySFM`.

**Pure-Specification Import Firewall**: This module imports ONLY `StronglyPolySFM.Defs`
and Mathlib (zero proof modules). All executable solvers defined here satisfy
`Lean.isNoncomputable == false` and are tested by concrete `#eval` assertions and proved
sound in `StronglyPolySFM.ExecutableProofs`.
-/

namespace StronglyPolySFM.SpecDefs

open scoped BigOperators Matrix
open StronglyPolySFM

/-! ### Example 4: Directed Cut Submodular Function -/

/-- Single directed cut of weight `W` from element `0` to element `1` on `Fin n` (`n ≥ 2`):
`f(S) = W` if `0 ∈ S` and `1 ∉ S`, else `0`. -/
def dirCutFn {n : ℕ} (hn : 2 ≤ n) (W : ℝ) (S : Finset (Fin n)) : ℝ :=
  if (⟨0, by omega⟩ : Fin n) ∈ S ∧ (⟨1, by omega⟩ : Fin n) ∉ S then W else 0

/-! ### Section 4: Weighted Joining Rule & v1.1.0 Sweep-Line Specification -/

/-- An incoming pair record for the weighted binary-tree joining rule (Section 4):
coordinates `(p, q)` with `p ≠ q`, positive weight `w ≥ 1`, and designated side
(`fromLeft = true` iff originating in left child `l`, else right child `r`). -/
structure JoinPair (n : ℕ) where
  p : Fin n
  q : Fin n
  ne : p ≠ q
  w : ℕ
  w_pos : 1 ≤ w
  fromLeft : Bool

/-- Dyadic grid point `t_j = (G + j) / (2 G) ∈ [1/2, 1)` for `0 ≤ j < G`. -/
noncomputable def gridPoint (G j : ℕ) : ℝ :=
  ((G + j : ℕ) : ℝ) / (2 * (G : ℝ))

/-- Rational dyadic grid point `t_j = (G + j) / (2 G) ∈ [1/2, 1)`. -/
def gridPointQ (G j : ℕ) : ℚ :=
  ((G + j : ℕ) : ℚ) / (2 * (G : ℕ))

/-- Designated projection magnitude `c_d` of a pair in its originating child. -/
def pairDesig {n : ℕ} (l r : Fin n → ℝ) (rec : JoinPair n) : ℝ :=
  if rec.fromLeft then |l rec.p - l rec.q| else |r rec.p - r rec.q|

/-- Pair charge at real parameter `t` under threshold depth `K0`:
`w * (1 + ∑_{h=0}^{K0-1} 2^h · 1_{|a + t b'| < 4^{-h} c_d})`. -/
noncomputable def pairCharge {n : ℕ} (l r : Fin n → ℝ) (K0 : ℕ)
    (rec : JoinPair n) (t : ℝ) : ℕ :=
  let a := l rec.p - l rec.q
  let b := r rec.p - r rec.q
  let c := pairDesig l r rec
  rec.w * (1 + ∑ h ∈ Finset.range K0,
    if |a + t * b| < ((4 : ℝ) ^ h)⁻¹ * c then 2 ^ h else 0)

/-- Total charge across all pairs in `recs` at parameter `t`. -/
noncomputable def totalCharge {n : ℕ} (l r : Fin n → ℝ) (K0 : ℕ)
    (recs : List (JoinPair n)) (t : ℝ) : ℕ :=
  (recs.map (fun rec => pairCharge l r K0 rec t)).sum

/-- Total incoming weight `W = ∑ w`. -/
def totalWeight {n : ℕ} (recs : List (JoinPair n)) : ℕ :=
  (recs.map (fun rec => rec.w)).sum

/-- Section 4 (v1.1.0) exact integer interval `[lo, hi)` of grid indices `j ∈ {0, ..., G-1}`
where `|a + t_j * b| < thresh`, using explicit root sorting (`r_min ≤ r_max`), clipping
(`max 0 (⌊r_min⌋ + 1)` and `min G ⌈r_max⌉`), and empty-interval discarding (`lo ≥ hi`). -/
def sweepIntervalQ (G : ℕ) (a b thresh : ℚ) : ℕ × ℕ :=
  if b = 0 then
    if |a| < thresh then (0, G) else (0, 0)
  else
    let r1 : ℚ := ((-thresh - a) * (2 * (G : ℚ))) / b - (G : ℚ)
    let r2 : ℚ := ((thresh - a) * (2 * (G : ℚ))) / b - (G : ℚ)
    let rMin : ℚ := min r1 r2
    let rMax : ℚ := max r1 r2
    let loInt : ℤ := max 0 (Int.floor rMin + 1)
    let hiInt : ℤ := min (G : ℤ) (Int.ceil rMax)
    if loInt < hiInt then (loInt.toNat, hiInt.toNat) else (0, 0)

/-- Deterministic dyadic offset numerator `j = ⌈4 σ J⌉₊` for Lemma 9 (`lem:offset`). -/
noncomputable def offsetIndex {n m : ℕ} (K : Polytope n m) (z b : Fin n → ℝ) (J : ℕ) : ℕ :=
  (Int.ceil (4 * Real.sqrt (invMetricSq K z b) * (J : ℝ))).toNat

/-- One exact bounded-step rounded descent transition from `y` to `ynext` on polytope `K`
over grid denominator `N` (Proposition 14): `y ∈ int(K)` is not yet certified, `U = 2^e`
lies in `[max 1 a, 2 max 1 a)`, `ynext` is obtained by flooring each coordinate of `y + d`
to the `1 / N` grid, `ynext ∈ int(K)`, and `Ψ(ynext) ≤ Ψ(y) - τ² / 64`. -/
def RecenterStep {n m : ℕ} (K : Polytope n m) (N : ℕ) (y ynext : Fin n → ℝ) : Prop :=
  InIntPolytope K y ∧
  ¬ IsCertifiedCenter K y ∧
  InIntPolytope K ynext ∧
  psi K ynext ≤ psi K y - tau ^ 2 / 64 ∧
  ∃ e : ℕ,
    let U : ℝ := (2 : ℝ) ^ e
    let g := gradPsi K y
    let a := Real.sqrt (invMetricSq K y g)
    let d := (-(1 / (16 * U))) • (metricH K y)⁻¹.mulVec g
    max 1 a ≤ U ∧ U < 2 * max 1 a ∧
    ynext = fun r => (Int.floor ((y r + d r) * (N : ℝ)) : ℝ) / (N : ℝ)

/-! ### Section 7.1: Terminal Birkhoff Decoder & Coupled Parallel Oracle Algorithm -/

/-- Find the unique block index containing `u : Fin n` (computable!). -/
def findBlock {n k : ℕ} (P : BlockPartition n k) (u : Fin n) : Option (Fin k) :=
  (List.finRange k).find? (fun r => decide (u ∈ P.block r))

/-- Exact parallel query batch submitted at downward sweep level `j`: queries
`expandBlocks P (stdPrefix k j ∪ R i)` for all active targets `i > j` in increasing order
(`width = k - 1 - j`). -/
def decoderBatch {n k : ℕ} (P : BlockPartition n k) (j : Fin k)
    (R : Fin k → Finset (Fin k)) : List (Finset (Fin n)) :=
  ((List.finRange k).filter (fun i => decide (j.val < i.val))).map fun i =>
    expandBlocks P (stdPrefix k j.val ∪ R i)

/-- Deterministic update of block implication sets `R` at level `j` purely from the parallel
oracle reply vector to `decoderBatch P j R` (zero hidden oracle access). -/
noncomputable def decodeUpdateFromReplies {k : ℕ} (c : ℝ) (j : Fin k)
    (R : Fin k → Finset (Fin k)) (replies : List ℝ) : Fin k → Finset (Fin k) :=
  fun i =>
    if j.val < i.val then
      if c < (replies[i.val - (j.val + 1)]?).getD c then insert j (R i) else R i
    else R i

/-- Recursive loop for the coupled parallel Birkhoff decoder: runs `rem` remaining downward
rounds (`j = rem - 1, ..., 0`), increasing batch widths from `1` up to `k - 1`. -/
noncomputable def decodeAlgLoop {n k : ℕ} (hk : 1 ≤ k) (P : BlockPartition n k)
    (c vEmpty vUniv : ℝ) : ℕ → (Fin k → Finset (Fin k)) → ParallelOracleAlg n (BirkhoffRep n)
  | 0, R =>
    .done {
      forcedIn := if c < vEmpty then P.block ⟨0, hk⟩ else ∅
      allowed := if c < vUniv then Finset.univ \ P.block ⟨k - 1, by omega⟩ else Finset.univ
      req := fun u =>
        match findBlock P u with
        | some r => expandBlocks P (R r)
        | none => {u}
    }
  | rem + 1, R =>
    if hj : rem < k then
      let j : Fin k := ⟨rem, hj⟩
      .query (decoderBatch P j R) fun replies =>
        decodeAlgLoop hk P c vEmpty vUniv rem (decodeUpdateFromReplies c j R replies)
    else
      decodeAlgLoop hk P c vEmpty vUniv rem R

/-- Genuine deterministic adaptive parallel oracle algorithm for terminal Birkhoff decoding
(Proposition 17): sweeps `j = k - 2` down to `0` in `k - 1` parallel rounds with batch widths
`1, 2, ..., k - 1`, querying the exact distinguishing sets `P_j ∪ R_i`. -/
noncomputable def terminalDecodeAlg {n k : ℕ} (hk : 1 ≤ k) (P : BlockPartition n k)
    (c vEmpty vUniv : ℝ) : ParallelOracleAlg n (BirkhoffRep n) :=
  decodeAlgLoop hk P c vEmpty vUniv (k - 1) (fun i => {i})

/-- One downward sweep step at level `j`: for each `i > j`, insert `j` into `R i`
iff `F (P_j ∪ R i) > c`. Here `P_j = stdPrefix k j = {0, ..., j-1}` matches the paper's
1-indexed `P_{j-1}` when `j` is 0-indexed! -/
noncomputable def decodeStepR {k : ℕ} (F : Finset (Fin k) → ℝ) (c : ℝ) (j : Fin k)
    (R : Fin k → Finset (Fin k)) : Fin k → Finset (Fin k) :=
  fun i =>
    if j.val < i.val then
      if c < F (stdPrefix k j.val ∪ R i) then insert j (R i) else R i
    else R i

/-- Run the downward sweep for `j = k - 2, ..., 0` starting from `R_i = {i}`. -/
noncomputable def decodeFrom {k : ℕ} (F : Finset (Fin k) → ℝ) (c : ℝ) :
    ℕ → (Fin k → Finset (Fin k))
  | 0 => fun i => {i}
  | s + 1 =>
    let prev := decodeFrom F c s
    if h : k - 1 > s then
      decodeStepR F c ⟨k - 2 - s, by omega⟩ prev
    else prev

/-- Final decoded block implication sets `R_i` after `k - 1` rounds (`j = k-2, ..., 0`). -/
noncomputable def terminalDecodeBlocks {k : ℕ} (F : Finset (Fin k) → ℝ) :
    Fin k → Finset (Fin k) :=
  decodeFrom F (chainMin F) (k - 1)

/-- Full Birkhoff representation `(L, U, Req)` expanded to the ground set `Fin n` (Section 7.1). -/
noncomputable def terminalBirkhoffRep {n k : ℕ} (hk : 0 < k) (P : BlockPartition n k)
    (F : Finset (Fin k) → ℝ) : BirkhoffRep n :=
  let c := chainMin F
  let R := terminalDecodeBlocks F
  { forcedIn := if c < F ∅ then P.block ⟨0, hk⟩ else ∅
    allowed := if c < F Finset.univ then Finset.univ \ P.block ⟨k - 1, by omega⟩ else Finset.univ
    req := fun u =>
      match findBlock P u with
      | some r => expandBlocks P (R r)
      | none => {u} }

/-! ### Section 8–9 (v1.1.0): Joint Row-Slack Denominator Clearing -/

/-- Exact joint row-slack clearing data for a polytope `K` at point `z`:
each row `i` has a power-of-two scale `2^{q_i}` simultaneously clearing BOTH the slack
`s_i(z)` (`p_i = 2^{q_i} s_i(z) ∈ ℤ_{>0}`) and every entry of `a_i` (`c_{i,r} = 2^{q_i} a_{i,r} ∈ ℤ`). -/
structure JointClearingData {n m : ℕ} (K : Polytope n m) (z : Fin n → ℝ) where
  q : Fin m → ℕ
  p : Fin m → ℤ
  c : Fin m → Fin n → ℤ
  p_pos : ∀ i : Fin m, 0 < p i
  p_eq : ∀ i : Fin m, (p i : ℝ) = (2 : ℝ) ^ (q i) * slack K z i
  c_eq : ∀ i : Fin m, ∀ r : Fin n, (c i r : ℝ) = (2 : ℝ) ^ (q i) * K.a i r

/-- Common integer denominator `D_H = ∏_i p_i^2 ∈ ℤ_{>0}`. -/
def clearedDenom {n m : ℕ} {K : Polytope n m} {z : Fin n → ℝ}
    (cd : JointClearingData K z) : ℤ :=
  ∏ i : Fin m, (cd.p i) ^ 2

/-- Cleared integer metric matrix `H̃ = ∑_i (∏_{j ≠ i} p_j^2) c_i c_iᵀ ∈ ℤ^{n × n}`. -/
def clearedIntH {n m : ℕ} {K : Polytope n m} {z : Fin n → ℝ}
    (cd : JointClearingData K z) : Matrix (Fin n) (Fin n) ℤ :=
  fun r s => ∑ i : Fin m, (∏ j ∈ Finset.univ.erase i, (cd.p j) ^ 2) * cd.c i r * cd.c i s

/-! ### Section 10: Harvey's Bipartite Directed-Cut Lower Bound (Proposition 21) -/

/-- Harvey's directed bipartite cut function `f_G(S) = |{(u, v) ∈ E : u ∈ S, v ∉ S}|`
on `Fin n` split into `A = {0, ..., ⌊n/2⌋ - 1}` and `B = {⌊n/2⌋, ..., n - 1}`. -/
def harveyCutNat (n : ℕ) (E : Finset (Fin (n / 2) × Fin (n - n / 2)))
    (S : Finset (Fin n)) : ℕ :=
  (E.filter (fun e =>
    (⟨e.1.val, by omega⟩ : Fin n) ∈ S ∧
    (⟨n / 2 + e.2.val, by omega⟩ : Fin n) ∉ S)).card

/-- Real-valued version of Harvey's bipartite cut function. -/
def harveyCut (n : ℕ) (E : Finset (Fin (n / 2) × Fin (n - n / 2)))
    (S : Finset (Fin n)) : ℝ :=
  (harveyCutNat n E S : ℝ)

/-- Deterministic value-oracle decision tree of depth `≤ d` querying subsets of `Fin n`
and branching on oracle replies in `Fin V`, returning an output of type `α`. -/
inductive OracleDecisionTree (n V : ℕ) (α : Type) : ℕ → Type
  | leaf (out : α) : OracleDecisionTree n V α 0
  | branch {d : ℕ} (query : Finset (Fin n))
      (next : Fin V → OracleDecisionTree n V α d) : OracleDecisionTree n V α (d + 1)

/-- Evaluate a deterministic decision tree against an oracle `O : Finset (Fin n) → Fin V`. -/
def OracleDecisionTree.eval {n V : ℕ} {α : Type} :
    {d : ℕ} → OracleDecisionTree n V α d → (Finset (Fin n) → Fin V) → α
  | _, .leaf out, _ => out
  | _, .branch q next, O => (next (O q)).eval O

/-- Set of all possible outputs reachable by a decision tree of depth `d`. -/
def OracleDecisionTree.outputs {n V : ℕ} {α : Type} [DecidableEq α] :
    {d : ℕ} → OracleDecisionTree n V α d → Finset α
  | _, .leaf out => {out}
  | _, .branch _ next => Finset.univ.biUnion (fun v => (next v).outputs)

/-! ### Computable Executable Rational (`ℚ`) Solvers (`Lean.isNoncomputable == false`) -/

/-- Computable rational constants matching `verify.py`. -/
def lamQ : ℚ := 1 / 16
def tauQ : ℚ := 1 / 65536
def etaQ : ℚ := 1 / 65536

/-- 1. Computable submodularity checker on `Fin n` (`ℚ`-valued). -/
def isSubmodularComp {n : ℕ} (f : Finset (Fin n) → ℚ) : Bool :=
  decide (∀ A B : Finset (Fin n), f (A ∪ B) + f (A ∩ B) ≤ f A + f B)

/-- 2. Computable exact minimum value of `f : Finset (Fin n) → ℚ`. -/
def minValComp {n : ℕ} (f : Finset (Fin n) → ℚ) : ℚ :=
  (Finset.univ.image f).min' ⟨f ∅, Finset.mem_image_of_mem f (Finset.mem_univ ∅)⟩

/-- 3. Computable set of all minimizers of `f : Finset (Fin n) → ℚ`. -/
def minimizersComp {n : ℕ} (f : Finset (Fin n) → ℚ) : Finset (Finset (Fin n)) :=
  let m := minValComp f
  Finset.univ.filter (fun S => f S = m)

/-- Helper: repeated doubling to find the least power of two `≥ x` with explicit fuel. -/
def pow2Loop (x : ℚ) (cur : ℕ) : ℕ → ℕ
  | 0 => cur
  | fuel + 1 => if x ≤ (cur : ℚ) then cur else pow2Loop x (2 * cur) fuel

/-- 4. Computable least power of two `≥ x` (for `x : ℚ`). -/
def pow2AtLeastComp (x : ℚ) : ℕ :=
  if x ≤ 1 then 1
  else
    let bound := Int.ceil x |>.toNat
    pow2Loop x 1 (bound + 1)

/-- Helper: binary search on `[lo, hi)` for the largest `a` with `a * den ≤ T * num`. -/
def binSearchFloorLoop (num den : ℚ) (T lo hi : ℕ) : ℕ → ℕ
  | 0 => lo
  | fuel + 1 =>
    if hi ≤ lo + 1 then lo
    else
      let mid := (lo + hi) / 2
      if (mid : ℚ) * den ≤ (T : ℚ) * num then
        binSearchFloorLoop num den T mid hi fuel
      else
        binSearchFloorLoop num den T lo mid fuel

/-- 5. Computable binary-search floor `⌊T * num / den⌋` using only comparisons `a * den ≤ T * num`. -/
def floorRatioComp (num den : ℚ) (T : ℕ) : ℕ :=
  binSearchFloorLoop num den T 0 (T + 1) (T + 2)

/-- Helper: rational dot product on `List ℚ`. -/
def dotListQ (u v : List ℚ) : ℚ :=
  (List.zipWith (· * ·) u v).foldl (· + ·) 0

/-- Helper: matrix-vector product on `List (List ℚ)`. -/
def matVecQ (M : List (List ℚ)) (x : List ℚ) : List ℚ :=
  M.map (fun row => dotListQ row x)

/-- Helper: quadratic form `xᵀ M x` on `List ℚ`. -/
def quadFormQ (M : List (List ℚ)) (x : List ℚ) : ℚ :=
  dotListQ x (matVecQ M x)

/-- Helper: identity matrix `I_n` as `List (List ℚ)`. -/
def eyeListQ (n : ℕ) : List (List ℚ) :=
  (List.range n).map fun i => (List.range n).map fun j => if i = j then 1 else 0

/-- Helper: one Gauss–Jordan pivot step at column `j`. -/
def gjPivotStep (n j : ℕ) (U : List (List ℚ)) (det : ℚ) : Option (List (List ℚ) × ℚ) :=
  match U[j]? with
  | none => none
  | some rowJ =>
    match rowJ[j]? with
    | none => none
    | some piv =>
      if piv ≤ 0 then none
      else
        let normRow := rowJ.map (· / piv)
        let nextU := (List.range n).map fun i =>
          if i = j then normRow
          else
            match U[i]? with
            | none => []
            | some rowI =>
              let factor := rowI[j]?.getD 0
              if factor = 0 then rowI
              else List.zipWith (fun x y => x - factor * y) rowI normRow
        some (nextU, det * piv)

/-- 6. Computable exact rational Gauss–Jordan inversion of SPD matrix returning `(H⁻¹, det)`. -/
def gaussJordanInvComp (H : List (List ℚ)) : Option (List (List ℚ) × ℚ) :=
  let n := H.length
  let aug := List.zipWith (· ++ ·) H (eyeListQ n)
  let rec go (j : ℕ) (cur : List (List ℚ)) (det : ℚ) : Option (List (List ℚ) × ℚ) :=
    if _h : j < n then
      match gjPivotStep n j cur det with
      | none => none
      | some (nextU, nextDet) => go (j + 1) nextU nextDet
    else
      some (cur.map (·.drop n), det)
  termination_by n - j
  go 0 aug 1

/-- Computable rational metric state matching `Metric` in `verify.py`. -/
structure MetricStateQ where
  n : ℕ
  m : ℕ
  z : List ℚ
  rows : List (List ℚ × ℚ)
  slacks : List ℚ
  matA : List (List ℚ)
  matH : List (List ℚ)
  matV : List (List ℚ)
  detH : ℚ
  ell : List ℚ
  grad : List ℚ
  res2 : ℚ
  score : ℚ
  deriving Repr

/-- Transpose an `m × n` list-matrix into `n × m`. -/
def transposeQ (n : ℕ) (M : List (List ℚ)) : List (List ℚ) :=
  (List.range n).map fun j => M.map fun row => row[j]?.getD 0

/-- 7. Computable exact rational metric & hybrid-barrier state evaluation. -/
def metricComp (rows : List (List ℚ × ℚ)) (z : List ℚ) : Option MetricStateQ :=
  let n := z.length
  let m := rows.length
  let slacks := rows.map fun (a, ρ) => ρ - dotListQ a z
  if slacks.any (· ≤ 0) then none
  else
    let matA := List.zipWith (fun (row : List ℚ × ℚ) (s : ℚ) => row.1.map (· / s)) rows slacks
    let cols := transposeQ n matA
    let matH := cols.map fun u => cols.map fun v => dotListQ u v
    match gaussJordanInvComp matH with
    | none => none
    | some (matV, detH) =>
      let matAV := matA.map fun a => matVecQ matV a
      let ell := List.zipWith dotListQ matA matAV
      let coeff := ell.map (· + lamQ)
      let grad := cols.map fun col => dotListQ coeff col
      let res2 := quadFormQ matV grad
      let prodRat := (List.zipWith (fun (row : List ℚ × ℚ) (s : ℚ) => row.2 / s) rows slacks).foldl (· * ·) 1
      let score := detH ^ 8 * prodRat
      some { n, m, z, rows, slacks, matA, matH, matV, detH, ell, grad, res2, score }

/-- Computable ratio grid `(D, δ)` matching `ratio_grid` in `verify.py`. -/
def ratioGridComp (n m : ℕ) : ℕ × ℚ :=
  let D := sepD n
  let B : ℚ := 64 * (m : ℚ)
  let delta : ℚ := etaQ / (32 * (n : ℚ) * B * B * (D : ℚ) * (D : ℚ))
  (D, delta)

/-- 8. Computable zero-query agreement merge pass (Section 3, eq. (6)). -/
def mergeBlocksComp (n : ℕ) (blocks : List (Fin n × Finset (Fin n)))
    (matV : List (List ℚ)) (m : ℕ) : List (Fin n × Finset (Fin n)) :=
  let B : ℚ := 64 * (m : ℚ)
  let coeff : ℚ := 16 * B * B
  let Ventry (i j : Fin n) : ℚ := (matV[i.val]?.getD [])[j.val]?.getD 0
  let canMerge (i j : Fin n) : Bool :=
    decide (coeff * (Ventry i i + Ventry j j - 2 * Ventry i j) < 1)
  blocks.foldl (fun kept (rep, blk) =>
    if kept.any (fun (r, _) => canMerge rep r) then
      let rec mergeFirst : List (Fin n × Finset (Fin n)) → List (Fin n × Finset (Fin n))
        | [] => []
        | (r, b) :: rest =>
          if canMerge rep r then (r, b ∪ blk) :: rest
          else (r, b) :: mergeFirst rest
      mergeFirst kept
    else
      kept ++ [(rep, blk)]) []

/-- Coincident-event aggregation on sorted `(index, delta)` events (Section 4 v1.1.0). -/
def aggregateEventsQ : List (ℕ × ℤ) → List (ℕ × ℤ)
  | [] => []
  | [(j, d)] => [(j, d)]
  | (j1, d1) :: (j2, d2) :: rest =>
    if j1 = j2 then aggregateEventsQ ((j1, d1 + d2) :: rest)
    else (j1, d1) :: aggregateEventsQ ((j2, d2) :: rest)
termination_by xs => xs.length

/-- Insertion sort on `(ℕ × ℤ)` by index. -/
def sortEventsByIdx : List (ℕ × ℤ) → List (ℕ × ℤ)
  | [] => []
  | x :: xs =>
    let rec ins (a : ℕ × ℤ) : List (ℕ × ℤ) → List (ℕ × ℤ)
      | [] => [a]
      | y :: ys => if a.1 ≤ y.1 then a :: y :: ys else y :: ins a ys
    ins x (sortEventsByIdx xs)

/-- 9. Computable Section 4 weighted joining rule via exact root-sorting, clipping,
empty-interval discarding, and coincident-event sweep. -/
def joinSweepComp (left right : List ℚ)
    (leftCharges rightCharges : List ((ℕ × ℕ) × ℕ)) :
    List ℚ × List ((ℕ × ℕ) × ℕ) :=
  let W := (leftCharges.map Prod.snd).foldl (· + ·) 0 +
           (rightCharges.map Prod.snd).foldl (· + ·) 0
  if W = 0 then
    (List.zipWith (fun x y => x + y / 2) left right, [])
  else
    let K0 := Nat.log 2 (16 * W) + 1
    let G := 2 ^ (K0 + 1)
    let tagged :=
      leftCharges.map (fun ((i, j), w) => (true, i, j, w)) ++
      rightCharges.map (fun ((i, j), w) => (false, i, j, w))
    let rawEvents :=
      tagged.foldl (fun evs (isL, i, j, w) =>
        let a := left[i]?.getD 0 - left[j]?.getD 0
        let b := right[i]?.getD 0 - right[j]?.getD 0
        let c0 := if isL then |a| else |b|
        (List.range K0).foldl (fun acc h =>
          let thresh := c0 / ((4 : ℚ) ^ h)
          let (lo, hi) := sweepIntervalQ G a b thresh
          if lo < hi then
            let delta : ℤ := ((w * 2 ^ h : ℕ) : ℤ)
            (lo, delta) :: (hi, -delta) :: acc
          else acc) evs) [(0, (0 : ℤ))]
    let agg := aggregateEventsQ (sortEventsByIdx rawEvents)
    let rec scan (charge : ℤ) : List (ℕ × ℤ) → ℕ
      | [] => 0
      | (idx, d) :: rest =>
        let nxt := charge + d
        if nxt ≤ (16 * W : ℤ) then idx else scan nxt rest
    let jStar := scan (W : ℤ) agg
    let t := gridPointQ G jStar
    let v := List.zipWith (fun x y => x + y * t) left right
    let outCharges := tagged.map fun (isL, i, j, w) =>
      let a := left[i]?.getD 0 - left[j]?.getD 0
      let b := right[i]?.getD 0 - right[j]?.getD 0
      let c0 := if isL then |a| else |b|
      let val := |v[i]?.getD 0 - v[j]?.getD 0|
      let rec upd (h : ℕ) (curW : ℕ) (curC : ℚ) : ℕ :=
        match h with
        | 0 => curW
        | h' + 1 => if curC ≤ val then curW else upd h' (2 * curW) (curC / 4)
      ((i, j), upd K0 w c0)
    (v, outCharges)

/-- Helper: combine a layer of binary-tree nodes pairwise. -/
def pairLayerComp :
    List (List ℚ × List ((ℕ × ℕ) × ℕ)) → List (List ℚ × List ((ℕ × ℕ) × ℕ))
  | [] => []
  | [x] => [x]
  | (x, A) :: (y, B) :: rest => joinSweepComp x y A B :: pairLayerComp rest

/-- 10. Computable deterministic weighted binary-tree coordinate separator (Proposition 8). -/
def separateCoordsComp (M : MetricStateQ) (reps : List ℕ) : List ℚ × ℚ :=
  let n := M.n
  let (_, delta) := ratioGridComp n M.m
  let leaves0 := M.matV.map fun col => (col.map (fun v => v * etaQ / (n : ℚ)), ([] : List ((ℕ × ℕ) × ℕ)))
  -- Generate unordered pairs (p, q) with p < q from reps
  let rec allPairs : List ℕ → List (ℕ × ℕ)
    | [] => []
    | p :: ps => ps.map (fun q => (p, q)) ++ allPairs ps
  let pairs := allPairs reps
  let addPair (leaves : List (List ℚ × List ((ℕ × ℕ) × ℕ))) (pq : ℕ × ℕ) :=
    let (i, j) := pq
    let vi := |(M.matV[i]?.getD [])[i]?.getD 0 - (M.matV[i]?.getD [])[j]?.getD 0|
    let vj := |(M.matV[j]?.getD [])[i]?.getD 0 - (M.matV[j]?.getD [])[j]?.getD 0|
    let target := if vj ≤ vi then i else j
    leaves.mapIdx fun idx (vec, ch) =>
      if idx = target then (vec, ((i, j), 1) :: ch) else (vec, ch)
  let initLayer := pairs.foldl addPair leaves0
  let rec reduce (fuel : ℕ) (layer : List (List ℚ × List ((ℕ × ℕ) × ℕ))) :
      List ℚ × List ((ℕ × ℕ) × ℕ) :=
    match fuel, layer with
    | _, [] => (M.z, [])
    | _, [single] => single
    | 0, x :: _ => x
    | f + 1, _ => reduce f (pairLayerComp layer)
  let (vRoot, rootCharges) := reduce (n + 1) initLayer
  let (x, _) := joinSweepComp M.z vRoot [] rootCharges
  (x, delta)

/-- 11. Computable short dyadic prefix cut vector `b` from prefix values (Lemma 3). -/
def roundedRowComp (n : ℕ) (order : List ℕ) (values : List ℚ) (delta : ℚ) :
    Option (List ℚ) :=
  match values with
  | [] => none
  | v0 :: vs =>
    let c := vs.foldl min v0
    let inner := (values.drop 1).dropLast
    let h := inner.map (fun v => v - c)
    let total := h.foldl (· + ·) 0
    if total ≤ 0 then none
    else
      let T := pow2AtLeastComp (16 * (n : ℚ) / delta)
      let pairs := List.zip order (order.drop 1)
      let entries := List.zip pairs h
      let b0 := List.replicate n (0 : ℚ)
      let addAt (vec : List ℚ) (idx : ℕ) (d : ℚ) : List ℚ :=
        vec.mapIdx fun r x => if r = idx then x + d else x
      let b := entries.foldl (fun acc ((i, j), hj) =>
        let lo := floorRatioComp hj total T
        let w : ℚ := (lo : ℚ) / (2 * (T : ℚ))
        addAt (addAt acc i w) j (-w)) b0
      some b

/-- 12. Computable dyadic offset `ρ = bᵀ z + u` via binary search (Lemma 9). -/
def regularOffsetComp (M : MetricStateQ) (b : List ℚ) (delta : ℚ) : ℚ :=
  let v := quadFormQ M.matV b
  let B : ℚ := 64 * (M.m : ℚ)
  let J := pow2AtLeastComp (16 * (B + 1) / delta)
  let rec bs (lo hi : ℕ) : ℕ → ℕ
    | 0 => hi
    | fuel + 1 =>
      if hi ≤ lo + 1 then hi
      else
        let mid := (lo + hi) / 2
        if (mid : ℚ) * (mid : ℚ) ≥ 16 * (J : ℚ) * (J : ℚ) * v then
          bs lo mid fuel
        else
          bs mid hi fuel
  let jStar := bs 0 (4 * J) (4 * J + 2)
  let u : ℚ := (jStar : ℚ) / (J : ℚ)
  dotListQ b M.z + u

/-- Computable dyadic floor rounding to multiples of `1 / N`. -/
def gridRoundQ (x : ℚ) (N : ℕ) : ℚ :=
  (Int.floor (x * (N : ℚ)) : ℚ) / (N : ℚ)

/-- Computable center grid denominator `N` (Section 6). -/
def centerGridComp (rows : List (List ℚ × ℚ)) : ℕ :=
  let m := rows.length
  let least := match rows with
    | [] => 1
    | (_, r0) :: rest => rest.foldl (fun acc (_, r) => min acc r) r0
  pow2AtLeastComp ((65536 : ℚ) * (1 + 64 * ((m - 1 : ℕ) : ℚ)) * (m : ℚ) * (m : ℚ) / (tauQ * least))

/-- 13. Computable bounded-step rational descent step (Section 6, Proposition 14). -/
def descentStepComp (M : MetricStateQ) (N : ℕ) : Option MetricStateQ :=
  let rec findU (U : ℕ) : ℕ → ℕ
    | 0 => U
    | fuel + 1 => if M.res2 ≤ (U : ℚ) * (U : ℚ) then U else findU (2 * U) fuel
  let U := findU 1 (M.m + 16)
  let step := matVecQ M.matV M.grad
  let nextZ := List.zipWith (fun y d => gridRoundQ (y - d / (16 * (U : ℚ))) N) M.z step
  metricComp M.rows nextZ

/-- 14. Computable terminal Birkhoff decoder on `Fin k` (Section 7.1, Proposition 17). -/
def terminalDecodeComp {k : ℕ} (F : Finset (Fin k) → ℚ) : Fin k → Finset (Fin k) :=
  let c := ((Finset.range (k + 1)).image (fun j => F (stdPrefix k j))).min'
    ⟨F (stdPrefix k 0), Finset.mem_image_of_mem _ (Finset.mem_range.mpr (Nat.zero_lt_succ k))⟩
  let step (j : Fin k) (R : Fin k → Finset (Fin k)) : Fin k → Finset (Fin k) :=
    fun i =>
      if j.val < i.val then
        if c < F (stdPrefix k j.val ∪ R i) then insert j (R i) else R i
      else R i
  let rec go : ℕ → (Fin k → Finset (Fin k))
    | 0 => fun i => {i}
    | s + 1 =>
      let prev := go s
      if h : k - 1 > s then step ⟨k - 2 - s, by omega⟩ prev else prev
  go (k - 1)

/-- Computable full Birkhoff representation expansion to `Fin n` for a rational block function. -/
def terminalBirkhoffComp {n k : ℕ} (hk : 0 < k) (P : BlockPartition n k)
    (f : Finset (Fin n) → ℚ) : BirkhoffRep n :=
  let F : Finset (Fin k) → ℚ := fun X => f (expandBlocks P X)
  let c := ((Finset.range (k + 1)).image (fun j => F (stdPrefix k j))).min'
    ⟨F (stdPrefix k 0), Finset.mem_image_of_mem _ (Finset.mem_range.mpr (Nat.zero_lt_succ k))⟩
  let R := terminalDecodeComp F
  { forcedIn := if c < F ∅ then P.block ⟨0, hk⟩ else ∅
    allowed := if c < F Finset.univ then Finset.univ \ P.block ⟨k - 1, by omega⟩ else Finset.univ
    req := fun u =>
      match findBlock P u with
      | some r => expandBlocks P (R r)
      | none => {u} }

/-- Initial cube rows `± e_rᵀ y ≤ 1` in `List (List ℚ × ℚ)`. -/
def cubeRowsQ (n : ℕ) : List (List ℚ × ℚ) :=
  (List.range n).flatMap fun r =>
    let ePos := (List.range n).map fun j => if j = r then (1 : ℚ) else 0
    let eNeg := (List.range n).map fun j => if j = r then (-1 : ℚ) else 0
    [(ePos, 1), (eNeg, 1)]

/-- Sort blocks by decreasing coordinate of `x : List ℚ`. -/
def sortBlocksDesc {n : ℕ} (x : List ℚ) :
    List (Fin n × Finset (Fin n)) → List (Fin n × Finset (Fin n))
  | [] => []
  | b :: bs =>
    let rec ins (a : Fin n × Finset (Fin n)) :
        List (Fin n × Finset (Fin n)) → List (Fin n × Finset (Fin n))
      | [] => [a]
      | y :: ys =>
        if x[y.1.val]?.getD 0 ≤ x[a.1.val]?.getD 0 then a :: y :: ys
        else y :: ins a ys
    ins b (sortBlocksDesc x bs)

/-- Prefix sets from an ordered block list. -/
def blockPrefixes {n : ℕ} (ordered : List (Fin n × Finset (Fin n))) : List (Finset (Fin n)) :=
  let rec go (acc : Finset (Fin n)) : List (Fin n × Finset (Fin n)) → List (Finset (Fin n))
    | [] => [acc]
    | (_, blk) :: rest => acc :: go (acc ∪ blk) rest
  go ∅ ordered

/-- Computable terminal Birkhoff decoding directly on an ordered block list. -/
def decodeOrderedListComp {n : ℕ} (f : Finset (Fin n) → ℚ)
    (ordered : List (Fin n × Finset (Fin n))) (c : ℚ) : BirkhoffRep n :=
  let k := ordered.length
  let prefs := blockPrefixes ordered
  let blkAt (idx : ℕ) : Finset (Fin n) := (ordered[idx]?.map Prod.snd).getD ∅
  let prefAt (idx : ℕ) : Finset (Fin n) := prefs[idx]?.getD ∅
  let initR : List (Finset (Fin n)) := (List.range k).map blkAt
  let step (j : ℕ) (R : List (Finset (Fin n))) : List (Finset (Fin n)) :=
    R.mapIdx fun i Ri =>
      if j < i then
        if c < f (prefAt j ∪ Ri) then Ri ∪ blkAt j else Ri
      else Ri
  let finalR := ((List.range (k - 1)).reverse).foldl (fun R j => step j R) initR
  let forcedIn := if c < f ∅ then blkAt 0 else ∅
  let allowed := if c < f Finset.univ then Finset.univ \ blkAt (k - 1) else Finset.univ
  let req (u : Fin n) : Finset (Fin n) :=
    match (List.range k).find? (fun i => u ∈ blkAt i) with
    | some i => finalR[i]?.getD {u}
    | none => {u}
  { forcedIn, allowed, req }

/-- Summary result of an end-to-end computable SFM solve. -/
structure SFMSolveResult (n : ℕ) where
  minValue : ℚ
  witness : Finset (Fin n)
  birkhoff : BirkhoffRep n
  rounds : ℕ
  queries : ℕ
  merges : ℕ
  cuts : ℕ

/-- 15. Computable end-to-end deterministic strongly polynomial SFM solver (fuel-bounded,
using literal bounded-step rational descent and `decodeOrderedListComp`; exercised via
concrete `#eval` tests). -/
def sfmSolveComp {n : ℕ} (f : Finset (Fin n) → ℚ) (outerFuel descentFuel : ℕ) :
    Option (SFMSolveResult n) :=
  if n = 0 then
    some { minValue := f ∅, witness := ∅, birkhoff := ⟨∅, ∅, fun u => {u}⟩,
           rounds := 1, queries := 1, merges := 0, cuts := 0 }
  else
    let initBlocks : List (Fin n × Finset (Fin n)) :=
      (List.finRange n).map fun i => (i, {i})
    match metricComp (cubeRowsQ n) (List.replicate n (0 : ℚ)) with
    | none => none
    | some initM =>
      let rec recenter (fuel : ℕ) (M : MetricStateQ) (N : ℕ) : Option MetricStateQ :=
        if M.res2 ≤ tauQ * tauQ then some M
        else
          match fuel with
          | 0 => none
          | fuel' + 1 =>
            match descentStepComp M N with
            | none => none
            | some M' => recenter fuel' M' N
      let rec loop (fuel : ℕ) (M : MetricStateQ) (blocks : List (Fin n × Finset (Fin n)))
          (rounds queries merges cuts : ℕ) : Option (SFMSolveResult n) :=
        match fuel with
        | 0 => none
        | fuel' + 1 =>
          let merged := mergeBlocksComp n blocks M.matV M.m
          let newMerges := merges + (blocks.length - merged.length)
          let (x, delta) :=
            if merged.length > 1 then
              separateCoordsComp M (merged.map (fun b => b.1.val))
            else (M.z, (1 : ℚ))
          let ordered := sortBlocksDesc x merged
          let prefs := blockPrefixes ordered
          let vals := prefs.map f
          let rounds1 := rounds + 1
          let queries1 := queries + prefs.length
          match roundedRowComp n (ordered.map (fun b => b.1.val)) vals delta with
          | none =>
            let c := match vals with | [] => f ∅ | v0 :: vs => vs.foldl min v0
            let wit := (List.zip prefs vals).find? (fun (_, v) => v = c)
              |>.map Prod.fst |>.getD ∅
            let k := ordered.length
            let rep := decodeOrderedListComp f ordered c
            let decRounds := k - 1
            let decQueries := k * (k - 1) / 2
            some { minValue := c, witness := wit, birkhoff := rep,
                   rounds := rounds1 + decRounds, queries := queries1 + decQueries,
                   merges := newMerges, cuts := cuts }
          | some b =>
            let rho := regularOffsetComp M b delta
            let newRows := M.rows ++ [(b, rho)]
            let N := centerGridComp newRows
            match metricComp newRows M.z with
            | none => none
            | some M0 =>
              match recenter descentFuel M0 N with
              | none => none
              | some Mnext =>
                loop fuel' Mnext merged rounds1 queries1 newMerges (cuts + 1)
      loop outerFuel initM initBlocks 0 0 0 0

end StronglyPolySFM.SpecDefs
