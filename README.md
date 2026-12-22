# Deterministic Near-Linear Adaptive Depth for Strongly Polynomial Submodular Minimization

**Qian Peng** · [0009-0009-2486-2485](https://orcid.org/0009-0009-2486-2485) · Corresponding author · [qianpeng@student.unimelb.edu.au](mailto:qianpeng@student.unimelb.edu.au)  
**Peiwei Wu** · [0009-0008-3096-1669](https://orcid.org/0009-0008-3096-1669)

Preprint dated December 23, 2026 · Package version 1.1.0 · [Concept DOI 10.5281/zenodo.25539373](https://doi.org/10.5281/zenodo.25539373) · [v1.1.0 DOI 10.5281/zenodo.25540655](https://doi.org/10.5281/zenodo.25540655)

[Read the manuscript](main.pdf) · [LaTeX source](main.tex) · [Exact verifier](verify.py) · [Citation](CITATION.cff) · [Preprint metadata](.zenodo.json) · [License](LICENSE)

## Main Result

Given exact value-oracle access to a submodular function $f \colon 2^V \to \mathbb{R}$ on $|V| = n \ge 2$ elements, there is a deterministic strongly polynomial algorithm returning the minimum value, a minimizing subset, and a complete Birkhoff representation of **every** minimizing subset (via forced-in elements, forced-out elements, and pairwise implications) with the following worst-case bounds:

| Resource | Worst-case bound |
| --- | ---: |
| Adaptive value-oracle rounds | $O(n \log(n+2))$ |
| Queries in one round (batch width) | at most $n + 1$ |
| Total value queries | $O(n^2 \log(n+2))$ |
| Auxiliary arithmetic operations and comparisons (dense algebra) | $\widetilde{O}(n^4)$ |

Replacing ordinary dense matrix products and inversions with fast matrix multiplication (exponent $\omega$) via recursive SPD Schur-complement inversion improves the auxiliary arithmetic operation count to $O(n^{\omega+1+\varepsilon})$ for each fixed $\varepsilon > 0$. The algorithm uses only exact additions, subtractions, multiplications, divisions, and order comparisons; it requires no range bound, integrality gap, or precision parameter for $f$. On rational oracle replies of bit length at most $L$, all intermediate rational encodings have length polynomial in $n$ and $L$, while the operation count is independent of $L$.

Together with the randomized $\Omega_a(n/\log n)$ round lower bound for batch width $n^a$ (Chakrabarty, Graur, Jiang, and Sidford, FOCS 2022) and the $\Omega(n^2/\log n)$ query lower bound for recovering all minimizers (Harvey 2008), both the adaptive depth and total query count for full-lattice recovery are tight up to $O(\log^2 n)$ factors.

## Overview of the Manuscript

- **Section 2 (One-round circuit & scale-free prefix cuts):** Queries all $k+1$ prefixes of a separated representative order in one parallel batch, subtracts the chain minimum $c$, lowers endpoints to $0$, and lifts the normalized greedy vector to representatives by summation by parts so that arbitrary value scales cancel identically.
- **Section 3 (Local metric & agreement merging):** Maintains a single full-dimensional localization polytope $K \subseteq [-1,1]^n$ with $0 \in \operatorname{int}(K)$ and a normalized hybrid barrier $\Psi(z) = \frac{1}{2}\log\det H(z) - \lambda\sum_i \log(s_i(z)/\rho_i)$. Whenever $(e_p - e_q)^T H(z)^{-1} (e_p - e_q) < 1/(16B^2)$, every minimizing indicator must agree on $p$ and $q$, allowing zero-query block merging without altering $K$, $\Psi$, or $z$.
- **Section 4 (Deterministic coordinate separation):** When no surviving pair can be merged, a deterministic weighted binary tree combines $n$ scaled columns of $H(z)^{-1}$ via an interval-sweep charging rule to produce $x \in \operatorname{int}(K)$ with $\|x - z\|_{H(z)} \le \eta$ and pairwise representative gaps at least $\delta = \eta / (32 n B^2 D^2)$.
- **Section 5 (Constant barrier progress):** Proves from scratch that every nonterminal cut insertion increases $\Phi = \min_K \Psi$ by at least $1/1024$.
- **Section 6 (Rational recentering):** Restores $\|\nabla\Psi_+(z)\|_{H_+(z)^{-1}} \le \tau$ in $O(1)$ dyadic-rounded local gradient steps using zero logarithms, square roots, or oracle queries.
- **Section 7 (Termination & terminal Birkhoff decoding):** Bounds total cut insertions by $O(n \log(n+2))$ via the origin barrier value $\Psi(0)$, and recovers all minimizers from the terminal zero-excess chain in at most $k - 1 \le n - 1$ additional parallel batches of width at most $k - 1$.
- **Section 8 (Strong polynomiality):** Establishes polynomial rational bit lengths for all stored centers, rows (jointly clearing row and slack dyadic denominators), and exact Schur-complement inverses, plus the $O(n^{\omega+1+\varepsilon})$ ($\forall\,\varepsilon>0$) fast-matrix-multiplication remark via recursive SPD block inversion.
- **Section 9 (Optional certified shortcuts):** Proves an exact rational certificate $32 Q_{K_+}(w) \ge 33 Q_K(z)$ allowing damped-Newton trial proposals while preserving all worst-case guarantees.
- **Section 10 (Comparison & exact checks):** Compares with prior work (Jiang 2023, Balkanski–Singer 2020, CGJS 2022/2023, Peng & Wu 2026, Dadush–Végh–Zambelli 2021, Ene & Nguyễn 2026, Bixby–Cunningham–Topkis 1985, Harvey 2008, Kelin Zhu 2026), includes the bounded-error counting proof of Harvey's $\Omega(n^2/\log n)$ query lower bound, and summarizes the exact finite verifier.

## Reproduce the Exact Checks

From the repository root, run:

```sh
python3 -I -B -W error verify.py
```

The verifier requires Python 3.9+ and uses only the standard library (exact `fractions.Fraction` arithmetic, single-threaded, zero external files or network calls). For an additional timed campaign (e.g., 61 seconds), pass `--stress 61`. A successful run ends with `PASS` and exit status `0`:

| Check | Coverage |
| --- | --- |
| Explicit constants & joining rule | Exact rational verification of selected constant inequalities in §§3, 5, 6, 9 plus adversarial cancellation/orientation tests of the weighted binary-tree join (§4). |
| Exhaustive ternary submodular tables | All 168 normalized ternary submodular functions on $n=3$, across all 4,032 permutation-and-split trials (2,184 distinct table/ordered-partition pairs; 3,528 retaining block representatives) and 1,590 terminal decoding trials (507 distinct; 1,086 retaining representatives). |
| Bipartite cut families | All 512 distinct minimizing families on $n=6$ from Harvey's lower-bound construction, verifying exact terminal Birkhoff recovery. |
| Skewed-weight metrics | 96 random skewed-weight instances ($n \in [2,8]$), exercising 104 agreement merges and 81 nonzero prefix cuts. |
| Complete end-to-end solver runs | 16 complete runs (including $n \in [0,6]$, weights up to $2^{4096}$, fractional replies, simultaneous endpoint restoration, and literal Newton-free §6 recentering): 59 batches, 190 queries, 9 merges, 2 regular insertions (each verified against $Q_+/Q \ge 64/63 > e^{1/64}$), 23 certified shortcuts, and 160 descent steps (each verified against $Q_+^{\mathrm{next}}/Q_+ \le 1 - \tau^2/4 < e^{-\tau^2/4}$). |

## Build the Manuscript

```sh
tectonic -X compile main.tex
```

The bibliography and TikZ diagram are self-contained inside `main.tex`; no external bibliography or graphics files are required.
