# Theorem 6.5 in Lean

The reference here is Theorem 6.5 on pages 52–53 of the [accompanying manuscript](article/characterization.pdf#page=52). All names below are in `BourgadeHuang.EdgeCMS`. All source paths are relative to `BourgadeHuang/EdgeCMS/`.

## What Lean proves

| Article claim | Checked result | Where to look |
|---|---|---|
| Proposition 8.1 | The three commutators in unified charge notation | `EdgeCommutator.lean`, `edgeOperator_commutator` |
| 6.5(i) | The complex space of holomorphic solution germs has dimension $2^{n+m}$ at every collision-free point, for every real $\beta>0$ | `Theorem65Rank.lean`, `theorem_6_5_i` |
| 6.5(ii), ordered domain | Every prescribed square-free jet extends to a solution on the entire descending real-part chamber containing the sector | `Theorem65Sector.lean`, `Theorem65.convex_extension` |
| 6.5(ii), independent solutions | Each sector has $2^{n+m}$ linearly independent holomorphic solutions for every positive threshold $D$ | `Theorem65Sector.lean`, `Theorem65.sector_existence` |
| 6.5(ii), pair logarithms | Holomorphic logarithms exist simultaneously for all sign choices | `Theorem65Logs.lean`, `Theorem65.sector_logs` |
| Section 8, last independence step | Sufficiently small perturbations of the normalized character matrix give independence | `Theorem65Sector.lean`, `Theorem65.independent_of_normalized_jets` |
| (6.44) and (6.45) | The two estimates with the article's separate index sets are equivalent to `CorrectionBounds` | [Theorem65Article.lean](BourgadeHuang/EdgeCMS/Theorem65Article.lean), `revised_bounds_iff` |
| 6.5(ii), asymptotic family | `revised_sectorial_iff` translates the estimates in the existence statement. Proving existence with those estimates is still open in Lean. | [Theorem65.lean](BourgadeHuang/EdgeCMS/Theorem65.lean), `Corrected` and [Theorem65Article.lean](BourgadeHuang/EdgeCMS/Theorem65Article.lean) |
| (8.46) | Given the phase bound, the scalar lower bound holds for every positive β and nonempty index pair. | `Theorem65Article.lean`, `uniform_gap` |

## How the dimension proof works

Let $d=n+m$. For each subset $S\subseteq\{1,\ldots,d\}$ take the mixed derivative that differentiates once in every coordinate of $S$. The empty component is the function itself.

1. The linear potentials change the bulk commutators by explicit multiplication terms. The resulting edge identity resolves the two possible reductions when a derivative word contains two repeated indices. `RankRows`, `RankReduction`, `RankSymbols`, and `RankConfluence` adapt the existing differential-operator calculus to the actual linear potential. The weights in that reduction count formal orders. They give no decay estimate.
2. `RankConnection` and `RankCurvature` construct the first-order connection on these jets and prove its flatness using the reduction identities on arbitrary holomorphic test functions.
3. `RankPicard`, `RankResolvent`, and `RankTransport` solve the initial-value problem on straight segments. Iterated integration gives a bound by $M^k/k!$ for the powers of the integral operator. The resulting inverse depends holomorphically on the complex endpoint.
4. `RankRadial` and `RankFlat` prove that the endpoint function satisfies every coordinate equation near the base point. Flatness makes each transverse error, multiplied by the ray parameter, solve the homogeneous transport equation with zero initial data. The empty component therefore solves the actual edge PDE. Its prescribed derivatives are exactly the input vector.
5. `Theorem65Rank` defines the germ space as a submodule of Lean's `Filter.Germ`. Evaluation of the square-free derivatives and passage to germs have the same kernel. Surjectivity gives a linear equivalence with $\mathbb C^{2^d}$. The proof needs only collision freedom. There is no rationality, balance, or half-plane assumption.

## What remains at infinity

Analytic continuation extends the local equations across the convex chamber. For the independent sector family the prescribed jets at one point are the sign characters $\prod_{i\in S}\sigma_i$. A sign label on these finite-point data does not establish the asymptotics of that branch. The missing step is to select solutions whose ratios to the specified Airy products and signed root factors satisfy the uniform bounds as the separation grows.

## The estimates in the accompanying manuscript

Equation (6.44) bounds $W-1$. Equation (6.45) bounds derivatives of $W$ with $|I|+|A|>0$. Combining the two blocks into a single subset $S$ gives

$$
\left|\partial_S W-\mathbf{1}_{S=\varnothing}\right|
\le C r^{-(|S|+3/2)}.
$$

Here $r$ ranges over positive lower bounds for all coordinate norms and pairwise distances. In positive dimension their largest common lower bound is the separation scale in the article. The equivalence `revised_sectorial_iff` keeps the other conventions of `SectorialConclusion` fixed. In particular the formal statement chooses logarithms on each sector and requires one constant for all sectors and signs.

The historical definitions `AsPrinted` and `PrintedBounds` refer to a previous draft that allowed the empty derivative in (6.45). The theorem `not_as_printed` rules out that earlier formulation only.

In (8.46), $2|I|+\beta|A|\ge\min\{2,\beta\}$ for a nonempty pair. The lemma `uniform_gap` derives a positive lower bound from that inequality and the assumed phase estimate. It covers only the numerical step of Proposition 8.5.

The statement uses the two-ray contour definition of Ai and the rotations and rescalings in the article. No asymptotic estimates for that integral are assumed. The four probability theorems still use their existing proofs.

## Checking the files

Run `python3 scripts/verify.py --check-snapshot` to compare the files with the saved verification record. Run `bash scripts/check.sh` to rebuild and audit the theorem dependencies. The following commands can also be checked in Lean.

```lean
import BourgadeHuang
open BourgadeHuang.EdgeCMS
#check theorem_6_5_i
#check Theorem65.jetEquiv
#check Theorem65.convex_extension
#check Theorem65.sector_existence
#check Theorem65.sector_logs
#check Theorem65.revised_bounds_iff
#check Theorem65.revised_sectorial_iff
#check Theorem65.uniform_gap
#print Theorem65.Corrected
```
