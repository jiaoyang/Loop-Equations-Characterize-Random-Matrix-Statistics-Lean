# Formalization scope and verification

The public entry point imports the four main theorem modules:

| Result | Endpoint module |
|---|---|
| Theorem 1.5 | `BourgadeHuang.RationalBulk.Theorem15` |
| Theorem 1.9 | `BourgadeHuang.RationalBulk.Theorem19` |
| Theorem 1.11 | `BourgadeHuang.RationalEdge.Theorem11` |
| Theorem 1.12 | `BourgadeHuang.RationalEdge.Theorem12` |

Each result has an `_unbundled` statement, an `_anchored` statement, and a `_paper` statement. The `_paper` statements expose the article's positive real-order moment assumptions. The other versions use the weaker sufficient natural-order anchor moments. Theorem 1.9's `_paper` statement derives the anchor moments at `i` and applies the existing unbundled convergence theorem.

## Mathematical scope

The targets are the full Gaussian beta bulk and soft-edge scaling limits for positive rational beta. The states encode locally finite counting measures, multiplicities, and an admissible Nevanlinna anchor including the allowed affine term. The loop integrals use the literal mixed half-plane hierarchy, including coincident parameters. [COVERAGE.md](../COVERAGE.md) describes the definitions, hypotheses, proof dependencies, and scope of the four results.

The root also imports the [Theorem 6.5 development](../THEOREM65.md). It proves the exact local rank for positive real beta, independent holomorphic sector solutions with prescribed jets at one point, and the equivalence of the derivative bounds in the [accompanying manuscript](../article/characterization.pdf) with the Lean formulation. The Airy-normalized asymptotic construction in part (ii) remains open in Lean. The four main results are independent of that construction.

## Executed checks

Run `bash scripts/check.sh` from the repository directory after fetching the mathlib cache. It performs the following checks:

1. The source audit rejects proof placeholders, custom axiom declarations, and `native_decide`, and checks that every retained project module is reachable from the root import.
2. `lake build` checks the complete root library using the pinned Lean and mathlib versions.
3. `lake env lean Audit.lean` checks the named endpoints and the dependencies of every imported project theorem, including generated and private helpers. Only `propext`, `Classical.choice`, and `Quot.sound` are permitted.

A successful run publishes the accompanying logs, module list, timestamped `summary.json`, and `source-sha256.json`. The manifest is written last and excludes itself. Use `python3 scripts/verify.py --check-snapshot` to detect a changed, missing, or newly added project file. This integrity check does not execute Lean.

Failed or interrupted check commands do not replace the last successful snapshot. Their logs remain in `.verification-runs/`; the earlier snapshot describes its recorded files and date, not the result of the failed run. A snapshot is current only when its integrity check passes. During publication, the previous snapshot is retained under the run directory as `previous-verification` for recovery.

Kernel checking establishes the encoded propositions. Review of their correspondence to the article additionally concerns the mathematical definitions and hypotheses.
