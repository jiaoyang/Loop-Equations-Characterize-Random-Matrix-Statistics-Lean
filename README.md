# Loop Equations Characterize Random Matrix Statistics — Lean formalization

Lean statements and proofs of Theorems **1.5, 1.9, 1.11, and 1.12** from Paul Bourgade and Jiaoyang Huang, [*Loop Equations Characterize Random Matrix Statistics*, arXiv:2607.07617v2](https://arxiv.org/abs/2607.07617v2), for **every positive rational β**.

**Accompanying manuscript** · [Read the PDF](article/characterization.pdf) · [Self-contained LaTeX source](article/characterization.tex) · [Version notes](article/README.md)

[Proof coverage](COVERAGE.md) · [Theorem 6.5 in Lean](THEOREM65.md) · [Verification results](verification/summary.json)

| Theorem | Result | Source |
|---|---|---|
| 1.5 | The exact bulk loop hierarchy identifies the Sineβ law. | [Theorem15.lean](BourgadeHuang/RationalBulk/Theorem15.lean) |
| 1.9 | The event-restricted approximate bulk hierarchy implies vague convergence in law to Sineβ. | [Theorem19.lean](BourgadeHuang/RationalBulk/Theorem19.lean) |
| 1.11 | The exact edge loop hierarchy identifies the Airyβ law. | [Theorem11.lean](BourgadeHuang/RationalEdge/Theorem11.lean) |
| 1.12 | The event-restricted approximate edge hierarchy implies vague convergence in law to Airyβ. | [Theorem12.lean](BourgadeHuang/RationalEdge/Theorem12.lean) |

Sineβ and Airyβ are constructed from the actual Gaussian β bulk and soft-edge ensembles. The proofs establish full-sequence convergence and independence of the reference subsequence. The four endpoints derive the needed moment estimates, tightness, limiting equations, and uniqueness internally.

Import the complete formalization with:

```lean
import BourgadeHuang

#check BourgadeHuang.RationalBulk.bourgade_huang_theorem_1_5
#check BourgadeHuang.RationalBulk.bourgade_huang_theorem_1_9
#check BourgadeHuang.RationalEdge.bourgade_huang_theorem_1_11
#check BourgadeHuang.RationalEdge.bourgade_huang_theorem_1_12
```

Each theorem has an `_unbundled` version exposing its assumptions, an `_anchored` version identifying or converging the joint counting-state and anchor law, and a `_paper` version using the article's real-order moment hypotheses. For example:

```lean
#check BourgadeHuang.RationalBulk.bourgade_huang_theorem_1_5_paper
#check BourgadeHuang.RationalBulk.bourgade_huang_theorem_1_9_paper
#check BourgadeHuang.RationalEdge.bourgade_huang_theorem_1_11_paper
#check BourgadeHuang.RationalEdge.bourgade_huang_theorem_1_12_paper
```

## Build and audit

The project pins Lean **4.19.0** and mathlib **v4.19.0**. Install [Lean's version manager, elan](https://lean-lang.org/install/manual/), Git, and Python 3. Keep `lean-toolchain` and `lake-manifest.json` unchanged to reproduce the pinned environment. From the repository directory:

```bash
lake exe cache get
bash scripts/check.sh
```

The check script runs the source audit, `lake build`, and `lake env lean Audit.lean`. The Lean audit permits only `propext`, `Classical.choice`, and `Quot.sound`. The source audit checks proof placeholders, custom axioms, and module reachability. These checks complement mathematical review of the definitions and hypotheses.

On success, the script refreshes the logs, module list, dated summary, and SHA-256 manifest in [`verification/`](verification/) from the same run. It checks that the source did not change during verification. Failed runs return a nonzero exit status and retain their logs in the ignored `.verification-runs/` directory; the previous successful snapshot remains a historical record.

To check that the current files still match a recorded snapshot without rebuilding:

```bash
python3 scripts/verify.py --check-snapshot
```

This checks file integrity, not the proofs again. Run `bash scripts/check.sh` after changing source or publication files to refresh the evidence. The [GitHub Actions workflow](.github/workflows/verify.yml) runs the same checks on pushes and pull requests and provides downloadable logs. CI does not commit regenerated verification records back to the repository.

The `.lake/` dependency and build cache is intentionally excluded from Git. Commit the Lean source, `lean-toolchain`, `lakefile.toml`, and `lake-manifest.json`.

See [COVERAGE.md](COVERAGE.md) for the proof structure and precise scope. The edge proof expands the normalized square-free jets in a basis of `2^d` radial modes and eliminates every nonphysical coefficient. [BranchSelection.lean](BourgadeHuang/EdgeCMS/BranchSelection.lean) states the radial result. The four law identification and convergence results concern rational β.

### Theorem 6.5 for positive real β

[Theorem65Rank.lean](BourgadeHuang/EdgeCMS/Theorem65Rank.lean) proves part (i) for every collision-free point. [Theorem65Sector.lean](BourgadeHuang/EdgeCMS/Theorem65Sector.lean) constructs independent holomorphic solutions on each ordered sector with prescribed jets at one point. [Theorem65Article.lean](BourgadeHuang/EdgeCMS/Theorem65Article.lean) proves that the estimates in (6.44) and (6.45) of the accompanying manuscript agree with the Lean formulation. The construction of a family with all the prescribed Airy asymptotics in part (ii) remains open in Lean. The proofs of Theorems 1.11 and 1.12 use the radial result above. See [the proof guide](THEOREM65.md).

## License and citation

The Lean formalization is by **Jiaoyang Huang**, copyright 2026, and is distributed under the [MIT License](LICENSE). Dependencies retain their own licenses; mathlib is licensed under Apache-2.0.

Please cite the mathematical article as:

> Paul Bourgade and Jiaoyang Huang. *Loop Equations Characterize Random Matrix Statistics*. arXiv:2607.07617v2, 2026. [Article](https://arxiv.org/abs/2607.07617v2).

[CITATION.cff](CITATION.cff) records the formalization author and provides the paper as the preferred scholarly citation. The formalization's package version is recorded in `lakefile.toml`.
