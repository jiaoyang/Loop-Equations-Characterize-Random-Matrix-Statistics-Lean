# Statement and proof coverage

This project covers Bourgade–Huang Theorems **1.5, 1.9, 1.11, and 1.12**, including their proofs, for every `β : ℚ` with `0 < β`. The reference is *Loop Equations Characterize Random Matrix Statistics*, arXiv:2607.07617v2, 9 September 2026.

All module paths below are relative to `BourgadeHuang/`. Declaration names have the prefix `BourgadeHuang.`.

## The four statements

| Theorem | Declaration | Hypotheses and conclusion |
|---|---|---|
| 1.5 | `RationalBulk.bourgade_huang_theorem_1_5` | Finite moments and the exact mixed bulk loop hierarchy identify the pole counting law with `sineBetaLaw β hβ`. |
| 1.9 | `RationalBulk.bourgade_huang_theorem_1_9` | The full moment-weighted approximate bulk hierarchy on events of probability tending to one gives vague convergence in distribution to `sineBetaLaw β hβ`. |
| 1.11 | `RationalEdge.bourgade_huang_theorem_1_11` | Finite moments and the exact mixed edge loop hierarchy identify the pole counting law with `airyBetaLaw β hβ`. |
| 1.12 | `RationalEdge.bourgade_huang_theorem_1_12` | The corresponding event-restricted approximate edge hierarchy gives vague convergence in distribution to `airyBetaLaw β hβ`. |

The input `AnchoredCountingState` consists of a locally finite integer-valued counting measure and its admissible complex Nevanlinna value at `i`. Its constraint permits multiplicities and the nonnegative affine term. The associated Nevanlinna function, derivatives, and atomic-mass recovery are constructed analytically. State measurability is explicit.

The loop hierarchies include arbitrary auxiliary lengths, both halfplanes, and repeated spectral parameters. Coincident divided differences have their analytic values. The bulk loop expression contains `+1`; the edge expression contains `−w`. Moment estimates establish integrability of the loop expressions, so their equations do not rely on the convention for nonintegrable Bochner integrals.

The `_unbundled` endpoints expose every assumption. Natural-order moments at the anchor suffice. The `_paper` endpoints for all four theorems use finite positive real-order moments at every off-real parameter; these imply the anchor assumptions. For 1.9 and 1.12 these moments are restricted to the good events. Each `_anchored` endpoint additionally identifies or converges the complete joint state law.

## Approximate hierarchies

For Theorems 1.9 and 1.12, `EventWeightedHierarchy` requires measurable states and good events `A_N`, with `P(A_Nᶜ) → 0`. Moments are required only on `A_N`.

For each compact off-real parameter set and each auxiliary length `n`, a nonnegative sequence `ε_N → 0` bounds the norm of the restricted expected loop expression by

\[
\varepsilon_N\left(1+\int_{A_N}R_N^{\,n+2}\right).
\]

Here `coordinateMaximum` is the actual maximum of the Nevanlinna-function norms at the head and auxiliary parameters. Thus `n+2=p+1` for a hierarchy with `p=n+1` parameters, as in the article. The estimate is uniform over that compact parameter set.

There is no prescribed error rate or moment requirement outside the good events. Tightness, exponential anchor moments, exact limiting equations, and identification of every subsequential limit are conclusions of the proof. Vague convergence in law is stated using bounded continuous test functions on the space of locally finite counting measures with its vague topology.

## Actual Gaussian reference laws

The finite Gaussian β probability measure is built from the normalized Lebesgue density

\[
Z_{M,\beta}^{-1}
\exp\!\left(-\frac{\beta}{4M}\sum_{i=1}^{M}x_i^2\right)
\prod_{i<j}|x_i-x_j|^\beta.
\]

Positivity and finiteness of the partition function, justified integration by parts, and finite loop identities are proved, including the singular regime `0 < β < 1`.

The bulk particles near the origin define `sineBetaLaw` in the article's normalization. The soft-edge particles and centered transform are

\[
y_i=\frac{x_i-2M}{M^{1/3}},\qquad
s_M(w)=\sum_i\frac1{y_i-w}+M^{1/3}.
\]

They define `airyBetaLaw`. Compactness first produces actual Gaussian subsequential limits. Proved hierarchy uniqueness then supplies full-sequence convergence and independence of the chosen reference. The targets are therefore tied to these concrete ensembles, with no assumed reference-law uniqueness.

Relevant endpoints include `RationalBulk.gaussianBeta_full_convergence`, `RationalBulk.gaussianBeta_vague_full_convergence`, `RationalEdge.gaussianBetaEdge_full_convergence`, and `RationalEdge.gaussianBetaEdge_vague_full_convergence`.

## Proof organization

| Component | Principal modules |
|---|---|
| Representation, moments, tightness, and exact limiting hierarchies | Nevanlinna/counting-state modules; `RationalBulk` and `RationalEdge` modules `MomentBounds`, `FactorialMoments`, `Limits`, and event-reduction modules. |
| Bulk analytic uniqueness | Actual charged observables and their CMS equations; `CMS/PhysicalSectorialBasis`; rational coefficient identification, replication, and `RationalBulk/HierarchyUniqueness`. |
| Edge analytic uniqueness | `EdgeCMS/PhysicalGauge`, `PhysicalCoefficients`, `PhysicalNormalForm`, `PhysicalComparisonSystem`, `RadialSystem`, `ModeDirections`, `ModeGreen`, `ModeColumns`, `ModeExpansion`, `ModeScaling`, `RadialBasis`, and `BranchSelection`. |
| Actual observable bounds and law determination at the edge | `RationalEdge/PhysicalGaugeBounds`, `ChargedSectorialSolution`, `ChargedProportionality`, `LawDetermination`, and `HierarchyUniqueness`. |
| Concrete targets and final assembly | `RationalBulk/GaussianBetaLimit`, `RationalEdge/GaussianEdgeLimit`, and the four theorem modules. |

For exact characterization, ordinary moments and the exact hierarchy imply the exponential anchor integrability needed by intermediate uniqueness results. Applying the moment argument to a constant sequence proves this implication directly.

### Edge branch expansion and selection

Theorems 1.11 and 1.12 use the expansion and coefficient elimination strategy of the proof of the edge formula in Section 6. The space being expanded is the radial square-free jet system. The independent variable is the real dilation parameter in Airy coordinates.

1. The WKB gauge and the Airy coordinate map give the homogeneous system. The proof chooses a ray in the physical cone outside the finitely many hyperplanes where two phase differences have equal real parts. The empty flip set represents the physical signs \((\mathbf -,\mathbf +)\). Flipping a subset \(S\) of the signs changes the phase by \(-2\sum_{i\in S} c_i y_i\). Its real part is strictly positive for nonempty \(S\).
2. [`physical_radial_basis`](BourgadeHuang/EdgeCMS/BranchSelection.lean) constructs a family of \(2^d\) independent vector solutions of the actual radial system and proves that every solution on the tail has a unique expansion with constant coefficients. The proof rescales by subset degree, solves the equations for ratios of column entries by forward and backward integration, then restores the scalar amplitudes. It gives separate exponential upper and lower bounds for the weighted diagonal entry of each column.
3. The hierarchy bounds each normalized observable near the chosen ray. Cauchy estimates bound its scaled derivatives. [`Frame.recover` and `Frame.eliminate`](BourgadeHuang/EdgeCMS/ModeExpansion.lean) use a uniform bound on the inverse change of basis to exclude cancellation among growing terms. [`physical_mode_only`](BourgadeHuang/EdgeCMS/BranchSelection.lean) shows that the full scaled jet of each bounded observable is one constant times the empty-set column.
4. [`expectedChargedObservable_local_proportionality`](BourgadeHuang/RationalEdge/ChargedProportionality.lean) applies this result separately to two expectations. The reference coefficient is nonzero by analytic continuation and probability normalization. Equality of square-free jets up to the ratio of the coefficients yields proportional analytic germs. Continuation fixes the proportionality constant to one. Rational replication then determines the law.

The older scalar terminal functional argument remains independently available through `EdgeCMS/GenericBoundedUniqueness`. The root module imports it for auditing.

### Theorem 6.5

The independent [Theorem 6.5 development](THEOREM65.md) proves the exact local rank, global extension on convex regular domains, independent holomorphic solutions on each ordered sector, and the existence of the logarithm branches. It covers arbitrary positive real β. The solutions are specified by their jets at a finite point. The [accompanying manuscript](article/characterization.pdf) restricts (6.45) to derivatives of positive order. [Theorem65Article.lean](BourgadeHuang/EdgeCMS/Theorem65Article.lean) proves that (6.44) and (6.45) together are equivalent to the project's correction bound and checks the numerical lower bound in (8.46). The existence of solutions with the required uniform Airy asymptotics remains open in Lean. Both main edge proofs use radial branch selection.


## Scope and verification

For the four probability results, irrational-β uniqueness, quantitative convergence rates, separate identifications with stochastic-process or stochastic-operator definitions, and largest-particle distribution results are outside the stated scope.

Run the commands in [README.md](README.md) to build the root import and audit the source and theorem dependencies. `Audit.lean` checks that theorem proofs use only `propext`, `Classical.choice`, and `Quot.sound`. The source audit checks for placeholders and custom axioms and verifies that retained modules are reachable from the root import. Kernel checking establishes the encoded propositions; this document records how those propositions correspond to the four article statements.
