import BourgadeHuang
import BourgadeHuang.RationalBulk.Theorem15
import BourgadeHuang.RationalEdge.Theorem11
import BourgadeHuang.RationalEdge.Theorem12
import BourgadeHuang.EdgeCMS.GenericBoundedUniqueness
import Lean.Util.CollectAxioms

/-!
# Final axiom audit: Bourgade--Huang Theorems 1.5, 1.9, 1.11 and 1.12

Run after building the dedicated BourgadeHuang entry point:
  lake env lean Audit.lean

Named endpoint checks are followed by a shared-dependency traversal of every
imported project theorem, including generated and private helpers. The source
reachability check in scripts/check_sources.py ensures the complete root import
covers all retained project modules. This focused audit covers the full
Bourgade--Huang dependency graph. Axiom checking does not replace review of the
encoded mathematical definitions and hypotheses against the article.
-/

-- Exact bulk characterization, including the paper's real-order moments.
#print axioms BourgadeHuang.RationalBulk.bourgade_huang_theorem_1_5
#print axioms BourgadeHuang.RationalBulk.bourgade_huang_theorem_1_5_anchored
#print axioms BourgadeHuang.RationalBulk.bourgade_huang_theorem_1_5_unbundled
#print axioms BourgadeHuang.RationalBulk.bourgade_huang_theorem_1_5_paper

-- Approximate bulk characterization.
#print axioms BourgadeHuang.RationalBulk.bourgade_huang_theorem_1_9
#print axioms BourgadeHuang.RationalBulk.bourgade_huang_theorem_1_9_anchored
#print axioms BourgadeHuang.RationalBulk.bourgade_huang_theorem_1_9_unbundled
#print axioms BourgadeHuang.RationalBulk.bourgade_huang_theorem_1_9_paper

-- Exact edge characterization, with uniqueness proved internally.
#print axioms BourgadeHuang.RationalEdge.bourgade_huang_theorem_1_11
#print axioms BourgadeHuang.RationalEdge.bourgade_huang_theorem_1_11_anchored
#print axioms BourgadeHuang.RationalEdge.bourgade_huang_theorem_1_11_unbundled
#print axioms BourgadeHuang.RationalEdge.bourgade_huang_theorem_1_11_paper

-- Full event-restricted, moment-weighted approximate edge criterion.
#print axioms BourgadeHuang.RationalEdge.bourgade_huang_theorem_1_12
#print axioms BourgadeHuang.RationalEdge.bourgade_huang_theorem_1_12_anchored
#print axioms BourgadeHuang.RationalEdge.bourgade_huang_theorem_1_12_unbundled
#print axioms BourgadeHuang.RationalEdge.bourgade_huang_theorem_1_12_paper

-- Actual Gaussian-beta edge laws and the unique full scaling limit.
#print axioms BourgadeHuang.RationalEdge.gaussianBeta_finite_edge_loop
#print axioms BourgadeHuang.RationalEdge.gaussianBetaEdge_eventWeightedHierarchy
#print axioms BourgadeHuang.RationalEdge.airyBetaAnchoredLaw_unique
#print axioms BourgadeHuang.RationalEdge.gaussianBetaEdge_full_convergence
#print axioms BourgadeHuang.RationalEdge.gaussianBetaEdge_vague_full_convergence
#print axioms BourgadeHuang.RationalEdge.gaussianBetaEdgeReference_law_unique
#print axioms BourgadeHuang.RationalEdge.anchored_law_eq_of_exactHierarchy_rational

-- Signed radial basis and elimination used in the two edge proofs.
#print axioms BourgadeHuang.EdgeCMS.physical_radial_basis
#print axioms BourgadeHuang.EdgeCMS.Modes.RadialBasis.basis
#print axioms BourgadeHuang.EdgeCMS.Modes.Frame.eliminate
#print axioms BourgadeHuang.EdgeCMS.SectorialData.physical_mode_only
#print axioms BourgadeHuang.EdgeCMS.SectorialData.germ_proportional_of_rayJet
#print axioms BourgadeHuang.RationalEdge.expectedChargedObservable_local_proportionality

-- The normalized-observable bound and the separate terminal-map argument.
#print axioms BourgadeHuang.RationalEdge.physicalNormalizedObservable_local_dilation_bound
#print axioms BourgadeHuang.EdgeCMS.SectorialData.exists_dilation_terminal_with_zero_jets
#print axioms BourgadeHuang.EdgeCMS.SectorialData.exists_dilation_terminal_with_zero_germ
#print axioms BourgadeHuang.EdgeCMS.SectorialData.exists_terminal_zero_germ_of_dilation_nhds
#print axioms BourgadeHuang.EdgeCMS.SectorialData.locally_zero_of_squareFree

-- Theorem 6.5 and supporting results for arbitrary positive real beta.
#print axioms BourgadeHuang.EdgeCMS.edgeOperator_commutator
#print axioms BourgadeHuang.EdgeCMS.LocalRank.RankData.general_connection_flat
#print axioms BourgadeHuang.EdgeCMS.LocalRank.prescribed_jet
#print axioms BourgadeHuang.EdgeCMS.Theorem65.jetEquiv
#print axioms BourgadeHuang.EdgeCMS.theorem_6_5_i
#print axioms BourgadeHuang.EdgeCMS.Theorem65.convex_extension
#print axioms BourgadeHuang.EdgeCMS.Theorem65.sector_existence
#print axioms BourgadeHuang.EdgeCMS.Theorem65.independent_of_normalized_jets
#print axioms BourgadeHuang.EdgeCMS.Theorem65.sector_logs
#print axioms BourgadeHuang.EdgeCMS.Theorem65.incompatible_empty_jet
#print axioms BourgadeHuang.EdgeCMS.Theorem65.not_as_printed
#print axioms BourgadeHuang.EdgeCMS.Theorem65.correction_iff

-- Equations (6.44) and (6.45) of the included article, and the scalar step in (8.46).
#print axioms BourgadeHuang.EdgeCMS.Theorem65.revised_bounds_iff
#print axioms BourgadeHuang.EdgeCMS.Theorem65.revised_sectorial_iff
#print axioms BourgadeHuang.EdgeCMS.Theorem65.singleton_s_gap
#print axioms BourgadeHuang.EdgeCMS.Theorem65.uniform_gap

-- Audit every project theorem loaded through the complete Bourgade--Huang import.
run_cmd do
  let names ← (← Lean.getEnv).constants.foldM (init := #[]) fun names name info => do
    match info with
    | .thmInfo _ =>
      if (name.toString.splitOn ".").contains "BourgadeHuang" then
        return names.push name
      else return names
    | _ => return names
  let env ← Lean.getEnv
  let action : Lean.CollectAxioms.M Unit := do
    for name in names do Lean.CollectAxioms.collect name
  let (_, state) := (action.run env).run {}
  for ax in state.axioms do
    unless ax == ``propext || ax == ``Classical.choice || ax == ``Quot.sound do
      throwError "Unapproved axiom {ax} in the complete project theorem dependency closure"
  Lean.logInfo m!"PASS: all {names.size} imported project theorem constants audited; axioms: {state.axioms}."
