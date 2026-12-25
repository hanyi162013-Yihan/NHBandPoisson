import Lean.Util.CollectAxioms
import ExpandedPaper

/-!
Run with `lake env lean CheckExpanded.lean` after lake build.
The first group displays the hypotheses of the final conclusions. Each
audit requires an actual theorem and fails if the transitive proof uses
any axiom outside propext, Classical.choice and Quot.sound.
-/

open NHBandPoisson

open Lean Elab Command in
elab "#audit_expanded " decl:ident : command => do
  let name ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo decl
  let some (.thmInfo _) := (← getEnv).find? name
    | throwErrorAt decl "Expected a theorem, found {name}"
  let deps ← Lean.collectAxioms name
  for ax in deps do
    unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwErrorAt decl "{name} depends on the unexpected axiom {ax}"
  logInfoAt decl m!"'{name}' depends on axioms: {deps.toList}"

#check expanded_mean_density_sites
#check expanded_mean_limit_eq
#print IsContinuousRingDensityFamily
#print ExpandedPoissonTheorem
#check expanded_poisson_theorem
#check expanded_theorem1_2
#print ExpandedTheorem1_2
#print ExpandedBulkDensityRate
#check expanded_theorem1_3
#print ExpandedTheorem1_4
#print ExpandedTheorem1_5
#check expanded_theorem1_6
#print ExpandedGinibreCorrelations
#check expanded_corollary_1_7
#print ExpandedQUEMoment
#print ExpandedQUELocal
#print ExpandedQUEFamily
#print ExpandedCriticalProcess
#print ExpandedCriticalDensity
#print ExpandedTheorem1_8
#check definition19_correspondence
#check expanded_definition1_9
#check expanded_theorem1_8a_bridge
#check expanded_corollary16_2

#audit_expanded expanded_mean_density_sites
#audit_expanded expanded_mean_density_existsUnique
#audit_expanded expanded_mean_limit_uniform
#audit_expanded expanded_mean_limit_eq
#audit_expanded expanded_poisson_theorem
#audit_expanded ExpandedPoissonTheorem.eqOn
#audit_expanded isBulkMeanDensity_bulkMeanDensityLimit
#audit_expanded expanded_theorem1_2
#audit_expanded expanded_theorem1_3
#audit_expanded expanded_partition_theorem1_3
#audit_expanded expanded_partition_uniform_laplace
#audit_expanded expanded_partition_disk_comparison
#audit_expanded expanded_theorem1_4
#audit_expanded expanded_theorem1_5
#audit_expanded expanded_theorem1_6
#audit_expanded expanded_ginibre_physical_density
#audit_expanded expanded_ginibre_factorial_bound
#audit_expanded ExpandedGinibreQuotient.unique
#audit_expanded expanded_corollary_1_7
#audit_expanded expandedQUE_equation_1_4
#audit_expanded expandedQUE_trace_formula
#audit_expanded expandedQUE_centered_projectors
#audit_expanded expandedQUE_unit_lift
#audit_expanded expanded_critical_process
#audit_expanded expanded_theorem1_8a
#audit_expanded expanded_theorem1_8b
#audit_expanded expanded_theorem1_8c
#audit_expanded expanded_theorem1_8
#audit_expanded definition19_correspondence
#audit_expanded expanded_definition1_9
#audit_expanded expanded_theorem1_8a_bridge
#audit_expanded ExpandedTheorem1_8.unique_nonneg
#audit_expanded expanded_corollary16_2

#audit_expanded expanded_partition_poisson_theorem
#audit_expanded expanded_borel_counts_site_sup
#audit_expanded expanded_borel_laplace_site_sup
#audit_expanded expanded_physical_laplace_site_sup
#audit_expanded expanded_physical_counts_site_sup
#audit_expanded expanded_moving_site_process
#audit_expanded expanded_physical_limit_iff
#audit_expanded expanded_physical_cluster_iff
