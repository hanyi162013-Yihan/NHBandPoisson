import Lean.Util.FoldConsts
import Lean.Util.CollectAxioms
import ExpandedPartitionPoisson
import ExpandedPartitionSite
import PoissonFullRange

/-!
Run with `lake env lean CheckPartition.lean` after building CircularLawProof.
This checks the two proofs against the very same type. It also follows
constants referenced in proof terms and types to verify the direct
argument's use of the partition, and rejects a dependency on the earlier
Poisson conclusions. External Lean and Mathlib modules cannot import
the project, so the traversal stops at their boundaries.
-/

open Lean NHBandPoisson

set_option maxHeartbeats 12000000 in
run_cmd do
  let env ← getEnv
  for (root, old, site) in [(``expanded_partition_theorem1_3, ``expanded_theorem1_3, false),
      (``expanded_partition_poisson_theorem, ``expanded_poisson_theorem, true)] do
    let some (.thmInfo t) := env.checked.get.find? root
      | throwError "Missing partition theorem"
    let some (.thmInfo s) := env.checked.get.find? old
      | throwError "Missing original theorem"
    unless t.type == s.type do
      throwError "The two Theorem 1.3 statements differ"
    logInfo m!"Both proofs have identical statements for {root}."
    let axs ← collectAxioms root
    for a in axs do
      unless [``propext, ``Quot.sound, ``Classical.choice].contains a do
        throwError "Unexpected axiom {a}"
    let mods := env.header.moduleNames
    let mut seen : NameSet := {}
    let mut todo := #[root]
    let mut checked : Nat := 0
    while !todo.isEmpty do
      let n := todo.back!
      todo := todo.pop
      if seen.contains n then continue
      seen := seen.insert n
      if let some i := env.getModuleIdxFor? n then
        let m := mods[i.toNat]!
        if [`Mathlib, `Init, `Lean, `Std, `Batteries, `Qq, `Aesop].any (·.isPrefixOf m) then
          continue
      let some v := env.checked.get.find? n
        | throwError "Missing declaration {n}"
      checked := checked + 1
      for d in v.getUsedConstantsAsSet do
        if !seen.contains d then
          todo := todo.push d
    logInfo m!"Traversed {checked} declarations before reaching external library boundaries."
    let extra := if site then [``expanded_partition_theorem1_3,
        ``expanded_borel_laplace_site_sup, ``expanded_borel_counts_site_sup,
        ``expanded_partition_process_site_limit] else []
    for n in extra ++ [``expanded_partition_uniform_laplace, ``exists_expandedPartition,
        ``expanded_partition_disk_moments, ``expanded_partition_laplace_Y,
        ``expanded_partition_disk_comparison, ``expanded_partition_bad_marks,
        ``expanded_partition_misses, ``expanded_partition_columns,
        ``revisedCore_exponential_leaf, ``expandedFarColumn_leaf_mean,
        ``expanded_partition_count_means, ``poisson_equation_4_4, ``poisson_column_ratio_gain,
        ``probeRatioGoodSet_all, ``probeTiltTest_half_mass, ``poisson_ratio_prefactor_all] do
      unless seen.contains n do
        throwError "Missing step {n}"
      logInfo m!"Verified dependency on {n}"
    for n in [``expanded_theorem1_3, ``expanded_poisson_theorem,
        ``poisson_counts_site_sup, ``poisson_laplace_site_sup, ``poisson_process_site_limit, ``poisson_full_range_laplace, ``poisson_column_laplace,
        ``poissonFullRangeLaplace_of_near, ``poisson_expanded_laplace_of_path_estimates,
        ``NHBandPoisson.theorem1_4, ``NHBandPoisson.theorem1_4_v64] do
      if seen.contains n then
        throwError "Partition proof uses prior result {n}"
      logInfo m!"No dependency on {n}"
    logInfo m!"Axioms of {root} are {axs.toList}."

