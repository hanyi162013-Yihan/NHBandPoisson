module

public import ExpandedPoisson
public import ExpandedPartitionPoisson
public import ExpandedPartitionSite
public import ExpandedMovingSite
public import ExpandedMovingCounts
public import ExpandedPhysicalLimit
public import NHBandPoisson.TheoremExpandedLocalization
public import NHBandPoisson.ExpandedDelocalized
public import NHBandPoisson.ExpandedGinibre
public import NHBandPoisson.ExpandedQUE
public import ExpandedCrossover
public import ExpandedDefinition19

/-! Main results of BandColumn_expanded, in the namespace NHBandPoisson.

* Definition 1.1 and Theorems 1.2 and 1.3. Use `expanded_poisson_theorem`
  with N as the index or `expanded_theorem1_2` and `expanded_theorem1_3`
  with the decomposition N = W L. The direct single-partition proof is
  `expanded_partition_theorem1_3` in ExpandedPartitionPoisson. For the
  direct site-indexed proof use `expanded_partition_poisson_theorem`.
  `expanded_borel_counts_site_sup` includes overlapping Borel windows
  and `expanded_borel_laplace_site_sup` allows Borel test functions.
  Use `expanded_physical_laplace_site_sup` and `expanded_physical_counts_site_sup`
  for the moving intensity at the physical scale. The converse and
  all possible limits are in `expanded_physical_limit_iff` and
  `expanded_physical_cluster_iff`.
* Theorems 1.4 and 1.5. Use `expanded_theorem1_4` for the conditional
  mass estimate and `expanded_theorem1_5` for the simultaneous bounds.
* Theorem 1.6 and Corollary 1.7. Use `expanded_theorem1_6` for Ginibre
  statistics and `expanded_corollary_1_7` for quantum unique ergodicity.
* Theorem 1.8. Use `expanded_theorem1_8` for the critical regime and
  both endpoint laws, and `expanded_corollary16_2` for interpolation.
* Definition 1.9. Use `definition19_correspondence` for the equality of
  the two integrals and `expanded_theorem1_8a_bridge` for the critical
  density limits stated with the paper's bridge expectation.

CheckExpanded.lean prints the statements and checks their axioms.
-/

