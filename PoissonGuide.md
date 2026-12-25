# Reading the proof of Theorem 1.3

Numbering follows *BandColumn_expanded*. Import [`ExpandedPaper`](circular-law/ExpandedPaper.lean) and open the namespace `NHBandPoisson`.

## Statement and two proofs

For $N=WL$ with $N\to\infty$, $W\ge 1$ and $W=o(\sqrt N)$, the Laplace functionals converge uniformly on $K_\delta=\{z:\lvert z\rvert^2\le 1-\delta\}$ for $0<\delta<1$.
At moving centers the scale $\sqrt{N\nu_W(z)}$ gives unit Poisson intensity, including for bounded and oscillating widths. When $W\to\infty$, the scale $\sqrt N$ gives intensity $1/\pi$. Joint counts on disjoint bounded rectangles converge in $W_1$ for the $\ell^1$ distance.

[Read Theorem 1.3 in one Lean statement](CheckTheorem13.lean#L39) or inspect the [elaborated statement and its axioms](verification/CheckTheorem13.txt). This check derives the uniform rectangle result for $[a,b)\times[c,d)$ directly from the partition proof. The Poisson means are the areas at the unfolded scale and the areas divided by $\pi$ at the physical scale when $W\to\infty$. The [general rectangle lemma](circular-law/PoissonRectangles.lean#L46) allows any measurable assignment of edges.

Start with [`ExpandedPoissonTheorem`](circular-law/ExpandedPoisson.lean#L23). The fields `finite`, `limit`, `positive`, `rate` and `uniform` specify the same density used by `laplace`, `processes` and `counts`. See also [Theorem 1.2](circular-law/PoissonFullRange.lean#L20).

| Formulation | Direct proof using one partition in §7.3 | Earlier proof |
| --- | --- | --- |
| Site count $N$, with $W\mid N$ | [`expanded_partition_poisson_theorem`](circular-law/ExpandedPartitionSite.lean#L85) | [`expanded_poisson_theorem`](circular-law/ExpandedPoisson.lean#L61) |
| Width $W$ and block count $L$ | [`expanded_partition_theorem1_3`](circular-law/ExpandedPartitionPoisson.lean#L63) | [`expanded_theorem1_3`](circular-law/PoissonFullRange.lean#L100) |

The two routes share intermediate results. The [partition audit](verification/CheckPartition.txt) compares their statements and checks that the direct route uses the prefactor and partition estimates without invoking the earlier Poisson conclusions.

## From the logarithmic prefactor to column decay

For block distance $d=|r-j|$, the directional derivative $a$ of the log prefactor satisfies $|a-d/2|\le d/32+C_\delta$. This holds on the good profiles along the entire translation, for both branches and $|p|\le 1$. The stronger version replaces $d/32$ by $\varepsilon d$ with a constant depending on $\delta,\varepsilon$.

| Paper | Lean statements |
| --- | --- |
| (B.7) and §4.1 | [Unscaled estimate](NHBandPoisson/PoissonPrefactorUnscaled.lean#L21), [derivative](NHBandPoisson/PoissonPrefactorUnscaled.lean#L28), [arbitrary tolerance](NHBandPoisson/PoissonPrefactorSharp.lean#L38), [mixture displacement](NHBandPoisson/PoissonPrefactorSharp.lean#L59) |
| (4.4) | [Prefactor along the shift](NHBandPoisson/PoissonPrefactorAll.lean#L16), [ratio moments](NHBandPoisson/PoissonRatioAll.lean#L68), [reweighted branches](NHBandPoisson/PoissonRatioBranchAll.lean#L61), [ordinary column](NHBandPoisson/PoissonColumnWindow.lean#L78) |
| Proposition 6.1 and Lemma 6.2 | [Second inverse moment](NHBandPoisson/PoissonColumnOverlap.lean#L79), [both multiple-hit bounds](circular-law/PoissonSectionSix.lean#L22) |
| (6.4) | [Resolvent comparison](NHBandPoisson/RevisedCoreExponentialComparison.lean#L53), [wrapped intervals](NHBandPoisson/RevisedCoreExponentialComparison.lean#L94), [principal restrictions](NHBandPoisson/RevisedCoreExponentialComparison.lean#L112) |
| (6.5) and (6.6) | [Direction regularity](NHBandPoisson/PoissonDirectionFixedBoth.lean#L54), conditional estimates tested against exterior functions on the [path](NHBandPoisson/PoissonDirectionConditional.lean#L20) and [ring](NHBandPoisson/PoissonDirectionConditional.lean#L46) |
| (6.7) and (6.8) | [Hilbert–Schmidt evaluation](NHBandPoisson/PoissonColumnAllEvaluation.lean#L35) from [completed end columns](NHBandPoisson/PoissonColumnAllEndpoint.lean#L57) |
| (6.9) | [Interval propagation](NHBandPoisson/PoissonColumnArcInterval.lean#L53), [ring tails](NHBandPoisson/PoissonColumnArcDecay.lean#L62), [path first moment](NHBandPoisson/PoissonColumnArcOrdinary.lean#L63) |

The partition proof uses the long-interval estimates. The [column audit](verification/CheckColumns.txt) traces the stronger versions of (6.7) and (6.8) through both length regimes. They cover $2\le n\le W^2$ for sufficiently large $W$, including distance zero. The exponential version of (6.9) applies to embedded intervals when $W\le L\le W^2$.

## From columns to the process

| Paper | Lean statements |
| --- | --- |
| (7.1)–(7.3) | [Transfer](NHBandPoisson/ExpandedPoissonTransfer.lean#L55), [row identity](NHBandPoisson/ExpandedPoissonRows.lean#L39), [derivative estimate](NHBandPoisson/ExpandedPoissonDerivative.lean#L68) |
| (7.4)–(7.5) | [Marked estimate](NHBandPoisson/ExpandedPoissonSeven.lean#L68), [partition columns](NHBandPoisson/ExpandedPartitionColumn.lean#L35), [uniform little-o bound](NHBandPoisson/ExpandedPartitionColumn.lean#L82) |
| §7.3 | [Choose the partition](NHBandPoisson/ExpandedPartitionGeometry.lean#L106), [compare disks](circular-law/ExpandedPartitionMatching.lean#L95), [factor the Laplace functional](circular-law/ExpandedPartitionLaplace.lean#L21), [pass to the uniform limit](circular-law/ExpandedPartitionPoisson.lean#L42), [recover count means](circular-law/ExpandedPartitionCounts.lean#L29) |

Extensions include [overlapping bounded Borel windows](circular-law/ExpandedBorelSite.lean#L57), [measurable tests with bounded support](circular-law/ExpandedBorelSite.lean#L76) and the [limit](circular-law/ExpandedPhysicalLimit.lean#L45) and [subsequential laws](circular-law/ExpandedPhysicalLimit.lean#L79) at the physical scale.

## Reproduce the checks

Run from the archive root with the pinned Lean toolchain and Mathlib dependencies.

```sh
lake build
lake env lean CheckTheorem13.lean
lake env lean CheckPoisson.lean
lake env lean CheckExpanded.lean
lake env lean CheckPartition.lean
lake env lean CheckColumns.lean
lake env lean CheckProject.lean
```

The [Poisson audit](verification/CheckPoisson.txt) checks 204 declarations and the [main theorem audit](verification/CheckExpanded.txt) checks 41. The [project audit](verification/CheckProject.txt) covers all 11,111 library modules, including private declarations. The only axiom dependencies are `propext`, `Classical.choice` and `Quot.sound`. [Selected kernel replays](verification/TargetedReplay.txt) give an additional check of individual modules.
