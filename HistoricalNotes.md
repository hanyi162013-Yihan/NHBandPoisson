# Development notes from earlier versions

These notes preserve the proof history, including intermediate hypotheses, earlier paper numbering and superseded audit counts. See the [current overview](README.md) for the released results, the [bridge guide](docs/Definition19.md) for Definition 1.9 and the [verification reports](verification/README.md) for the current checks.

## Expanded paper

The theorem numbers in this section refer to *BandColumn_expanded*.
The earlier code and the historical notes below retain their original numbering.

**The full-range Poisson theorem is unconditional.** The [Poisson proof guide](PoissonGuide.md) links equations to Lean statements and audit reports.
[CheckTheorem13.lean](CheckTheorem13.lean#L39) gives the uniform Laplace limit, both process limits and the two rectangle count limits in a single [checked statement](verification/CheckTheorem13.txt).

Import
[`ExpandedPaper`](circular-law/ExpandedPaper.lean) for the expanded paper's
main results, or [`ExpandedPoisson`](circular-law/ExpandedPoisson.lean)
for the density and Poisson theorems alone. All results are in
`NHBandPoisson`. The [Poisson check](CheckPoisson.lean) audits 204
declarations. The [main theorem check](CheckExpanded.lean) audits 38.
Both print the main statements and fail if any selected proof depends
on axioms outside `propext`, `Classical.choice`, and `Quot.sound`.
The [project-wide audit](CheckProject.lean) also checks private proofs,
definitions and generated declarations in all five libraries. Its
[verified output](verification/CheckProject.txt) includes the module and declaration counts.

```sh
lake build NHBandPoisson CircularLawProof BernoulliLinearAlgebra EllipticLaw PeriodicBands
lake env lean CheckTheorem13.lean
lake env lean CheckPoisson.lean
lake env lean CheckExpanded.lean
lake env lean CheckPartition.lean
lake env lean CheckColumns.lean
lake env lean CheckProject.lean
```

| Lean declaration | Scope |
| --- | --- |
| [`expanded_poisson_theorem`](circular-law/ExpandedPoisson.lean) | One density for (1.1), (1.2) and all the conclusions of Theorem 1.3. Here the index is $N$, the hypothesis is $W=o(\sqrt N)$ and the number of blocks is $N/W$. |
| `expanded_theorem1_2` | Uniform positivity of the limiting bulk density, uniform convergence to $1/\pi$ and the $W^{-1/2}\log^{5/2}(2W)$ error bound in (1.2). |
| `expanded_theorem1_3` | Uniform Laplace convergence, convergence in law at moving centers, and count-vector convergence in $W_1$ for $W=o(\sqrt N)$, $N=WL$. |
| `expanded_theorem1_8c` | Vague convergence to the Poisson law of intensity $1/\pi$ as time tends to infinity, with count-vector convergence in $W_1$. |

### Section 4.1 and sharper column estimates

These refinements go beyond the bounds needed for Theorem 1.3.
On a path of $2\le n\le W^2$ blocks write $S=\log(t_r/t_j)$,
$\alpha=2(1-|z|^2)/3$, and $\tau=|r-j|/(W\alpha)$.

* The [logarithmic prefactor derivative](NHBandPoisson/PoissonPrefactorSharp.lean)
  differs from $|r-j|/2$ by at most $\varepsilon|r-j|+C_{\delta,\varepsilon}$
  for every $\varepsilon>0$. This includes both branches and their
  nonnegative mixtures along the translated good profiles.
* [Two translations](NHBandPoisson/PoissonRatioSharp.lean) bound the
  exponential moments from both sides. As $W, |r-j|/W\to\infty$,
  $\tau^{-1}\log\mathbb E e^{-pS}\to(p^2-p)/2$
  [uniformly over the bulk and $|p|\le1$](NHBandPoisson/PoissonRatioSharpLimit.lean).
  Also $S/\tau\to1/2$ [in mean](NHBandPoisson/PoissonRatioSharpMean.lean).
  For each $0<a<1$ the [log probability of either deviation](NHBandPoisson/PoissonRatioSharpLowerTail.lean)
  by at least $a\tau$ has limit $-a^2/2$ after division by $\tau$.
* For [the actual inverse column](NHBandPoisson/PoissonColumnSharp.lean),
  the single-block and three-block mean norms are at most
  $C\sqrt W\exp(-(1/8-\varepsilon)\tau)$. For the
  [ratio of target and source block norms](NHBandPoisson/PoissonColumnSharpRatio.lean),
  the logarithm of the first moment divided by $\tau$ tends to $-1/8$.
* The [direction bounds](NHBandPoisson/PoissonDirectionFixedBoth.lean)
  hold above a fixed minimum length depending only on the bulk disk.
  The [completed-column bound (6.8)](NHBandPoisson/PoissonColumnAllEndpoint.lean)
  and [evaluation estimate (6.7)](NHBandPoisson/PoissonColumnAllEvaluation.lean)
  now cover **every** $2\le n\le W^2$ for sufficiently large $W$.
  The distance is measured from the nearest block in the window, so
  it may be zero. The two-term version retains the decay rate
  $3/32-\varepsilon$ in scaled distance and an exponentially small
  remainder in $W$.
* For [short intervals](NHBandPoisson/PoissonShortColumn.lean) the
  [Gibbs dilation](NHBandPoisson/PoissonShortGibbs.lean) gives a
  [moment of order $W/8$](NHBandPoisson/PoissonShortOrdinary.lean).
  Each [endpoint shift](NHBandPoisson/PoissonShortDirection.lean)
  costs at most $\exp(3W)$ before taking the root. This gives a
  width-independent bound on the first moment of the ratio for bounded
  lengths. [CheckColumns.lean](CheckColumns.lean) traces the short
  and long interval arguments behind both versions of (6.7).
* [A direct comparison of first moments](NHBandPoisson/PoissonColumnFixedEvaluation.lean)
  transfers (6.8) to the Hilbert–Schmidt bound (6.7) with a factor of
  at most 512. The [tail transfer](NHBandPoisson/PoissonColumnEndExcess.lean)
  also controls the excess above each nonnegative threshold.

### Propagation on the path and the ring

[Equation (6.9)](NHBandPoisson/PoissonColumnArcInterval.lean) holds
for every embedded interval in either graph when the ambient length
satisfies $W\le L\le W^2$. For an interval with end blocks $a,b$ and
a target window at distance at least $l$ from the ends, put
$m_j=\lVert G(J_j,i)\rVert/\sqrt W$. If the source is outside the
strict interior and $\varepsilon=\exp(-dl/W)$, then

$
\Pr\{m_j>\varepsilon(m_a+m_b)\}\le 8B\varepsilon^3 .
$

* The [two complementary arcs](NHBandPoisson/PoissonColumnArcPair.lean)
  give [relative and absolute exponential bounds](NHBandPoisson/PoissonColumnArcDecay.lean)
  for $m_{k-r}+m_{k+r}$ on the ring for $1\le r\le L/3$.
  The absolute bound uses the [source moment](NHBandPoisson/PoissonColumnArcSource.lean)
  of order $3/2$. The same source estimate is available at every order
  strictly between zero and two.
* The [ordinary path first moment](NHBandPoisson/PoissonColumnArcOrdinary.lean)
  decays at every rate $d<3/16$ with $d>0$ in units of $r/W$.
* [CheckColumns.lean](CheckColumns.lean) follows the ring estimate
  through (6.9), (6.7), (6.8), and both length regimes.
  [CheckPartition.lean](CheckPartition.lean) separately checks the
  end-to-end proof of Theorem 1.3, which uses the original long-interval
  estimates. The all-length bounds extend those estimates.

### Physical scale for all subcritical widths

At scale $\sqrt N$ the finite matrix is approximated by a Poisson process
with intensity $\nu_W(z)$. This comparison holds uniformly for $z\in K_\delta$
under $W=o(\sqrt N)$, including fixed widths and oscillating sequences.

* [Laplace functionals and means](circular-law/ExpandedMovingSite.lean)
  allow nonnegative measurable tests with bounded support and counts
  in bounded Borel windows.
* [Joint counts](circular-law/ExpandedMovingCounts.lean) converge to the
  corresponding moving targets in $W_1$ and total variation, including
  for overlapping windows.
* [Process limits](circular-law/ExpandedMovingLift.lean) hold at each
  positive limiting intensity. The comparison of the two laws holds
  uniformly for each continuous real-valued observable of the law.
* [The converse and all subsequential limits](circular-law/ExpandedPhysicalLimit.lean)
  identify the limiting laws exactly. At a moving center the process
  at scale $\sqrt N$ has a limit if and only if $\nu_W(z)$ has a limit.
  Every cluster law is Poisson with intensity a cluster point of this
  density, and every such intensity occurs.

### Joint counts on Borel sets

[`expanded_partition_poisson_theorem`](circular-law/ExpandedPartitionSite.lean)
gives the full site-indexed theorem via the partition of Section 7.3.
[CheckPartition.lean](CheckPartition.lean) compares both versions of the
statement, in site and block coordinates, and follows both direct proofs.

* [`expanded_borel_counts_site_sup`](circular-law/ExpandedBorelSite.lean)
  controls both the Wasserstein distance and total variation uniformly
  over bulk centers. The windows may be any fixed finite family of
  bounded Borel subsets of the plane, even with positive-area boundaries.
  In an overlap, [the same Poisson count](NHBandPoisson/ExpandedCountProjectionLaw.lean)
  contributes to every window containing that region. Disjointness up
  to null sets gives the product law in
  [`expanded_disjoint_counts_site_sup`](circular-law/ExpandedPartitionSite.lean).
* [`expanded_borel_laplace_site_sup`](circular-law/ExpandedBorelSite.lean)
  permits every nonnegative real-valued Borel test with bounded support.
  The proof [approximates the Laplace factor](circular-law/ExpandedBorelLaplaceApprox.lean),
  so the test itself can be unbounded.
* Under the actual deletion of edges in the partition, the ring and
  the paths have asymptotically equal count vectors in expectation
  and with probability tending to one. This holds at both the
  [unfolded scale](circular-law/ExpandedPartitionWindows.lean) and the
  [square-root scale](circular-law/ExpandedPhysicalWindows.lean) even
  for fixed width. The Poisson limit with constant intensity $1/\pi$
  at the latter scale uses $W\to\infty$.

### Single-partition proof of Theorem 1.3

[`expanded_partition_theorem1_3`](circular-law/ExpandedPartitionPoisson.lean)
works with a single partition along the whole sequence in Section 7.3,
including oscillating bandwidths. [CheckPartition.lean](CheckPartition.lean)
checks that the two theorem statements are definitionally equal and
traces the new proof through (4.4), the column estimates and the cut
matrix, excluding any call to the earlier full-range theorem or its
Laplace convergence results.

| Argument | Lean source |
| --- | --- |
| Disintegration at a unit source and a two-sided estimate for the log mass ratio | [Unit source](NHBandPoisson/PoissonColumnSourceUnit.lean), [deviations](NHBandPoisson/PoissonRatioDeviation.lean) |
| Theorem 3.7 for an ordinary path | [Path localization](NHBandPoisson/ExpandedPathLocalization.lean) |
| Density estimates (5.1) and (5.2) | [Rate](NHBandPoisson/ExpandedDensityRate.lean), [variation](NHBandPoisson/ExpandedDensityVariation.lean) |
| Estimates (7.1), (7.2) and (7.4) | [Pointwise estimates](NHBandPoisson/ExpandedPoissonSeven.lean), [row sums](NHBandPoisson/ExpandedPoissonRows.lean) |
| Construction of the partition and control of missed points | [Geometry](NHBandPoisson/ExpandedPartitionGeometry.lean), [hits](circular-law/ExpandedPartitionHits.lean) |
| Column comparison (7.5) and common decay rate | [Columns](NHBandPoisson/ExpandedPartitionColumn.lean), [rate](NHBandPoisson/ExpandedPartitionRate.lean) |
| Matching, expected count differences and Laplace functionals of the cut and original matrices | [Matching](circular-law/ExpandedPartitionMatching.lean), [Laplace](circular-law/ExpandedPartitionLaplace.lean) |
| Lemma 8.1 with the exponent $d+2$ | [Phase estimate](NHBandPoisson/ExpandedPhase.lean) |

The [original decomposition into $W,L$](circular-law/PoissonFullRange.lean)
is also available via `import PoissonFullRange`. The
[site-indexed proof](circular-law/PoissonSiteLimit.lean) allows arbitrary
filters of admissible sizes with $W\mid N$ eventually. It gives the
literal real supremum of the Laplace errors, and uniform errors for both
normalizations of the count laws. The [expected counts on all Borel
sets](NHBandPoisson/ExpandedMeanDensity.lean) determine the continuous
finite densities uniquely. Their [limit along multiples of $W$](NHBandPoisson/ExpandedMeanLimit.lean)
determines the unfolding on every bulk disk.

The [expanded-paper check](CheckExpanded.lean) displays the additional
statements below. It also checks uniqueness of the crossover family on
the nonnegative time axis and of the continuous Ginibre quotient.

| Lean declaration | Scope |
| --- | --- |
| [`expanded_theorem1_4`](NHBandPoisson/TheoremExpandedLocalization.lean) | Conditional localization of both eigenlines at every prescribed bulk energy. |
| [`expanded_theorem1_5`](NHBandPoisson/ExpandedDelocalized.lean) | High-probability bounds simultaneously for the normalized bulk eigenvectors, including uniform mass equidistribution under the logarithmic growth condition. |
| [`expanded_theorem1_6`](NHBandPoisson/ExpandedGinibre.lean) | Ginibre limit, uniform total variation on bounded Borel windows and the error in (1.3), including the continuous quotient at collisions. |
| [`expanded_corollary_1_7`](NHBandPoisson/ExpandedQUE.lean) | Uniform conditional moments at prescribed energies, simultaneous estimates in microscopic disks and at the nearest eigenvalues, and high-probability bounds for polynomial families of Hermitian contractions. |
| [`expanded_theorem1_8`](circular-law/ExpandedCrossover.lean) | One stationary, isotropic, simple family of intensity $1/\pi$, moving-center total variation and locally uniform correlation limits, Ginibre and Poisson endpoints. |

For Theorem 1.8(a) the [density statement](circular-law/ExpandedCriticalDensity.lean)
uses the physical rescaling at $N=WL$ for every positive order $k=j+1$.
Both limits hold for any center sequence converging inside the unit disk.
The time is $\tau/(1-|a|^2)$. The [simplicity proof](NHBandPoisson/ExpandedCrossoverSimple.lean)
passes from finite configurations on bounded windows to the whole plane.

The unfolded scale $\sqrt{N\nu_W(z)}$ gives unit intensity for every
positive bandwidth sequence in the stated range, including bounded and
oscillating widths. The $\sqrt{N}$ normalization gives intensity $1/\pi$
when $W\to\infty$. Count vectors may use arbitrary bounded Borel sets
with null boundaries and pairwise null intersections.
[The transport distance](NHBandPoisson/PoissonCountWasserstein.lean)
is the infimum of the expected $\ell^1$ cost over couplings. The proof
constructs couplings with arbitrarily small cost before taking this infimum.

[Uniform process and count estimates](circular-law/PoissonUniform.lean)
give a single threshold $M$ for all sizes with $MW\le \sqrt N$ and all
centers in the bulk. For the $\sqrt N$ normalization one also takes
$W\ge M$. The count result includes the supremum of differences of
event probabilities via [total variation](NHBandPoisson/PoissonCountVariation.lean).

[Rectangle counts](circular-law/PoissonRectangles.lean) give the explicit
Poisson means for both normalizations, including rectangles with shared
edges. [Corollary 16.2](circular-law/PoissonInterpolation.lean) is proved
as `expanded_corollary16_2`. It includes
[continuity of the count laws on the closed time interval](circular-law/PoissonCountContinuity.lean),
uniform $W_1$ approximation over bulk centers for arbitrary aspect ratios,
and total variation convergence on bounded windows for bounded effective
time. [Proposition C.1](NHBandPoisson/RevisedRingProposition.lean)
is proved for both graphs, with the width growth deduced from the paper's
two hypotheses. The growing-width version has no upper cutoff on length.

The earlier conditional theorems remain available. The final proof
discharges all five fields of `PoissonColumnEstimates` in
`poisson_column_estimates`.

| Estimate | Proof |
| --- | --- |
| Periodic one-point estimate | [Finite allocation and ring comparison](NHBandPoisson/RevisedRingComparison.lean) and [uniform density rate](NHBandPoisson/RevisedRingDensityRate.lean) |
| Ordinary path one-point estimate | [Open table tails](NHBandPoisson/RevisedOpenComparison.lean) and [full-range density limit](NHBandPoisson/RevisedOpenDensityRate.lean) |
| Multiple hits | [Lemma 6.2 in both regimes](circular-law/PoissonSectionSix.lean) |
| Coupled column decay | [Periodic regularity](NHBandPoisson/PoissonDirectionRing.lean) and [interval tail propagation](NHBandPoisson/RevisedCoreTailPropagation.lean) |
| Bad spectral marks | [Lemma 7.1](NHBandPoisson/PoissonDerivativeTail.lean) and [Step 5](circular-law/PoissonThreeColumns.lean) |

[The unscaled drift estimate (B.7)](NHBandPoisson/PoissonPrefactorUnscaled.lean)
is proved as `poisson_equation_B_7` for both branches and for every
nontrivial nonnegative mixture with mass-independent coefficients.
The error $d/32+C_\delta$ uses a [fixed row buffer](NHBandPoisson/PoissonPrefactorLocalTail.lean)
and a [fixed sign window](NHBandPoisson/PoissonPrefactorSignFlat.lean).
The same derivative bound holds at every point of the translation
used in Section 4.1, for $|p|\le 1$.

[Section 4.1](NHBandPoisson/PoissonPrefactorAll.lean) bounds the
logarithmic derivative of the marginal prefactor along the translated
segment for every $|p|\leq 1$. The proof controls the derivative after
scaling the segment by $p/(W\alpha_q)$. [Equation (4.4)](NHBandPoisson/PoissonRatioAll.lean)
is proved as `poisson_equation_4_4` on every path of 2 to $W^2$ blocks.
It gives integrability, forward decay $C e^{-d/(32W)}$ simultaneously for
all $1/4\leq p\leq 3/4$, and the inverse half-moment bound $C e^{Cd/W}$
at any distance. [The conditional bounds](NHBandPoisson/PoissonRatioBranchAll.lean)
also hold at each fixed share and either branch, with or without the
restoring weight in Section 7. The proof of Theorem 1.3 uses only a subset of these bounds.

The [source-row integration](NHBandPoisson/PoissonColumnSource.lean)
and [ordinary inverse-column estimate](NHBandPoisson/PoissonColumnWindow.lean)
give $C\sqrt{W}e^{-d/(32W)}$ both for a single observed block and for
the window including its neighbors. This holds at every distance on
ordinary paths of 2 to $W^2$ blocks, including endpoint sources.

[Proposition 6.1](NHBandPoisson/PoissonColumnOverlap.lean) is proved as
`poisson_proposition_6_1`. The inverse-mark and density bounds hold at
every point in $K_{\delta/2}$. The proof uses
[lower semicontinuity of the inverse moments](NHBandPoisson/PoissonColumnOverlapPointwise.lean)
to pass from almost every point to the whole smaller bulk.

[Lemma 6.2](circular-law/PoissonSectionSix.lean) gives both small-$o$
statements for the actual expectation of the count on the multiple-hit
event. In regime (ii) [a quantitative estimate](NHBandPoisson/PoissonColumnMultipleBound.lean)
bounds it by $D\sqrt{2rm}\,m\pi r^2$ for every positive width and all
sufficiently long paths. The moving-disk result allows $rm\to0$.
A common threshold also covers sequences alternating between regimes.

[Equation (6.6)](NHBandPoisson/PoissonDirectionConditional.lean)
is a conditional expectation with respect to the rows outside the
selected block. Deterministic tests have an ordinary finite expectation.
Exterior-measurable matrix tests are included in the nonnegative version.

[Equation (6.7)](NHBandPoisson/RevisedCoreMeanEvaluation.lean) gives the
ordinary finite first moment of the evaluation map in the boundary trace
norm. Its bound is $C\sqrt W e^{-dr/W}$ with no additive error. The proof
combines a [sharp tail](NHBandPoisson/RevisedCoreMeanSharp.lean) with an
[integrable bound at large thresholds](NHBandPoisson/RevisedCoreMeanCrude.lean).
This also discharges `RevisedCoreEndDecay` and `RevisedCoreIntervalEstimate`.

[Equation (6.8)](NHBandPoisson/RevisedCoreShiftEndpoint.lean) holds for
the completed inverse with both Gaussian end blocks unshifted, on paths
of $W$ through $W^2$ blocks. Its integrable column norm has bound
$C\sqrt W e^{-d\ell/W}$. The proof integrates the deleted row and
compares each shift using a [centered Gaussian ratio](NHBandPoisson/RevisedCoreCenteredRatio.lean)
and the [shifted mean](NHBandPoisson/RevisedCoreShiftMean.lean).
[The single-block ratio](NHBandPoisson/RevisedCoreBlockEndpoint.lean)
uses the same comparison, with a separate [trace estimate](NHBandPoisson/RevisedCoreBlockGood.lean)
for the source block.

[Equation (6.4)](NHBandPoisson/RevisedCorePowerComparison.lean) gives the
full normalized first moment on either graph with the source at least
$3r$ blocks from both ends of the subpath.
[The wrapped version](NHBandPoisson/RevisedCoreWrappedComparison.lean)
includes every cyclic interval. On a full circuit, the closing bond is cut.
Proper intervals can be taken as principal submatrices. For $r\ge W$ the
bound is $C e^{-dr/W}+B_K W^{-K}$, with $C,d$ independent of $K$.

[The exponential refinement](NHBandPoisson/RevisedCoreExponentialComparison.lean)
proves the stronger $C e^{-dr/W}$ bound on either graph for every
$r\ge 0$ when $L\le W^2$. It includes wrapped intervals.
[The scaled disks](NHBandPoisson/RevisedCoreExponentialCut.lean) then
satisfy the near-cut estimate with zero additive error. This supplies
a second proof of the five column estimates as
`poisson_column_estimates_exponential` in `PoissonSectionSix`.

[Equation (6.5)](NHBandPoisson/PoissonDirectionPower.lean) controls the
maximum over all observation blocks on both graphs. One margin works
for every fixed power $K$ with error at most $W^{-K}$ for sufficiently
large $W$. The following fixed powers suffice for Theorem 1.3.

The increment and energy estimates (C.1) hold simultaneously on
[paths](NHBandPoisson/PoissonDirectionOpenC1.lean) and
[rings](NHBandPoisson/PoissonDirectionRingC1.lean), for the pinned line
and resolvent column. The [open eigenline laws](NHBandPoisson/PoissonDirectionOpenEigenline.lean)
and the [periodic right eigenline law](NHBandPoisson/RevisedRingLineExit.lean)
also satisfy (C.1). The [open-path bounds in (C.2)](NHBandPoisson/PoissonDirectionOpenShare.lean)
include the exterior expectation and an exponential tail. The
[periodic bounds in (C.2)](NHBandPoisson/PoissonDirectionRingLongExterior.lean)
give exponential energy tails for the kernel line and the resolvent
column as well as a uniform bound for the exterior mean when
$4\le n$ and $\log(2n)\le bW$.

The [ordinary path error](NHBandPoisson/PoissonDirectionOpen.lean)
is at most $2/W^4$ including the endpoints. The
[periodic error](NHBandPoisson/PoissonDirectionRingProbability.lean)
is at most $12/W^3$ for every fixed bulk point and all sufficiently large
widths. The proof uses a [variable coefficient in the ring energy](NHBandPoisson/PoissonDirectionRingTilt.lean),
a [uniform score margin](NHBandPoisson/PoissonDirectionRingDrop.lean),
and the [Beta share estimate](NHBandPoisson/PoissonDirectionRingShare.lean).
After [the profile comparison](NHBandPoisson/PoissonDirectionRingProfile.lean),
[the counting law](NHBandPoisson/PoissonDirectionRingCounting.lean) separates
the share from the masses. [Cancellation of the deleted row weight](NHBandPoisson/PoissonDirectionRingCancellation.lean)
and [lower semicontinuity](NHBandPoisson/PoissonDirectionRingRisk.lean)
transfer the bound to actual columns. For the two-endpoint argument the
proof uses [a direct probability estimate](NHBandPoisson/RevisedCoreTailDecay.lean).
The independent first-moment proof also closes both former endpoint
hypotheses, `RevisedCoreEndpointColumn` and `RevisedCoreEndpointRatio`.


The [marked measures](NHBandPoisson/ExpandedPoissonMarked.lean)
satisfy [equation (7.1)](NHBandPoisson/ExpandedPoissonTransfer.lean)
for arbitrary events. The [pointwise version of (7.3)](NHBandPoisson/ExpandedPoissonDerivative.lean)
proves the derivative first moment and the uniform bound
$U\{B^{\mathrm{der}}\le W/(1024 A^{32})\}\le C/A$ for every $A\ge 1$,
at each prescribed bulk energy in the first regime of Lemma 6.2.
[Equation (6.6)](NHBandPoisson/PoissonDirectionLaws.lean) now holds
for the actual resolvent columns on both graphs. The proofs identify the
[local solution space](NHBandPoisson/PoissonDirectionGenerator.lean),
[diagonalize the shift](NHBandPoisson/PoissonDirectionEnergy.lean) and
[derive the projected Gaussian law](NHBandPoisson/PoissonDirectionNoise.lean).
The [null-line formula](NHBandPoisson/PoissonDirectionMixture.lean)
uses the [affine change of variables](NHBandPoisson/PoissonDirectionPin.lean)
and [Gaussian regression](NHBandPoisson/PoissonDirectionSlice.lean).
It works with a general cofactor vector. A second argument
[constructs the interior evaluator](NHBandPoisson/RevisedCoreOpenEvaluation.lean)
and [transfers it to intervals and arcs](NHBandPoisson/RevisedCoreIntervalEstimate.lean).

[The projective second moment](NHBandPoisson/PoissonDirectionFrame.lean)
is proved for arbitrary isometries and cofactor vectors. The proof
[rescales the off-pin coordinates](NHBandPoisson/PoissonDirectionChart.lean)
and [averages signs](NHBandPoisson/PoissonDirectionSigns.lean). It gives
the normalized bound $48/c^2$ on the energy cutoff $E\le 1-c$.
[Block resampling](NHBandPoisson/PoissonDirectionRefresh.lean)
preserves both matrix laws. [Integrating the conditional bound](NHBandPoisson/PoissonDirectionLine.lean)
uses only the line law. [The signed cofactor identity](NHBandPoisson/PoissonDirectionCofactor.lean)
does not require an invertible deleted minor.

[The open disk formulas](NHBandPoisson/RevisedOpenKacRice.lean) put the
spectral and marked integrals on a common Gaussian regression measure.
[The transverse expansion](NHBandPoisson/RevisedRingTransverse.lean)
identifies the determinant coefficients in the periodic calculation.
The finite allocation estimates above complete both comparisons.

[Section 4.1, Step 2](NHBandPoisson/PoissonTiltMixture.lean) is proved.
The tilted logarithmic prefactor has [coordinate Lipschitz constant at most 22](NHBandPoisson/PoissonTiltLog.lean).
The Gibbs bound gives [at least half the tilted mass](NHBandPoisson/PoissonTiltScore.lean)
for either branch at every fixed omitted share. [Compact projection](NHBandPoisson/PoissonScoreSet.lean)
gives a common closed set. Integration over both branches and the omitted
coordinate yields `probeTiltTest_half_mass`.

In Step 3, [the translated increment estimate (4.5)](NHBandPoisson/PoissonSegmentEnvelope.lean)
and [the potential slope bound](NHBandPoisson/PoissonPotentialSlope.lean)
are proved. On [the segment between the two blocks](NHBandPoisson/PoissonRatioSegment.lean)
the score sum differs from its restriction by [at most 16](NHBandPoisson/PoissonSegmentScore.lean).
This allows the original full-path Taylor estimate to control the energy
error [in both orientations](NHBandPoisson/PoissonSegmentEnergy.lean).
The [logarithmic prefactor bound](NHBandPoisson/PoissonPrefactorBound.lean)
is proved as `poisson_ratio_prefactor`. The [two possible branches](NHBandPoisson/PoissonBranchTransfer.lean)
have the same interior transfer away from the pin. The [conditional window estimate](NHBandPoisson/PoissonBufferWindow.lean)
uses a [replacement table](NHBandPoisson/PoissonBufferWitness.lean) with zero forced
counts on the two boundary rows. Every pair of adjacent cuts has one flux at
most half the width. [Four choices of cuts](NHBandPoisson/PoissonBufferMiss.lean)
give an estimate uniform in the total length. The
[segment bound](NHBandPoisson/PoissonPrefactorSegment.lean) allows a layer of width
$W$ because the displacement has a factor $1/W$. The proof covers endpoint pins.

In Section 6.2 [the coupled estimate](NHBandPoisson/RevisedCorePropagation.lean)
follows from the clipped direction and interval evaluation estimates.
[The moment argument](NHBandPoisson/RevisedCoreComparison.lean) controls
exceptional events under the joint law of the two columns.

* [Theorem 1.2](circular-law/ColumnDensityTheorems.lean) has an unconditional
  proof of positivity and uniform convergence in `expanded_density_qualitative`.
  The sharper $W^{-1/2}\log^{5/2}(2W)$ rate follows from the short-ring
  comparison in Appendix C. [The disk argument](NHBandPoisson/ColumnDiskBarrier.lean)
  integrates the radial equation on annuli and [the tail identity](NHBandPoisson/ColumnSpectralTail.lean)
  identifies its terms for both graphs. [The ring argument](NHBandPoisson/ColumnRingDensity.lean)
  passes to infinite volume. [The path argument](NHBandPoisson/ColumnActiveComparison.lean)
  uses the [rank-one projector](NHBandPoisson/ColumnPathTrace.lean) and
  [the disk form of (C.4)](NHBandPoisson/ColumnPathDisk.lean) to restore
  bounded end layers with [a square-root error](NHBandPoisson/ColumnPathEnds.lean).
* [Theorem 1.4](NHBandPoisson/TheoremExpandedLocalization.lean) is proved as
  `NHBandPoisson.expanded_theorem1_4` for both conditional eigenline laws.
  [Threshold splitting](NHBandPoisson/ThresholdProfileSplitting.lean) gives the
  logarithm in (2.15). [Dyadic summation](NHBandPoisson/ThresholdTailExpectation.lean)
  with the original overlapping cyclic cutoffs yields an interval of at most
  $C W(W+1) \varepsilon^{-2} \log^2(2/\varepsilon)$ sites.
* [Theorem 1.8(a)](circular-law/CrossoverBulkMovingWindow.lean) is checked as
  `NHBandPoisson.critical_crossover_throughout_bulk`. It treats moving bulk centers,
  locally uniform factorial and divided densities, and total variation on each
  bounded Borel window. [The Ginibre endpoint](NHBandPoisson/CrossoverCenterAspectContinuity.lean)
  is checked separately.
* [Theorems 1.3 and 1.8(c)](circular-law/PoissonColumnTheorems.lean)
  use the new Poisson range $W/\sqrt{N}\to0$. The [far regime](circular-law/PoissonExpanded.lean)
  is proved in `poisson_expanded_far`. The [full Laplace and process limits](circular-law/PoissonFullRange.lean)
  and the infinite-time Poisson endpoint use `poisson_column_estimates`.
  The [translation argument](circular-law/PoissonTypicalTheorems.lean) reduces
  both path ratios to the tilted good-set estimates of Section 4.1.
  [The measured law](NHBandPoisson/PoissonRatioIncrements.lean) holds for
  every deleted coordinate. [The directional estimates](NHBandPoisson/PoissonRatioSlopes.lean)
  on profiles carrying half the tilted mass imply the translated log bound.
  [Integration](NHBandPoisson/PoissonRatioTranslation.lean) and
  [absorption of the cubic error](NHBandPoisson/PoissonRatioRates.lean)
  give [both half moments](NHBandPoisson/PoissonPathRatios.lean).
  [Both moments in (4.4)](NHBandPoisson/PoissonPrefactorBound.lean) are proved
  in `poisson_path_ratios`. The inverse moment is used at distances at most $W$.
  The multiple-hit and bad-mark conclusions are checked without additional
  analytic hypotheses as `poisson_open_multiple_hit` and `poisson_near_bad_marks`.
  [Both assertions of Lemma 7.1](NHBandPoisson/PoissonDerivativeTail.lean)
  now follow from the two ordinary path ratios. The second assertion is
  a bound on the discarded mass integrated over arbitrary bulk disks.
  [A nearby-block sum](NHBandPoisson/PoissonTailBlock.lean) controls the
  share of a block. [The transpose identity](NHBandPoisson/PoissonTailEigenpair.lean)
  uses a common scalar for both marks. [Profile weights](NHBandPoisson/PoissonTailDirection.lean)
  then reduce the coordinate estimate to the [ordinary direction law](NHBandPoisson/PoissonTailDirectionMean.lean),
  with cost at most two per eigenvalue. [The combined estimate](NHBandPoisson/PoissonTailEnvelopeMean.lean)
  includes the two exceptional ranges of the aggregate mark.
  [The first derivative estimate](NHBandPoisson/PoissonDerivativeMean.lean)
  now follows from (4.4). It uses [single-row averaging at every spectral point](NHBandPoisson/PoissonSingleRowWeight.lean),
  [the square-root mark identity](NHBandPoisson/PoissonDerivativeFirstMoment.lean),
  and [the profile calculation](NHBandPoisson/PoissonDerivativeProfile.lean).
  [The averaged shift estimate in Appendix C.1](NHBandPoisson/PoissonOpenShift.lean)
  is proved. It uses [the two branches](NHBandPoisson/PoissonShiftShareBranches.lean),
  [the exponential share tail](NHBandPoisson/PoissonShiftBetaTail.lean), and
  [the first moment of the rescaled share](NHBandPoisson/PoissonShiftShareMean.lean). [Step 3 of Section 7.2](NHBandPoisson/PoissonProbeLogMoments.lean)
  uses [Gaussian regression](NHBandPoisson/PoissonProbePinMean.lean) and
  [the quotient rule](NHBandPoisson/PoissonProbeOpenSlope.lean) to bound
  the logarithmic moment at every pair of bulk points. [Step 4 of Section 7.2](NHBandPoisson/PoissonProbeLogTail.lean)
  deduces the derivative supremum estimate from the single-point log moment
  using [disk means](NHBandPoisson/PoissonProbeLogMean.lean) and
  [integration against the marked law](NHBandPoisson/PoissonProbeLogExchange.lean). [The multiple-hit proof](NHBandPoisson/PoissonProbeTransfer.lean)
  bounds [the pole event](NHBandPoisson/PoissonProbePoles.lean) and
  [the replacement-row second moment](NHBandPoisson/PoissonProbeActionMean.lean)
  before applying [analytic exclusion of a second zero](NHBandPoisson/PoissonSecondZero.lean).
  [The reduction](circular-law/PoissonColumnReduction.lean) derives the
  good-mark test in Section 7.3, Step 5 from the lower derivative tail. It uses
  [the inverse-mark and path-end estimates](NHBandPoisson/PoissonMarkSpectral.lean)
  and [the half-mass test](NHBandPoisson/PoissonMarkLoss.lean).
  [The summation over paths](NHBandPoisson/PoissonMarkTransfer.lean) keeps the
  two thresholds independent, so no quantitative derivative-tail rate is needed.
  [The reduction](NHBandPoisson/PoissonFullRangeReduction.lean) handles sequences
  alternating between regimes. [The diagonal argument](NHBandPoisson/CrossoverPoissonFullRangeDiagonal.lean)
  only requires convergence of centered matrices in the slow regime.
* [Count vectors in Theorem 1.3](circular-law/PoissonExpandedCounts.lean)
  converge in Wasserstein distance by `poisson_count_wasserstein`. The two
  normalizations give intensity one and, for growing widths, inverse π.
  The result covers bounded Borel continuity sets disjoint up to null sets.
  [Uniform first moments](NHBandPoisson/PoissonFullRangeWindowMean.lean)
  handle the change in normalization.
* [Finite-time interpolation](circular-law/CrossoverFiniteTimeInterpolation.lean)
  in Corollary 16.2 is proved in total variation on bounded Borel windows,
  including time zero. [Count-vector continuity](circular-law/CrossoverCountFiniteTime.lean)
  holds at every finite time, including the Ginibre endpoint.
  [Uniform count comparison](circular-law/CrossoverCountBulkFinite.lean)
  is proved on bounded aspect ratios for any finite family of bounded Borel sets.
  [The full comparison](circular-law/PoissonInterpolation.lean) holds on
  bounded continuity sets at all effective times. [The count conclusion
  of Theorem 1.8(c)](circular-law/CrossoverPoissonCountEndpoint.lean) follows
  from its vague limit.
* The [disk comparison in Section 7.3](NHBandPoisson/PoissonNearDiskTransfer.lean)
  follows from these estimates. The [residue test](NHBandPoisson/PoissonResidueMarks.lean)
  uses actual ring and path resolvent columns. Lean checks the
  [integration over a common disk](NHBandPoisson/PoissonResidueMean.lean),
  [distinct matches](NHBandPoisson/PoissonResidueMatching.lean),
  [cross-path pair bound](NHBandPoisson/PoissonNearCrossPairs.lean),
  [discard estimate](NHBandPoisson/PoissonNearRetention.lean) and
  [first-moment comparison](NHBandPoisson/PoissonResidueL1.lean).

## Earlier versions

This Lean project formalizes the main results of Yi Han's *Localization, delocalization
and Poisson statistics for non-Hermitian Gaussian block band matrices*.
The checked proof includes the sup-norm estimate when $W/\sqrt N\to\infty$
and simultaneous block-mass equidistribution when $W^2/(N\log N)\to\infty$.
The result is `NHBandPoisson.theorem1_1 : Theorem1_1` in
[TheoremOneOne.lean](NHBandPoisson/TheoremOneOne.lean). The project also
proves the bulk eigenline localization result in Theorem 1.2 as
`NHBandPoisson.theorem1_2 : Theorem1_2` in
[TheoremOneTwo.lean](NHBandPoisson/TheoremOneTwo.lean). The
[circular-law extension](circular-law/README.md) proves
`NHBandPoisson.theorem1_4 : Theorem1_4`, with the width-uniform lower bound
on the limiting bulk density and uniform convergence of the unfolded
Laplace functionals to the unit-intensity planar Poisson Laplace functional.
It also proves convergence in law of the unfolded counting measures,
in the vague topology, for every sequence of bulk centers as
`NHBandPoisson.theorem1_4_pointProcess`. The axiom audits for all four
declarations report `propext`, `Classical.choice`, and `Quot.sound`.
Theorem 3.8 proves the same mass localization on a nonwrapping interval
of the ordinary open chain and includes the open-chain resolvent,
least-singular-value, correlation and simultaneous eigenvector bounds.
[TheoremThreeEight.lean](NHBandPoisson/TheoremThreeEight.lean)

## Build

The project pins Lean and Mathlib v4.35.0. This archive includes the
Lean source dependencies of the circular-law proof. A fresh setup needs
access to the pinned Mathlib package and its dependencies.

```bash
lake exe cache get
lake build NHBandPoisson CircularLawProof
lake env lean CheckCurrent.lean
lake env lean circular-law/CheckCircularProof.lean
```

The two audit files list the axioms used by the checked declarations.
The project contains 1,033,428 Lean lines in the main library, including
its umbrella module. This count excludes the audit script, the separate
circular-law extension and the 158,838 lines in the bundled
[circular-law dependencies](circular-law/dependencies/README.md).

## Formalized so far

- [LemmaSixOne.lean](NHBandPoisson/LemmaSixOne.lean) proves the energy
  score bounds directly for positive block masses. It checks the
  neighboring ratio bounds, the decay of the path boundary layer,
  and the positive margin at every vertex of a sufficiently long path.

- [LemmaThreeFive.lean](NHBandPoisson/LemmaThreeFive.lean) proves
  locality of the two pinned weights and the diagonal resolvent for
  periodic and open boxes. The coupling uses the same Gaussian
  coordinates on the shared interval. The open-chain decay depends
  on the distance to the cut bonds of the interval.

- [LemmaTwoTwo.lean](NHBandPoisson/LemmaTwoTwo.lean) proves the
  nonnegative-coefficient polynomial formulas for the ring and open-chain
  mass densities, and imports the corresponding directional second
  derivative bounds and positivity of every block mass at each spectral
  point.

- [Model.lean](NHBandPoisson/Model.lean) defines the periodic ensemble
  as a finite product of complex Gaussian samples indexed by directed
  supported entries. It verifies the supported-entry marginal and adjoint
  invariance.
- [Delocalization.lean](NHBandPoisson/Delocalization.lean) defines both regimes
  of the statement as `Theorem1_1 : Prop`. The failure event is Borel and
  quantifies over every unit left and right eigenvector with eigenvalue in
  the closed bulk disk. The expected-count lemma transfers any almost-sure
  count of right-side violations to a probability bound for both sides at
  a cost of at most two.
- [Profile.lean](NHBandPoisson/Profile.lean) proves the deterministic
  inequalities in Section 2.4. A log-mass range bounded by $r$ yields
  block masses between $e^{-r}/\ell$ and $e^r/\ell$, so the maximum
  relative error is at most $e^r-1$. If each squared coordinate is at most
  $q$ times its block mass, the squared sup norm is at most $q e^r/\ell$.

- [SimpleSpectrum.lean](NHBandPoisson/SimpleSpectrum.lean) proves almost-sure
  simplicity for the periodic Gaussian ensemble. The proof uses a polynomial
  resultant and a diagonal test matrix with distinct diagonal values.
- [Eigenvalues.lean](NHBandPoisson/Eigenvalues.lean) and
  [Eigenlines.lean](NHBandPoisson/Eigenlines.lean) construct a Borel enumeration
  of the eigenvalues and an orthogonal projector representing each right
  eigenline on the simple-spectrum event.
- [Intensity.lean](NHBandPoisson/Intensity.lean) constructs the normalized
  joint intensity directly from the ensemble and proves its expected-count
  identity. [Disintegration.lean](NHBandPoisson/Disintegration.lean) constructs
  the conditional law relative to the spectral marginal.
- [ProfileIntensity.lean](NHBandPoisson/ProfileIntensity.lean) and
  [Asymptotic.lean](NHBandPoisson/Asymptotic.lean) prove the passage from the
  marked-eigenpair tail through the expected count to both asymptotic regimes.
  The same implication holds with a fixed quadratic correction to the finite
  log-mass range scale.

- [NonzeroCoordinates.lean](NHBandPoisson/NonzeroCoordinates.lean) proves
  almost-sure nonvanishing of every coordinate of every right eigenvector.
  A directed cyclic shift witnesses the nonzero principal-minor resultants.
- [ProjectiveIntensity.lean](NHBandPoisson/ProjectiveIntensity.lean) proves
  the pinned projective chart formula for the actual Gaussian law by
  solving the diagonal entries and applying the area formula on measurable
  eigenvalue branches. [ChartJacobian.lean](NHBandPoisson/ChartJacobian.lean)
  proves the exact factor between the diagonal and residual Jacobians.
  [ResidualJacobian.lean](NHBandPoisson/ResidualJacobian.lean) identifies
  the complex derivative matrix. [UnlabelledIntensity.lean](NHBandPoisson/UnlabelledIntensity.lean)
  sums the spectral branches and proves the density formula on the entire
  pinned chart by showing that the exceptional sets contribute zero.
- [RowGaussian.lean](NHBandPoisson/RowGaussian.lean) proves the joint product
  law of the row actions on a fixed vector.
  [ConstraintDensity.lean](NHBandPoisson/ConstraintDensity.lean) computes
  its density at the prescribed eigenpair values and identifies the exact
  ring-energy factor and block-mass powers in Step 4 of Lemma 2.2.
- [GaussianRegression.lean](NHBandPoisson/GaussianRegression.lean) proves
  independence of a circular Gaussian row's action and residual.
  [BandRegression.lean](NHBandPoisson/BandRegression.lean) gives the resulting
  disintegration formula for the actual matrix law and verifies that the
  conditional matrix satisfies the prescribed constraint at every action.
  [ConstraintChangeOfVariables.lean](NHBandPoisson/ConstraintChangeOfVariables.lean)
  gives the second description of the same joint law by changing variables
  from the diagonal entries to the action of the matrix on a fixed vector.
- [PointwiseRegression.lean](NHBandPoisson/PointwiseRegression.lean) proves
  that the two joint-law formulas agree at every prescribed action when
  tested against a nonnegative continuous observable.
  [KacRice.lean](NHBandPoisson/KacRice.lean) combines this with the chart
  integral to prove the Kac–Rice identity with the exact ring-energy factor
  and the Gaussian expected squared Jacobian.
- [RegressionMoments.lean](NHBandPoisson/RegressionMoments.lean) proves the
  conditional row covariance. [JacobianMoments.lean](NHBandPoisson/JacobianMoments.lean)
  identifies the expected squared Jacobian as a finite mixed determinant of
  explicit row moments. [DeterminantMoment.lean](NHBandPoisson/DeterminantMoment.lean)
  proves rowwise linearity and cancellation for repeated rank-one rows.
  [DeterminantSpread.lean](NHBandPoisson/DeterminantSpread.lean) shows that
  spreading a rank-one mean evenly among identical centered row moments
  preserves the determinant moment, as in Appendix B.1.
  [DeterminantPositivity.lean](NHBandPoisson/DeterminantPositivity.lean)
  proves positivity and rowwise monotonicity for positive semidefinite
  moments by a finite Gram expansion.
  [DeterminantReductions.lean](NHBandPoisson/DeterminantReductions.lean)
  and [DeterminantBlocks.lean](NHBandPoisson/DeterminantBlocks.lean)
  verify column scaling, transverse diagonal removal, the identical-row
  factorial formula, and factorization for a fixed row assignment.
- [Energy.lean](NHBandPoisson/Energy.lean), [Scores.lean](NHBandPoisson/Scores.lean),
  and [GibbsScore.lean](NHBandPoisson/GibbsScore.lean) prove the ring Hessian
  formula, uniform coercivity near the flat profile, a global curvature
  bound, the ring part of Lemma 6.1, and the Gibbs score translation estimate
  used in (6.1).
  [GibbsScoreTail.lean](NHBandPoisson/GibbsScoreTail.lean) proves the optimized
  two-sided score bound for measurable prefactors with bounded log-slopes
  and the union bound for the centered scores.
  [FlatScoreLinear.lean](NHBandPoisson/FlatScoreLinear.lean) verifies the
  coercivity and invertibility of the flat Hessian on zero-sum increments.
  [GibbsPrefixTail.lean](NHBandPoisson/GibbsPrefixTail.lean) uses the inverse
  flat Hessian and a uniform quadratic remainder to control all prefix sums
  under the reference Gibbs weight.
  [GibbsRangeScale.lean](NHBandPoisson/GibbsRangeScale.lean) verifies the
  resulting scale with the quadratic correction. [GibbsComparison.lean](NHBandPoisson/GibbsComparison.lean)
  proves the transfer of an integral tail when the reference weight is
  comparable on a set carrying at least half its mass.
- [BlockUnitary.lean](NHBandPoisson/BlockUnitary.lean) proves that the
  Gaussian band law is invariant under unitary conjugation in each block.
  [UnitaryEigenlines.lean](NHBandPoisson/UnitaryEigenlines.lean) transports
  this invariance to the marked eigenpair intensity.
  [GaussianRadial.lean](NHBandPoisson/GaussianRadial.lean) proves the exact
  exponential law of the squared modulus. [UnitaryDirection.lean](NHBandPoisson/UnitaryDirection.lean)
  proves the exact squared-coordinate share tail $(1-h)^{W-1}$ for
  normalized Gaussian directions. [CoordinateTail.lean](NHBandPoisson/CoordinateTail.lean)
  bounds the corresponding coordinate-share tail for the actual conditional
  eigenline law almost everywhere under the spectral marginal.
  [MassOnlyReduction.lean](NHBandPoisson/MassOnlyReduction.lean) combines the
  coordinate bound over all sites and reduces both asymptotic regimes to
  concentration of the log block-mass range.
- [InvariantJacobian.lean](NHBandPoisson/InvariantJacobian.lean) identifies
  the pinned Jacobian modulus at the eigenpair constraint with the modulus
  of the linear coefficient of the shifted characteristic polynomial.
  [RegressionEquivariance.lean](NHBandPoisson/RegressionEquivariance.lean)
  and [AlignedJacobian.lean](NHBandPoisson/AlignedJacobian.lean) show that
  the expectation under exact regression depends only on the block masses
  up to scale.
- [BlockChartVolume.lean](NHBandPoisson/BlockChartVolume.lean) verifies the
  radial integration and the cancellation of the constraint's mass factors
  in log coordinates. [LogMassIntensity.lean](NHBandPoisson/LogMassIntensity.lean)
  gives the exact joint density of the actual marked eigenvalue and its
  pinned log-mass profile.
- [AlignedRowMoments.lean](NHBandPoisson/AlignedRowMoments.lean) evaluates
  the projected covariance and shows that the amplitude and transverse
  parts have zero cross moment. [AmplitudeVariance.lean](NHBandPoisson/AmplitudeVariance.lean)
  proves the spectral lower bound from Appendix B.4.

- [AlignedPrefactorExpansion.lean](NHBandPoisson/AlignedPrefactorExpansion.lean)
  expands the actual Jacobian prefactor into amplitude and transverse mixed
  minors. [SpectralColumnMoment.lean](NHBandPoisson/SpectralColumnMoment.lean)
  proves the spectral-column upper bound. [SpectralLowerMoment.lean](NHBandPoisson/SpectralLowerMoment.lean)
  proves the generic lower bound by extracting a positive rank-one spectral part.
  [EdgeMomentComparison.lean](NHBandPoisson/EdgeMomentComparison.lean) passes
  the deleted-column Cauchy–Binet bound to the mixed moments, and
  [RingIncidence.lean](NHBandPoisson/RingIncidence.lean) proves that every maximal
  minor of the pinned cycle incidence matrix has determinant modulus one.
  [EdgeSignIsolation.lean](NHBandPoisson/EdgeSignIsolation.lean) shows that
  the moments after averaging a bond’s two signs bound its deleted-bond minor.
- [ReferencePrefactorSlopes.lean](NHBandPoisson/ReferencePrefactorSlopes.lean)
  verifies a uniform log-slope bound for positive sums of the local factors
  from Appendix C.4. [GibbsConcentration.lean](NHBandPoisson/GibbsConcentration.lean)
  derives the mass-range tail from polynomial comparison with a reference
  weight having uniformly bounded log-slopes.

- [ActualPrefactorComparison.lean](NHBandPoisson/ActualPrefactorComparison.lean)
  verifies the two inequalities between the actual Jacobian prefactor and
  the reference sum. The upper bound holds on all profiles. The reverse
  bound holds on the fixed cube of increments and uses the support on two
  incident bonds to control the cost of symmetrization.
- [DeletedBondAssignment.lean](NHBandPoisson/DeletedBondAssignment.lean)
  factors a feasible deleted-bond minor into local determinants and
  factorials. [ReferenceBondMass.lean](NHBandPoisson/ReferenceBondMass.lean)
  matches each term to the exact local factors and cancels the geometric
  masses around the cycle.
- [PositiveRingReference.lean](NHBandPoisson/PositiveRingReference.lean)
  identifies the reference as a strictly positive finite sum whose log
  slopes are bounded uniformly. [TheoremOneOne.lean](NHBandPoisson/TheoremOneOne.lean)
  combines this with the density and Gibbs estimates to prove both
  conclusions of Theorem 1.1.

[TheoremOneOneVanishingError.lean](NHBandPoisson/TheoremOneOneVanishingError.lean)
gives the deterministic vanishing errors in Theorem 1.1 and an eventual
exceptional probability bounded by `N^(-D)` in both regimes.

## Proof detail

Theorem 1.1 follows from the finite log-mass bound $O(t+t^2)$, where
$t=\sqrt{N\log N}/W$. [LemmaTwoThree.lean](NHBandPoisson/LemmaTwoThree.lean)
proves the sharp $O(t)$ bound at each bulk spectral point for both
conditional eigenline laws when $\ell\le W$. Its proof uses the
sum of squared increments to control the score remainder. Both
results depend on Lean's standard axioms.

## Localization at a prescribed bulk eigenvalue

[TheoremOneTwo.lean](NHBandPoisson/TheoremOneTwo.lean) proves
`NHBandPoisson.theorem1_2 : Theorem1_2` for every width $W\ge 1$ and every
box with at least four blocks. For both left and right eigenlines, the
conditional probability of a cyclic interval containing at least $1-\varepsilon$
of the squared norm is at least $1-\varepsilon$. The interval has at most
$800000009\, W(W+1)\varepsilon^{-4}$ sites.

- [PinnedLineKernel.lean](NHBandPoisson/PinnedLineKernel.lean) normalizes
  the full Kac–Rice slice at each spectral point and checks disintegration
  against the actual joint counting intensity.
  [LeftEigenlineKernel.lean](NHBandPoisson/LeftEigenlineKernel.lean) gives the
  same identity for left eigenlines by adjoint invariance.
- [AlignedMassNumerator.lean](NHBandPoisson/AlignedMassNumerator.lean)
  expresses the numerator of the actual Jacobian weight as a nonnegative
  log-convex function after clearing its neighborhood-mass denominators.
  [ProfileDirectionalCurvature.lean](NHBandPoisson/ProfileDirectionalCurvature.lean)
  uses a symmetric finite-difference form of the paper's upper curvature bound.
- [ProfileMassSplitting.lean](NHBandPoisson/ProfileMassSplitting.lean) bounds
  the product of two separated masses. The cyclic covering and dyadic sum
  give the pair-tail estimate in
  [ProfileTailExpectation.lean](NHBandPoisson/ProfileTailExpectation.lean).
  [LineLocalization.lean](NHBandPoisson/LineLocalization.lean) applies
  Markov's inequality and identifies the interval in consecutive site coordinates.

## Eigenvector correlations and simultaneous bounds

[PropositionThreeSix.lean](NHBandPoisson/PropositionThreeSix.lean) proves
the eigenvector and spectral-projector correlation estimates for both the
periodic ensemble and the ordinary open chain. It integrates the
two-coordinate marks over any Borel subset of a closed bulk disk.
[CorollaryThreeSeven.lean](NHBandPoisson/CorollaryThreeSeven.lean) gives
a single event on which every normalized bulk eigenvector has an exponential
envelope. A left and right eigenvector at the same eigenvalue can use the
same maximizing block as their center. The statement also allows the failure
probability and prefactor to use an ambient size larger than the box.

## Theorem 1.4

The v64 statement `Theorem1_4_v64` adds the uniform growing-width density
estimate with rate $W^{-1/200}$ and the Poisson limit at scale $\sqrt N$ with
intensity $1/\pi$. [GrowingDensityFromDiskExpansion.lean](NHBandPoisson/GrowingDensityFromDiskExpansion.lean)
derives the density estimate from the reference-ring disk expansion using
the annulus difference quotient, the finite-density variation bound and
the exponentially accurate finite-volume comparison.
[GrowingDensityRingDiagonalResponse.lean](NHBandPoisson/GrowingDensityRingDiagonalResponse.lean)
reduces the exact disk fraction to a pinned row and proves the $O(W^{-5})$
comparison with the central row of the reference path.
[GrowingDensityPinnedRadialFactor.lean](NHBandPoisson/GrowingDensityPinnedRadialFactor.lean)
identifies the resulting exponential with the actual pinned share and
neighborhood mass. The proof also checks the two-branch Beta response,
the frozen transfer matrix and its boundary estimates, the localized Hessian
inverse, and the clipped-score integration-by-parts identity.
Equal row and column margins determine each supported allocation table
from its edge fluxes. The witness table preserves the prescribed two
near-flat cuts while retaining the equal margins at an arbitrary pin.
[GrowingDensityTableBadBuffer.lean](NHBandPoisson/GrowingDensityTableBadBuffer.lean)
bounds the probability that either buffer has no good cut under the
independent reference law. The exact fixed-sign table factors and their
normalizer transfer this estimate to both pin branches. After fixing both
cut fluxes and the exterior table, a feasible window refill gives the
inner normalizer lower bound. Summing over the good cut pairs and the
exterior fibers gives a bound under the whole fixed-sign table law.
For any fixed logarithmic window around the pin, the probability of a
row violating the $2W^{-1/20}$ allocation estimate decays faster than
any fixed power of $W$. The analytic transfer estimates compare the
actual and frozen finite sign laws when those tables are good.
[GrowingDensityPinConditionalGibbs.lean](NHBandPoisson/GrowingDensityPinConditionalGibbs.lean)
proves the missing-direction tail from a uniform coordinate log-slope
bound. The pinned table prefactors satisfy this bound in both branches.
The Gaussian kernel chart and projective law now apply at any pin.
[GrowingDensityKernelThetaShare.lean](NHBandPoisson/GrowingDensityKernelThetaShare.lean)
identifies the exact joint increment and missing-direction law in the
Beta chart, including the distinguished and transverse cofactor moments.
The outward marked columns give the exact factorial and reference
weight calculation, including the transverse multiplier at the pin.
[GrowingDensityPinnedActualJointLaw.lean](NHBandPoisson/GrowingDensityPinnedActualJointLaw.lean)
connects the grouped cofactor expansion to these table sums and proves
the exact two-branch Gibbs law for the deleted-row kernel.
[GrowingDensityPinnedMarginalLaw.lean](NHBandPoisson/GrowingDensityPinnedMarginalLaw.lean)
integrates out the pin direction and identifies the normalized increment law.
[GrowingDensityReferenceBetaDisk.lean](NHBandPoisson/GrowingDensityReferenceBetaDisk.lean)
combines the conditional Beta response under that law with the reference-ring
comparison at order $W^{-5}$.
[GrowingDensityPinnedRawBranchWidthRate.lean](NHBandPoisson/GrowingDensityPinnedRawBranchWidthRate.lean)
proves the $W^{-1/40}$ branch-ratio estimate uniformly on the prescribed
small-log window. The marginal prefactor has a differentiable logarithm
with a global coordinate score bound.
[GrowingDensityPinnedGoodEvent.lean](NHBandPoisson/GrowingDensityPinnedGoodEvent.lean)
proves the good-increment event for the actual normalized marginal with
arbitrary polynomial tail, including the exponential decay of the
boundary correction away from the two endpoints.
[GrowingDensityPinnedClippedMoments.lean](NHBandPoisson/GrowingDensityPinnedClippedMoments.lean)
proves the clipped covariance and mean bounds from the local prefactor
estimate and the good-box and padding bounds. The
energy Taylor estimates and their scaling on logarithmic windows are
checked for the exact open-path potential. The tilted Beta recurrence
proves the first-order moment expansion, its parameter derivative, and
the conditional response error of order $t/W^2$.
[GrowingDensityDiskPrecursors.lean](NHBandPoisson/GrowingDensityDiskPrecursors.lean)
proves the disk expansion from the central profile, prefactor and moment
rates at the paper's scales, with the Lipschitz bound on the correction.
[GrowingDensityActualReferenceExpansion.lean](NHBandPoisson/GrowingDensityActualReferenceExpansion.lean)
proves the local prefactor estimate on the actual good event and closes
the disk expansion. The two frozen transverse row scores cancel.
The remaining score is the explicit pin correction and the slope of the
mass prefactor. [PoissonTheoremV64.lean](NHBandPoisson/PoissonTheoremV64.lean)
implements the rescaling for the periodic box and ordinary path. The
circular-law companion proves `NHBandPoisson.theorem1_4_v64 : Theorem1_4_v64`.

[PoissonStatement.lean](NHBandPoisson/PoissonStatement.lean) states the
infinite-length density limit, the bulk lower bound, and the uniform
Laplace-functional conclusion. The circular-law extension proves this
statement using the checked bulk lower bound. It uses the two existing
Lean projects listed in [its build instructions](circular-law/README.md).
[PoissonPointProcessLimit.lean](NHBandPoisson/PoissonPointProcessLimit.lean)
derives convergence in law from the Laplace limit, using the Poisson law
constructed from independent samples on disjoint annuli in
[PlanarPoissonLaw.lean](NHBandPoisson/PlanarPoissonLaw.lean).
[OriginDensityLimit.lean](NHBandPoisson/OriginDensityLimit.lean) proves
the finite periodic density bound `3/π` at zero and the limit `1/π`
when the width tends to infinity and the logarithm of the matrix size
is sublinear in the width. [BulkDensityAtOrigin.lean](NHBandPoisson/BulkDensityAtOrigin.lean)
passes to the infinite-length density and to the shrinking neighborhood
of zero specified in the paper. The circular-law extension verifies the
explicit `sqrt(N / π)` scaling in [PoissonAtOrigin.lean](circular-law/PoissonAtOrigin.lean).

The proof includes the following ingredients.

- [OpenBox.lean](NHBandPoisson/OpenBox.lean) defines the ordinary open law
  and proves its coupling to the ring by cutting the wraparound bonds.
  [BoxSpectralMinors.lean](NHBandPoisson/BoxSpectralMinors.lean) proves
  almost-sure nonsingularity at fixed spectral parameters.
- [BoxResolventMoments.lean](NHBandPoisson/BoxResolventMoments.lean) proves
  fractional moments of a resolvent column restricted to the sites active
  in the chosen row. [ResolventTrace.lean](NHBandPoisson/ResolventTrace.lean)
  expresses the trace as a sum over the eigenvalue multiset.
  [RowMassRadialTail.lean](NHBandPoisson/RowMassRadialTail.lean) identifies
  the sum of the exterior Gaussian row averages with the expected count
  outside the spectral circle, for both box laws.
- [MeanSpectralDensity.lean](NHBandPoisson/MeanSpectralDensity.lean) proves
  the finite-box expected-count identity in Definition 1.3 using an
  independent Gaussian trace shift.
  [FiniteDensitySmoothness.lean](NHBandPoisson/FiniteDensitySmoothness.lean)
  proves that both densities are finite and smooth, using the Gaussian
  Fourier transform.
  [EigenlineMarkedDensity.lean](NHBandPoisson/EigenlineMarkedDensity.lean)
  proves the same smoothness for bounded measurable marks of the left
  and right eigenlines.
  [SpectralRotation.lean](NHBandPoisson/SpectralRotation.lean) proves
  circularity of the unmarked expected spectra.
- [IndependentBoxLimit.lean](NHBandPoisson/IndependentBoxLimit.lean) proves
  the Poisson Laplace limit for independent arrays under convergent
  linearized intensities and vanishing multiple-hit and squared-loss terms.

- The marked spectral averaging formula (3.1) for both box laws is checked
  for arbitrary nonnegative Borel marks of the eigenvalue and matrix.
  The diagonal weight is the squared coefficient of the simple resolvent
  pole, and the two Gaussian constructions of the row slice agree at each
  prescribed action. The radial-tail formula (3.2) is checked for the total
  marked density at every spectral point.
  [BoxSpectralSlice.lean](NHBandPoisson/BoxSpectralSlice.lean) constructs
  the row-averaged measure explicitly. [JointEigenpairIntensity.lean](NHBandPoisson/JointEigenpairIntensity.lean)
  proves the joint disintegration of the two eigenlines and the matrix.
  For almost every spectral point, weighting that probability law by
  the total projector mark and the mean spectral density recovers the
  row-averaged measure.
- The path proof has the endpoint allocation factorials, the conversion to
  Poisson and multinomial reference weights, and the flat transfer-matrix
  commutator, including the derivative of the actual interior factors at
  flat masses. Lean also checks the balanced table, bad-row moment estimates,
  and the entrywise accumulation of errors over a transfer product.
- At each fixed spectral parameter, the open-chain kernel line obtained by
  omitting a last-block row has almost surely nonzero coordinates. The
  [fixed kernel chart](NHBandPoisson/FixedKernelChart.lean) and its
  [Jacobian](NHBandPoisson/FixedKernelJacobian.lean) are checked.
  [OpenKernelDensityRegression.lean](NHBandPoisson/OpenKernelDensityRegression.lean)
  proves the resulting Gaussian regression formula for the actual box law.
  [KernelOmittedDirection.lean](NHBandPoisson/KernelOmittedDirection.lean)
  verifies the block-mass law under changes of the omitted output direction.

- [OpenKernelEnergy.lean](NHBandPoisson/OpenKernelEnergy.lean) factors the
  open-chain Gaussian action density into block masses and the Gibbs
  potential of Appendix D, including the correction for the omitted equation.
  [KernelTransferPerturbation.lean](NHBandPoisson/KernelTransferPerturbation.lean)
  proves the uniform comparison to the flat transfer commutator.
  [PathEnergyScores.lean](NHBandPoisson/PathEnergyScores.lean) gives the
  geometric boundary-layer estimate on neighboring log masses.
  [PathPotential.lean](NHBandPoisson/PathPotential.lean) computes the
  derivative in independent path increments.

- [PathGibbsScore.lean](NHBandPoisson/PathGibbsScore.lean) gives a simultaneous
  score tail bound, and [PathGibbsBoundary.lean](NHBandPoisson/PathGibbsBoundary.lean)
  converts it into a bound on the log-mass increments throughout the path.
  [PathPrefactorSlopes.lean](NHBandPoisson/PathPrefactorSlopes.lean) verifies
  a width-independent log-slope bound for the positive table expression of
  (D.2). [OpenKernelPathPotential.lean](NHBandPoisson/OpenKernelPathPotential.lean)
  identifies the actual block-mass energy and endpoint factor in these
  coordinates. [KernelPhaseAverage.lean](NHBandPoisson/KernelPhaseAverage.lean)
  verifies cancellation of the cross terms in the projected cofactor moment.

- [KernelSphereCofactorAverage.lean](NHBandPoisson/KernelSphereCofactorAverage.lean)
  gives the distinguished and transverse squared-cofactor weights under the
  unitary-invariant sphere law. The projection's finite Cauchy–Binet identity
  is in [KernelProjectionCofactors.lean](NHBandPoisson/KernelProjectionCofactors.lean).
  [OpenKernelProjectedRegression.lean](NHBandPoisson/OpenKernelProjectedRegression.lean)
  verifies the Gaussian row law after changing the omitted output direction.
  [GaussianProjectiveChart.lean](NHBandPoisson/GaussianProjectiveChart.lean)
  derives the isotropic Gaussian projective volume, and
  [KernelPinnedGram.lean](NHBandPoisson/KernelPinnedGram.lean) relates the
  pinned determinant to the coordinate-free Gram determinant.

- [OpenKernelProjectiveLaw.lean](NHBandPoisson/OpenKernelProjectiveLaw.lean)
  gives the actual fixed-parameter law against every measurable
  scale-invariant mark. [OpenKernelAlignedSphereLaw.lean](NHBandPoisson/OpenKernelAlignedSphereLaw.lean)
  aligns the input blocks after averaging the omitted output direction.
  [OpenKernelAlignedGammaLaw.lean](NHBandPoisson/OpenKernelAlignedGammaLaw.lean)
  replaces the ambient Gaussian coordinates by independent gamma block
  masses in that formula.

- [OpenKernelAngleGibbsLaw.lean](NHBandPoisson/OpenKernelAngleGibbsLaw.lean)
  proves the projected kernel Gibbs formula of (D.1) in ordinary Lebesgue
  path-increment coordinates, with its distinguished and transverse
  determinant factors. [OpenKernelRowMoments.lean](NHBandPoisson/OpenKernelRowMoments.lean)
  expresses both determinant moments through the actual independent Gaussian
  rows. [OpenPathAmplitudeBasis.lean](NHBandPoisson/OpenPathAmplitudeBasis.lean)
  computes the determinant factors for the weighted path coordinates and the
  variance rescaling. [OpenKernelOutwardMoments.lean](NHBandPoisson/OpenKernelOutwardMoments.lean)
  gives the two outward amplitude moments.
  [AllocationBijections.lean](NHBandPoisson/AllocationBijections.lean) counts
  the labeled transverse assignments with prescribed table entries.
  [OpenKernelNormalizedGibbsLaw.lean](NHBandPoisson/OpenKernelNormalizedGibbsLaw.lean)
  gives the exact normalized tangent prefactor with endpoint factor
  \(S_n / \prod_b \mu_b\), and
  [OpenKernelNormalizedMoments.lean](NHBandPoisson/OpenKernelNormalizedMoments.lean)
  converts each normalized cofactor expectation to the mixed determinant of
  the retained row moments after deleting its deterministic anchor.

- [OpenKernelForcedDiagonals.lean](NHBandPoisson/OpenKernelForcedDiagonals.lean)
  expands that mixed determinant over the allowed forced transverse labels.
  [OpenKernelSpreadMeans.lean](NHBandPoisson/OpenKernelSpreadMeans.lean)
  spreads the distinguished mean among the surviving rows when it is present.
  [PathDeterminantAssignments.lean](NHBandPoisson/PathDeterminantAssignments.lean)
  splits a squared path-amplitude determinant into compatible assignments of
  bonds to endpoints. [AllocationTableSum.lean](NHBandPoisson/AllocationTableSum.lean)
  groups the transverse bijections into tables with the exact factorial weights.
  [OpenKernelSectorExpansion.lean](NHBandPoisson/OpenKernelSectorExpansion.lean)
  proves the actual transverse minor formula. The companion orientation expansion
  and its signed local covariance are in
  [OpenKernelAmplitudeExpansion.lean](NHBandPoisson/OpenKernelAmplitudeExpansion.lean)
  and [OpenKernelLocalBondMoment.lean](NHBandPoisson/OpenKernelLocalBondMoment.lean).
  [SubsetBlockCounts.lean](NHBandPoisson/SubsetBlockCounts.lean) counts the forced
  and amplitude-row label choices by their block multiplicities.
  [OpenKernelBlockCardinality.lean](NHBandPoisson/OpenKernelBlockCardinality.lean)
  gives the endpoint capacities after forced diagonal selection.
  [OpenKernelReferenceFactors.lean](NHBandPoisson/OpenKernelReferenceFactors.lean)
  identifies each actual assigned minor with the masked (C.4) expression
  after extracting its symmetric bond masses.
  [OpenKernelGroupedForced.lean](NHBandPoisson/OpenKernelGroupedForced.lean)
  regroups the actual cofactor by the exact forced-label counts and path
  orientations. [KernelTableCoefficients.lean](NHBandPoisson/KernelTableCoefficients.lean)
  verifies the change in the cell factorials when the marked columns are
  added. [KernelEndpointFactors.lean](NHBandPoisson/KernelEndpointFactors.lean)
  gives the distinct terminal coefficients in the two branches.
  [OpenKernelReferenceBranch.lean](NHBandPoisson/OpenKernelReferenceBranch.lean)
  proves the exact (D.2) reference table sum for each omitted row, with
  the paper's Poisson and nominal three-cell multinomial probabilities,
  the marked occupancies divided by the width, and the explicit endpoint factor.
  [OpenKernelD2Gibbs.lean](NHBandPoisson/OpenKernelD2Gibbs.lean)
  integrates the exact angle-averaged (D.2) expression against every
  measurable invariant mark of the actual kernel law.
  [OpenKernelD2Slopes.lean](NHBandPoisson/OpenKernelD2Slopes.lean)
  shows the true prefactor is positive and has the width-independent
  log-slope bound. [KernelRowChernoff.lean](NHBandPoisson/KernelRowChernoff.lean)
  and [KernelMultinomialChernoff.lean](NHBandPoisson/KernelMultinomialChernoff.lean)
  prove the individual reference row tail bounds used in (D.3).
  [KernelReferenceBadRow.lean](NHBandPoisson/KernelReferenceBadRow.lean)
  bounds the joint interior-row event. The normalization lower bounds and
  local envelopes are in [KernelStirlingBounds.lean](NHBandPoisson/KernelStirlingBounds.lean),
  [KernelMultinomialLower.lean](NHBandPoisson/KernelMultinomialLower.lean), and
  [KernelLocalEnvelope.lean](NHBandPoisson/KernelLocalEnvelope.lean).
  [KernelBalancedWitnessNormalization.lean](NHBandPoisson/KernelBalancedWitnessNormalization.lean)
  bounds the actual angle normalizer below using the symmetric feasible
  witness. [KernelNormalizedBadCount.lean](NHBandPoisson/KernelNormalizedBadCount.lean)
  combines the independent exponential moment and the witness bound to
  control the expected bad-row count under the actual table law.
  [PathTransferContraction.lean](NHBandPoisson/PathTransferContraction.lean)
  expresses a path orientation sum as an ordered matrix product.
  [PathEnergyTaylor.lean](NHBandPoisson/PathEnergyTaylor.lean) gives the
  interior shift derivative with a telescoping quadratic term.
  [KernelTableTransfer.lean](NHBandPoisson/KernelTableTransfer.lean)
  identifies the exact two-by-two transfer product of a fixed table.
  [TransferGoodRuns.lean](NHBandPoisson/TransferGoodRuns.lean) controls
  the entrywise relative derivative through bad factors.
  [KernelTableDrift.lean](NHBandPoisson/KernelTableDrift.lean) applies
  that bound to the actual per-table angle mixture.
  [KernelPrefactorBoundaryDrift.lean](NHBandPoisson/KernelPrefactorBoundaryDrift.lean)
  proves the actual prefactor drift estimate (D.3) on geometric seed profiles.
  [PathEnergyDirectionalSum.lean](NHBandPoisson/PathEnergyDirectionalSum.lean)
  proves the global energy derivative bound with a telescoping quadratic term.

  [KernelTransmissionMoment.lean](NHBandPoisson/KernelTransmissionMoment.lean)
  proves the uniform angle-specific transmission estimate.
  [OpenKernelEndpointMoment.lean](NHBandPoisson/OpenKernelEndpointMoment.lean)
  proves Lemma 3.2 for the actual Gaussian open chain with its canonical
  terminal pin.

  [OpenResolventShortInterval.lean](NHBandPoisson/OpenResolventShortInterval.lean)
  proves (3.9) for the full endpoint resolvent block of an open chain.

  [SchurGapBoundary.lean](NHBandPoisson/SchurGapBoundary.lean) identifies the
  boundary factors of a Schur-eliminated gap.
  [OpenSchurProduct.lean](NHBandPoisson/OpenSchurProduct.lean) gives the
  deterministic path product bound.
  [DenseGaussianInverseMoment.lean](NHBandPoisson/DenseGaussianInverseMoment.lean)
  bounds fractional inverse moments uniformly in a deterministic shift.
  [BoxIntervalLaw.lean](NHBandPoisson/BoxIntervalLaw.lean) verifies the law
  of the principal intervals used in gap elimination.

  [OpenGapCompression.lean](NHBandPoisson/OpenGapCompression.lean) proves
  that eliminating gaps preserves the retained path support and identifies
  the compressed inverse. [OpenGapDiagonalMoment.lean](NHBandPoisson/OpenGapDiagonalMoment.lean)
  averages the retained Gaussian diagonal inverses. [OpenGapBondMoment.lean](NHBandPoisson/OpenGapBondMoment.lean)
  bounds each effective forward bond using the independent internal interval
  and joining bonds.
  [OpenEndpointSpatialDecay.lean](NHBandPoisson/OpenEndpointSpatialDecay.lean)
  proves the large-width spatial decay at all endpoint distances on an open
  chain. The three-halves Frobenius moment is bounded by a constant times
  `W^8 exp(-d/(64W))` for endpoint distance `d`.
  [OpenSpatialDecay.lean](NHBandPoisson/OpenSpatialDecay.lean) extends this
  to every pair on an open chain, with prefactor `W^14`.
  [RingSpatialDecay.lean](NHBandPoisson/RingSpatialDecay.lean) gives the
  periodic estimate with cyclic block distance and prefactor `W^17`.
  These are the large-width claims (3.6) and (3.7) of Proposition 3.3.
  [LeastSingularTail.lean](NHBandPoisson/LeastSingularTail.lean) proves the
  least singular value bound (3.12) for both geometries.
  [OpenBondEventBlockLog.lean](NHBandPoisson/OpenBondEventBlockLog.lean)
  bounds the log of the Frobenius norm of a Green block between distinct
  blocks, on any event determined by the sizes of the undirected bonds.
  [OpenSmallBondNegativeLog.lean](NHBandPoisson/OpenSmallBondNegativeLog.lean)
  selects a small bond and makes the mean log of the endpoint resolvent
  block uniformly negative. Continuity and compactness in
  [OpenGapUniformContraction.lean](NHBandPoisson/OpenGapUniformContraction.lean)
  give a common fractional power on a compact set of spectral parameters.
  [UniformBlockSpatialDecay.lean](NHBandPoisson/UniformBlockSpatialDecay.lean)
  combines fixed-width and large-width decay and proves the open and
  periodic block estimates at a common positive exponent for all widths.
  [SiteMinorSpatialDecay.lean](NHBandPoisson/SiteMinorSpatialDecay.lean)
  proves the single-site minor estimates of Proposition 3.3. It treats the
  shortened block by a uniform inverse-moment bound and keeps the decay
  of the exterior through a Schur complement.
  [PinnedResolventRatioDecay.lean](NHBandPoisson/PinnedResolventRatioDecay.lean)
  proves both ratios in (3.8) at the scalar-site distance scale for
  open and periodic boxes. Together these results verify Proposition 3.3.
  [BoxIntervalGreenLocality.lean](NHBandPoisson/BoxIntervalGreenLocality.lean)
  proves the diagonal comparison (3.15) for the coupled principal
  interval. [BoxIntervalMinorLocality.lean](NHBandPoisson/BoxIntervalMinorLocality.lean)
  gives a fractional comparison after removing a site in the interval.
  [PinnedIntervalCandidateLocality.lean](NHBandPoisson/PinnedIntervalCandidateLocality.lean)
  uses it to compare the pinned right vectors, and
  [IntervalGaussianRow.lean](NHBandPoisson/IntervalGaussianRow.lean)
  verifies the Lipschitz bound for two conditioned rows sampled with
  common Gaussian noise.
  [GaussianPinnedLeftInterval.lean](NHBandPoisson/GaussianPinnedLeftInterval.lean)
  proves the fractional comparison of conditioned left vectors on open
  and periodic boxes, with exponential decay in the pin's distance from
  the ends of the interval.
  [GaussianPinnedBoxMeasure.lean](NHBandPoisson/GaussianPinnedBoxMeasure.lean)
  identifies the exact marked density of the coupled Gaussian sample.
  [PinnedSpectralWeight.lean](NHBandPoisson/PinnedSpectralWeight.lean)
  proves the reciprocal spectral mark identity from the pinned outer
  product at simple eigenvalues with invertible principal minors.
  [OpenBoxCoprime.lean](NHBandPoisson/OpenBoxCoprime.lean)
  proves almost sure disjointness of the open spectrum and each of
  its one-site principal-minor spectra.
  [GaussianPinnedTraceWeight.lean](NHBandPoisson/GaussianPinnedTraceWeight.lean)
  identifies the inverse-power marked density with the expectation
  of the normalized trace weight for almost every spectral parameter.
  [PinnedOuterProductMoments.lean](NHBandPoisson/PinnedOuterProductMoments.lean)
  and [PinnedTraceCoordinateMoments.lean](NHBandPoisson/PinnedTraceCoordinateMoments.lean)
  control the Frobenius and trace differences by the fractional
  moments of the coupled vectors.
  [BoxIntervalPinnedWeightLocality.lean](NHBandPoisson/BoxIntervalPinnedWeightLocality.lean)
  proves comparison (3.14) at interior pins of shared principal
  intervals, for both powers and both geometries.
  [BoxUnmarkedSpectralDensity.lean](NHBandPoisson/BoxUnmarkedSpectralDensity.lean)
  cancels the total spectral mark to recover the unweighted mean
  eigenvalue count.
  [BulkMeanDensityLimit.lean](NHBandPoisson/BulkMeanDensityLimit.lean)
  proves Lemma 4.3. For each width the finite ring densities converge
  uniformly on bulk disks to a continuous limit. The estimate uses
  `C W^636 exp(-c ℓ / W)` for `ℓ` blocks and `ℓ ≥ 6`.

- [SpectralDiskCount.lean](NHBandPoisson/SpectralDiskCount.lean)
  recovers the number of eigenvalues in a disk from the boundary integral
  of the resolvent trace.
  [OpenCutDiskComparison.lean](NHBandPoisson/OpenCutDiskComparison.lean)
  and [RingCutDiskComparison.lean](NHBandPoisson/RingCutDiskComparison.lean)
  prove the comparison in Lemma 4.4 for a single cut of an open path or
  the periodic seam. The error is bounded by the expected collar counts
  plus an explicit exponentially decaying term.

  [PartitionDiskRate.lean](NHBandPoisson/PartitionDiskRate.lean)
  extends the disk comparison to arbitrary ordered partitions. With a
  collar of order `W log N` blocks, the trace error is bounded by any
  prescribed inverse power of the total number of sites.
  [PathPartitionIntervals.lean](NHBandPoisson/PathPartitionIntervals.lean)
  identifies the split count with the sum over its principal paths,
  whose coupled matrices have the joint product law.
  [PartitionRectangleRate.lean](NHBandPoisson/PartitionRectangleRate.lean)
  proves the finite comparison for rectangles of any orientation by
  integrating the resolvent trace around the four sides.
  [PartitionPrincipalComparison.lean](NHBandPoisson/PartitionPrincipalComparison.lean)
  gives the collar error as the sum of counts in the two principal
  submatrices on the same collar union. The proof constructs the
  decoupled matrix on the original coordinates, verifies independence
  of its boxes, and identifies how each collar splits across its cut.

- [RingDensityLocalVariation.lean](NHBandPoisson/RingDensityLocalVariation.lean)
  proves Lemma 4.2 for the one-point density of the periodic box. The
  proof identifies that density with its Kac–Rice mixture and bounds
  the local variation by the mean density on the surrounding disk.
  [LemmaFourTwo.lean](NHBandPoisson/LemmaFourTwo.lean) proves the
  periodic marked ordered-pair bound. It gives a measurable
  representative satisfying both comparisons in (4.1) at every
  center for almost every spectral gap.

- [RingPointwiseInverseOverlap.lean](NHBandPoisson/RingPointwiseInverseOverlap.lean)
  proves Lemma 4.5 on each normalized periodic Gaussian fiber. The
  conditional mean at fixed right block masses is at most four in the
  bulk and equals one at the origin.
  [LemmaFourFive.lean](NHBandPoisson/LemmaFourFive.lean) identifies
  the mean with the actual inverse-overlap marked eigenpair intensity
  against arbitrary measurable bulk tests.
  [PairGaussianTranslation.lean](NHBandPoisson/PairGaussianTranslation.lean)
  proves the common translation of two constrained eigenvalues with
  Gaussian cost at most six times the scalar matrix size.

[FixedWidthBulkDensity.lean](NHBandPoisson/FixedWidthBulkDensity.lean)
proves a strictly positive bulk lower bound at each fixed width,
uniformly over periodic boxes of at least four blocks and in the
infinite-length limit. The width-uniform lower bound follows from
the reference-ring radial tail condition in
[BulkDensityFromRadialTail.lean](NHBandPoisson/BulkDensityFromRadialTail.lean).
That condition asks for a positive limiting fraction of eigenvalues
outside a fixed bulk circle in rings of `W²` blocks.
[RingVarianceProfile.lean](NHBandPoisson/RingVarianceProfile.lean)
identifies these rings with a doubly stochastic Gaussian variance
profile whose maximum variance tends to zero.

The [circular-law extension](circular-law/README.md) proves the radial
tail and discharges the width-uniform lower bound. It uses the
checked Gaussian potential and permanent estimates from the existing
`PeriodicBands` and `EllipticLaw` projects.

[OpenDensityLocalVariation.lean](NHBandPoisson/OpenDensityLocalVariation.lean)
proves the same one-point estimate on the ordinary open path. The
projective change of variables works with independent Gaussian
diagonals and the actual open off-diagonal law, and the regressed
one-point density is a holomorphic Gaussian mixture.
[PoissonBoxScale.lean](NHBandPoisson/PoissonBoxScale.lean) and
[LengthControlledPartition.lean](NHBandPoisson/LengthControlledPartition.lean)
verify the rounded box lengths and comparable leaf sizes.

[ResolventRowPencil.lean](NHBandPoisson/ResolventRowPencil.lean)
expresses the row-resolvent quotient and its preimages by polynomial
determinants. [GaussianPencilRegression.lean](NHBandPoisson/GaussianPencilRegression.lean)
computes the conditional Gaussian row of that pencil.
[GaussianAffineRootWeight.lean](NHBandPoisson/GaussianAffineRootWeight.lean)
proves the exact dependence of the conditional Kac–Rice root weight on
the scaled mean, and [PencilDensityComparison.lean](NHBandPoisson/PencilDensityComparison.lean)
checks the Gaussian gate comparison. The change of variables from a
scalar coefficient to simple roots is proved in
[AffineHolomorphicRootArea.lean](NHBandPoisson/AffineHolomorphicRootArea.lean).
[GaussianAffineRootCount.lean](NHBandPoisson/GaussianAffineRootCount.lean)
proves Kac–Rice for the expected simple-root count.
[GaussianPencilDisintegration.lean](NHBandPoisson/GaussianPencilDisintegration.lean)
conditions both independent Gaussian rows on their frozen actions.
[BandMatrixPencil.lean](NHBandPoisson/BandMatrixPencil.lean) identifies the
sampled determinant with the row-resolvent polynomial.
[BandPencilRootComparison.lean](NHBandPoisson/BandPencilRootComparison.lean)
proves the comparison for simple roots on the set where the selected
regressed coefficient is nonzero.
[MeromorphicCompanionCount.lean](NHBandPoisson/MeromorphicCompanionCount.lean)
checks the Jensen bound for preimages near the marked root.

[BandPencilPreimages.lean](NHBandPoisson/BandPencilPreimages.lean)
checks the absence of pole cancellation for the resampled row and
identifies the counted roots with regular preimages.
[NormalizedMeromorphicCompanion.lean](NHBandPoisson/NormalizedMeromorphicCompanion.lean)
applies Jensen to the normalized quotient and counts distinct preimages.
[CompanionPoleIntegral.lean](NHBandPoisson/CompanionPoleIntegral.lean)
controls the logarithmic pole term on disks.
[PencilGaussianLogMoments.lean](NHBandPoisson/PencilGaussianLogMoments.lean)
bounds the negative logarithms of the Gaussian factors in the derivative.

[PoissonCollarScale.lean](NHBandPoisson/PoissonCollarScale.lean)
verifies the cut scale and its ratio to the leaf lengths.
[PoissonDensityDiskCounts.lean](NHBandPoisson/PoissonDensityDiskCounts.lean)
expresses expected counts through the finite mean densities.
[UnfoldedDiskCutComparison.lean](NHBandPoisson/UnfoldedDiskCutComparison.lean)
uses a collar density bound to control the microscopic disk count error.
[CoupledDiskLaplace.lean](NHBandPoisson/CoupledDiskLaplace.lean)
turns such errors into a comparison of continuous Laplace tests,
and [ScaledSpectralDiskCount.lean](NHBandPoisson/ScaledSpectralDiskCount.lean)
identifies the cut configuration with the product of its Gaussian path laws.
[PoissonRingDensityRate.lean](NHBandPoisson/PoissonRingDensityRate.lean) proves
the uniform finite-ring density approximation along the theorem's scale.

[BulkDensityUnfoldingModulus.lean](NHBandPoisson/BulkDensityUnfoldingModulus.lean)
uses the reference ring upper bound to obtain continuity on the unfolding scale.
[PoissonUnfoldedRingMeanLimit.lean](NHBandPoisson/PoissonUnfoldedRingMeanLimit.lean)
then proves convergence of the unfolded ring's first moment to planar Lebesgue
intensity, given the bulk lower bound and reference ring upper bound.
[PoissonCutSequence.lean](NHBandPoisson/PoissonCutSequence.lean)
chooses the cut paths and bounds their microscopic count discrepancies and
expected local counts using the open path upper bound.
[UnfoldedLeafLinearized.lean](NHBandPoisson/UnfoldedLeafLinearized.lean) and
[OpenBoxPoissonErrors.lean](NHBandPoisson/OpenBoxPoissonErrors.lean)
identify the first moment of the independent paths and relate the individual
Laplace losses and multiple-hit errors to ordinary disk counts.
[ResolventPencilPositiveMoment.lean](NHBandPoisson/ResolventPencilPositiveMoment.lean)
bounds the fractional derivative moment by the resolvent Frobenius moment.

[PoissonLimitConditional.lean](NHBandPoisson/PoissonLimitConditional.lean)
derives the full statement of Theorem 1.4 from the bulk lower bound, the
uniform upper density bounds in Proposition 5.1, and the ordinary path
multiple-hit estimate in Lemma 5.2.

[OpenPencilLogMoment.lean](NHBandPoisson/OpenPencilLogMoment.lean)
proves that the expected absolute logarithm of the resampled row quotient
derivative is bounded by a bulk-dependent constant times the logarithm
of the path size. It uses fractional moments of the ordinary resolvent
and the physical row residual.

[CompanionDirectionalIntegral.lean](NHBandPoisson/CompanionDirectionalIntegral.lean)
integrates the segment bound for the Jensen term using planar translation
invariance. [BandPencilPoles.lean](NHBandPoisson/BandPencilPoles.lean)
proves that the row quotient has at most simple poles at the eigenvalues.

[CompanionIntegratedCount.lean](NHBandPoisson/CompanionIntegratedCount.lean)
averages Jensen's formula over the disk and controls the pole contribution.
[HolomorphicLogDerivativeMass.lean](NHBandPoisson/HolomorphicLogDerivativeMass.lean)
bounds the integral of the logarithmic derivative of the holomorphic factor
without zeros using its absolute logarithm on a larger disk.

[CompanionAnalyticEstimate.lean](NHBandPoisson/CompanionAnalyticEstimate.lean)
proves the deterministic integrated companion-count bound in (7.2).
The bound uses radial Jensen estimates and the factorization into zeros,
poles, and a zero-free holomorphic remainder.

[OpenPathCompanionEstimate.lean](NHBandPoisson/OpenPathCompanionEstimate.lean)
averages (7.2) for the ordinary Gaussian path and its independently sampled
row, given the upper density bound on the larger bulk disk.
[AffineExceptionalRoots.lean](NHBandPoisson/AffineExceptionalRoots.lean)
identifies the deterministic common roots excluded by a single Gaussian
coordinate chart.

[OpenMarkedCompanionDensity.lean](NHBandPoisson/OpenMarkedCompanionDensity.lean)
compares the marked companion density to the independently resampled pencil
count, including roots shared by all affine pencil coefficients.

[OpenRowMarkRemoval.lean](NHBandPoisson/OpenRowMarkRemoval.lean)
uses Cauchy–Schwarz to bound the expected multiple-hit count by two
marked integrals under the ordinary Gaussian path law.
[CompensatedHilbertSum.lean](NHBandPoisson/CompensatedHilbertSum.lean)
proves the cancellation and operator norm bound used in Appendix E.1.

[OpenCompanionRegionBound.lean](NHBandPoisson/OpenCompanionRegionBound.lean)
integrates the marked resampling comparison on the larger bulk disk.
[OpenMultipleHitCompanion.lean](NHBandPoisson/OpenMultipleHitCompanion.lean)
bounds the marked multiple-hit count by the row companion intensities.
[OpenSpectralInverseMoment.lean](NHBandPoisson/OpenSpectralInverseMoment.lean)
identifies the inverse mark in the counting law with the second inverse
moment of the marked density in Proposition 5.1.
[VectorPolynomialInterpolation.lean](NHBandPoisson/VectorPolynomialInterpolation.lean)
checks the separated-node interpolation bound used in Appendix E.1.
[PhaseArcInterpolation.lean](NHBandPoisson/PhaseArcInterpolation.lean)
proves its integrated form (E.2) on real intervals and short circle arcs.
[PhasePolynomialDilation.lean](NHBandPoisson/PhasePolynomialDilation.lean)
proves the one-coordinate bound under the tilted phase law.
[PhaseTensorMultiplierBound.lean](NHBandPoisson/PhaseTensorMultiplierBound.lean)
proves the dimension-free estimate at dilation one on the tensor
product of the phase spaces.
[PhaseLaurentMultiplier.lean](NHBandPoisson/PhaseLaurentMultiplier.lean)
proves the fourth-moment bound on the independent centered tilted
phase laws, with Fourier exponents in a translate of a bounded cube.
[TiltedCirclePrefixMultiplier.lean](NHBandPoisson/TiltedCirclePrefixMultiplier.lean)
proves Lemma 8.1 for complex tilts by rotating the centered phase
laws. The bound has the explicit exponent `2*d+5` from Appendix E.1.
[GibbsCoordinateContraction.lean](NHBandPoisson/GibbsCoordinateContraction.lean)
checks the quadratic-form and radial-energy estimates for contracting
one coordinate in Appendix E.2.
[GibbsLocalMoments.lean](NHBandPoisson/GibbsLocalMoments.lean)
proves the uniform local exponential moment for coercive banded Gibbs
weights with a prefactor of bounded degree along coordinate contractions.
[JointEigenlineJacobianBlocks.lean](NHBandPoisson/JointEigenlineJacobianBlocks.lean)
checks the product of the diagonal Jacobian factors for the joint
eigenline constraints in orthonormal frames.
[JointOpenConstraintRank.lean](NHBandPoisson/JointOpenConstraintRank.lean)
proves that the aligned supported constraint has complex rank
`2*m-1` for positive left and right block mass profiles.
[JointEigenlineChartDerivative.lean](NHBandPoisson/JointEigenlineChartDerivative.lean)
differentiates the two local constraints and verifies their real
Jacobian in orthonormal tangent frames.
[JointPhasePhysicalPotential.lean](NHBandPoisson/JointPhasePhysicalPotential.lean)
proves the cancellation of the left mass ratio, splits the resulting
quadratic and radial terms, and checks coercivity under the regular
right-profile bounds.
[JointPhaseGramBounds.lean](NHBandPoisson/JointPhaseGramBounds.lean)
checks the bandwidth-two Gram representation, coercivity, and uniform
row bound in interleaved phase coordinates.
[JointPhaseGibbsMoments.lean](NHBandPoisson/JointPhaseGibbsMoments.lean)
applies the local exponential moment estimate to this Gram matrix given
the bounded-degree determinant prefactor.
[JointPathRankOneAmplitude.lean](NHBandPoisson/JointPathRankOneAmplitude.lean)
factors the normalized bond directions into rank-one matrices and
checks both homogeneous constraints.
[RankOneDetMultiAffine.lean](NHBandPoisson/RankOneDetMultiAffine.lean)
proves that independent rank-one coefficients enter a determinant
multiaffinely.
[JointPhaseDetGibbs.lean](NHBandPoisson/JointPhaseDetGibbs.lean)
verifies the degree-twelve contraction bound for the fourth determinant
moment of the explicit projected Gaussian. This supplies the determinant
weight in the uniform local exponential moment estimate for the aligned
phase model.
[JointPhaseConditionalOverlap.lean](NHBandPoisson/JointPhaseConditionalOverlap.lean)
proves the uniform second moment of the overlap for the explicit aligned
Gibbs density. The proof verifies the Gaussian rotations, the degree-two
relative-phase polynomial, the potential tilts, and the integration over
all amplitudes and angles. The disintegration of the marked eigenpair
law into this density remains to be proved.

[JointConstraintChartSmooth.lean](NHBandPoisson/JointConstraintChartSmooth.lean)
verifies a smooth coordinate solution of the simultaneous left and right
eigenline constraints on a path. It uses the diagonal and forward edges
between consecutive sites as fixed pivots and solves for their entries.
[KernelSphereFirstCoordinate.lean](NHBandPoisson/KernelSphereFirstCoordinate.lean)
proves the exact complex disk density of the first sphere coordinate
used in Appendix E.3.
[OpenMarkedConditionalMassLaw.lean](NHBandPoisson/OpenMarkedConditionalMassLaw.lean)
proves Lemma 8.2 for the marked open-path intensity. It identifies the
conditional relative-angle law given both block-mass profiles and bounds
the second moment of the overlap on regular right profiles at almost
every bulk spectral point. The overlap uses the same-block mass sum in
the denominator, as in the paper.
[OpenRightInvariantJacobian.lean](NHBandPoisson/OpenRightInvariantJacobian.lean)
identifies the ordinary open-path eigenpair Jacobian with the full Gaussian
regression and its block-rotation invariant expression.
[OpenRightActionEnergy.lean](NHBandPoisson/OpenRightActionEnergy.lean)
verifies the unadjusted path energy in the full Gaussian action factor.
[OpenRightProfileLaw.lean](NHBandPoisson/OpenRightProfileLaw.lean)
proves the exact unmarked right log-mass intensity on an ordinary path.
[OpenRightIncrementLaw.lean](NHBandPoisson/OpenRightIncrementLaw.lean)
expresses the same intensity in successive log-mass increments and
transfers a comparison weight's exponential tail to it.
[OpenRightReferenceSlopes.lean](NHBandPoisson/OpenRightReferenceSlopes.lean)
bounds the slopes of each comparison term when the spectral row is in
any block.
[OpenRightSpectralColumn.lean](NHBandPoisson/OpenRightSpectralColumn.lean)
represents its Jacobian in the path-edge basis with a separate spectral
column.
[OpenRightCofactorComparison.lean](NHBandPoisson/OpenRightCofactorComparison.lean)
bounds the exact right-profile prefactor above by the comparison
cofactor sum times the block count.
[OpenRightCofactorLower.lean](NHBandPoisson/OpenRightCofactorLower.lean)
checks the reverse bound up to the factor `8W` through an affine
Gaussian row expansion.
[OpenRightComparisonProfile.lean](NHBandPoisson/OpenRightComparisonProfile.lean)
identifies the cofactor sum with a positive reference expansion that
has a width-independent logarithmic slope bound.
[OpenRightIrregularTail.lean](NHBandPoisson/OpenRightIrregularTail.lean)
proves an exponentially small relative irregular-profile tail for the
actual unmarked intensity.
[OpenShortPathIrregularBound.lean](NHBandPoisson/OpenShortPathIrregularBound.lean)
absorbs the inverse-mark dimension factors for paths of up to `W^144`
blocks and bounds the irregular part of the second inverse-mark density.
[JointSupportedEigenpairChart.lean](NHBandPoisson/JointSupportedEigenpairChart.lean)
checks that the joint chart stays in the matrix support and recovers the
matrix from its left and right lines, eigenvalue, and free entries.
[JointSquareChart.lean](NHBandPoisson/JointSquareChart.lean)
matches the number of those coordinates with the supported matrix
entries and verifies differentiability of the square chart.
[OpenJointGaussianArea.lean](NHBandPoisson/OpenJointGaussianArea.lean)
proves the joint chart integral for each labeled eigenvalue under the
actual ordinary-open Gaussian matrix law. Each measurable branch
recovers both pinned lines using the shifted adjugate, and the branches
cover almost every sample at their labeled eigenvalues.
[JointSplitResidualJacobian.lean](NHBandPoisson/JointSplitResidualJacobian.lean)
expresses the complex chart Jacobian as the ratio of the affine
eigenpair residual determinant to the pivot constraint determinant.
[JointAffineJacobianSpectral.lean](NHBandPoisson/JointAffineJacobianSpectral.lean)
identifies the numerator as the product of the modulus of the linear
characteristic coefficient and the modulus of the pinned principal minor.
[JointSquareSpectralJacobian.lean](NHBandPoisson/JointSquareSpectralJacobian.lean)
substitutes that numerator and the pivot divisor into the real Gaussian
area integral.
[JointFullConstraintGram.lean](NHBandPoisson/JointFullConstraintGram.lean)
verifies the Gram determinant after the redundant equation is removed.
[ComplexKernelGaussian.lean](NHBandPoisson/ComplexKernelGaussian.lean)
identifies a quadratic Gaussian integral in free kernel coordinates
with the ambient Gaussian projected to their image.
[JointSquareUnlabelled.lean](NHBandPoisson/JointSquareUnlabelled.lean)
sums the labeled Gaussian charts into one affine joint integral.
[JointAffineGaussianFibre.lean](NHBandPoisson/JointAffineGaussianFibre.lean)
integrates the Gaussian density at each pair of pinned lines, leaving the
normalized constraint volume and an ambient Gaussian projection.
[JointProjectiveSpectralWeight.lean](NHBandPoisson/JointProjectiveSpectralWeight.lean)
separates the augmented determinant, the projective coordinate densities,
and the squared left-right overlap in the joint spectral weight.
[JointConstraintRotation.lean](NHBandPoisson/JointConstraintRotation.lean)
proves invariance of the normalized constraint volume under independent
unitary rotations of the input and output blocks.
[JointBlockRotationFrames.lean](NHBandPoisson/JointBlockRotationFrames.lean)
constructs frames in which the rotated spectral shift uses the
two-coordinate corner determined by each relative angle.
[JointProjectiveReference.lean](NHBandPoisson/JointProjectiveReference.lean)
derives the isotropic Gaussian measure in the finite-dimensional
projective chart.
[JointProjectiveGaussianFibre.lean](NHBandPoisson/JointProjectiveGaussianFibre.lean)
uses that chart weight to separate the pinned lengths from the
fixed-line spectral integral.
[JointProjectiveMark.lean](NHBandPoisson/JointProjectiveMark.lean)
identifies the spectral mark with the supported product of line
masses divided by the squared overlap and the variance factor.
[JointPhaseAlignedProjection.lean](NHBandPoisson/JointPhaseAlignedProjection.lean)
splits the aligned kernel projection into the path-bond amplitude
projection and the local mixed row and column Gaussian regressions.
[OpenJointAlignedDensity.lean](NHBandPoisson/OpenJointAlignedDensity.lean)
identifies the actual open Gaussian determinant fibre with the aligned
bond-amplitude integral at the relative angles of the two lines.
[JointPhaseGibbsMeasure.lean](NHBandPoisson/JointPhaseGibbsMeasure.lean)
combines the relative-angle density and the Gaussian energy into the
interleaved Gibbs weight up to an explicit profile-dependent factor.
[JointPhaseGaussianProfileLaw.lean](NHBandPoisson/JointPhaseGaussianProfileLaw.lean)
proves the one-block product law for the two Gaussian masses and their
relative angle.
[KernelSphereRelativeAngle.lean](NHBandPoisson/KernelSphereRelativeAngle.lean)
checks the exact disk law of the inner product of two independent
Gaussian block directions.
[GaussianBlockPolarLaw.lean](NHBandPoisson/GaussianBlockPolarLaw.lean)
proves independence of the Gaussian block direction and squared mass.
[BoxInverseMarkJointIntegral.lean](NHBandPoisson/BoxInverseMarkJointIntegral.lean)
relates the second inverse mark to unweighted eigenpair integration
for arbitrary matrix-dependent tests. An irregular-profile contribution
costs at most the corresponding ordinary intensity times \(3W\ell\).
[PathScoreRegularityTail.lean](NHBandPoisson/PathScoreRegularityTail.lean)
proves an exponential irregularity estimate under a comparison Gibbs
law for the open-path profile increments with bounded log slopes.

[PinnedWeightCoreAggregation.lean](NHBandPoisson/PinnedWeightCoreAggregation.lean)
sums short-path estimates over padded intervals in a long path. On a ring,
block rotation symmetry makes it sufficient to control a single group of
blocks from the middle of an open interval.
[PinnedWeightLogarithmicPadding.lean](NHBandPoisson/PinnedWeightLogarithmicPadding.lean)
checks that distance of order (Wlog(2W)) from both cuts bounds the
comparison error uniformly in (W).

[OpenMultipleHitsFromMarkedBounds.lean](NHBandPoisson/OpenMultipleHitsFromMarkedBounds.lean)
uses the two marked bounds to prove the disk multiple-hit estimate.
[OpenMarkedPairLocalAverage.lean](NHBandPoisson/OpenMarkedPairLocalAverage.lean)
shows how the marked two-point local average estimate controls the
companion intensity on the microscopic disk.
[TwoActionRowChart.lean](NHBandPoisson/TwoActionRowChart.lean)
solves both prescribed row actions in a two-pivot chart and verifies
uniqueness with the other row entries fixed.
[PinnedSecondMomentBoundedWidths.lean](NHBandPoisson/PinnedSecondMomentBoundedWidths.lean)
bounds the second inverse-mark moment per row independently of the
length of the box, with polynomial dependence on the bandwidth.

[PoissonFromPairAndInverseMoments.lean](NHBandPoisson/PoissonFromPairAndInverseMoments.lean)
proves the Poisson limit from the bulk lower bound and the second
inverse-mark moments for the ordinary path and reference ring. The
circular-law extension applies this theorem with the proved bulk lower
bound.
[FiniteDensityFromInverseMoment.lean](NHBandPoisson/FiniteDensityFromInverseMoment.lean)
derives the pointwise density upper bounds from the second inverse-mark
moments using Cauchy–Schwarz and continuity.
[OpenMultipleHitsFromPairAndMoment.lean](NHBandPoisson/OpenMultipleHitsFromPairAndMoment.lean)
derives the ordinary path disk estimate from the marked pair local
average estimate and the open second inverse-mark moment.
[BandPairConstraintChart.lean](NHBandPoisson/BandPairConstraintChart.lean)
recovers a supported matrix from the two eigenlines, their eigenvalues,
and the entries outside the two pivots in each row.
[BandPairBranchArea.lean](NHBandPoisson/BandPairBranchArea.lean)
proves the Gaussian change of variables over the labelled pair charts
for either band support.
[OpenMarkedPairDensityLocalAverage.lean](NHBandPoisson/OpenMarkedPairDensityLocalAverage.lean)
specializes the marked two-point local average bound to ordinary paths
for the Poisson proof.
[OpenMarkedPairVariationReal.lean](NHBandPoisson/OpenMarkedPairVariationReal.lean)
specializes the difference bound at the same scale. Its density is
finite at every center for almost every fixed gap.
[BoxSecondInverseMarkBoundedWidths.lean](NHBandPoisson/BoxSecondInverseMarkBoundedWidths.lean)
proves a second inverse-mark bound uniform in the path or ring length
for every bounded range of widths.

[OpenJointMarkedFibre.lean](NHBandPoisson/OpenJointMarkedFibre.lean)
expresses the two marked fixed-line integrals using the same profile
factor and an explicit density of relative angles. The angle comparison
in [OpenJointRegularReferenceBound.lean](NHBandPoisson/OpenJointRegularReferenceBound.lean)
bounds the inverse-mark contribution at regular profiles.
[OpenJointRealizedLineTest.lean](NHBandPoisson/OpenJointRealizedLineTest.lean)
checks that the chart regularity indicator agrees with the adjugate
profile at each labeled eigenvalue. [OpenRegularSecondMoment.lean](NHBandPoisson/OpenRegularSecondMoment.lean)
transfers the comparison to the normalized second inverse-mark density.
[OpenShortPathSecondMoment.lean](NHBandPoisson/OpenShortPathSecondMoment.lean)
adds the irregular contribution and closes the short-path estimate.
[PinnedWeightShortBoxReduction.lean](NHBandPoisson/PinnedWeightShortBoxReduction.lean)
then proves both width-uniform moments in Proposition 5.1 by padding
and summing the pinned-weight estimates. These moments give the density
upper bounds and the disk multiple-hit estimate used in Theorem 1.4.

[SingleCutDiskLimit.lean](NHBandPoisson/SingleCutDiskLimit.lean) proves the
expected count comparison for microscopic disks in Proposition 5.3.
[RotatedRectangleCountLimit.lean](NHBandPoisson/RotatedRectangleCountLimit.lean)
proves the corresponding comparison for microscopic rectangles of
bounded perimeter, including varying orientations.
[OpenChainPoissonLimit.lean](NHBandPoisson/OpenChainPoissonLimit.lean) transfers
the uniform Laplace limit and convergence in law through the coupling
that deletes the two wraparound blocks of the periodic ensemble.

The diagonal Kac–Rice chart in
[PointwiseSpectralDisintegration.lean](NHBandPoisson/PointwiseSpectralDisintegration.lean)
gives a probability law for the full matrix at every prescribed complex
eigenvalue, for both the ring and the open chain. Its normalizing constant
is the finite-volume mean density. The kernel disintegrates the spectral
intensity against arbitrary measurable matrix marks.
[PointwiseSpectralSupport.lean](NHBandPoisson/PointwiseSpectralSupport.lean)
shows that the prescribed eigenvalue is simple almost surely at each
spectral parameter.
[PointwiseJointEigenpairIntensity.lean](NHBandPoisson/PointwiseJointEigenpairIntensity.lean)
extends the law to the matrix and both projective eigenlines at every
prescribed eigenvalue. The matrix has simple spectrum and nonvanishing
principal cofactors at the prescribed root almost surely on each slice.
[PointwiseSpectralKernelUniqueness.lean](NHBandPoisson/PointwiseSpectralKernelUniqueness.lean)
identifies the matrix law almost everywhere with the normalized
row-pinning kernel, so the projector-weighted relation with the
row-averaged measure holds for this version of the law as well.
[PointwiseSpectralKernelCanonical.lean](NHBandPoisson/PointwiseSpectralKernelCanonical.lean)
proves that the full conditional matrix law is independent of the pin
site at every spectral parameter.
[PointwiseRowAveraging.lean](NHBandPoisson/PointwiseRowAveraging.lean)
proves Lemma 3.1 for arbitrary nonnegative measurable joint marks of the
matrix and both eigenlines, at every spectral parameter. The Gaussian
row average agrees with the full conditional law weighted by the
spectral projector mark. Inverse weighting recovers the same matrix
kernel at every point.
[PointwiseRightEigenlineMarginal.lean](NHBandPoisson/PointwiseRightEigenlineMarginal.lean)
and [PointwiseLeftEigenlineMarginal.lean](NHBandPoisson/PointwiseLeftEigenlineMarginal.lean)
identify both marginals with the pointwise eigenline kernels of
Definition 2.1. This identifies the joint law's marginals with the
kernels used by the localization theorems at every spectral parameter.
[PoissonWindowCountLimit.lean](NHBandPoisson/PoissonWindowCountLimit.lean)
derives convergence of jointly prescribed unfolded eigenvalue counts
in every finite family of compact windows with area-zero boundaries.
The conclusions apply at moving bulk centers for the periodic matrix
and ordinary open chain. The circular-law extension verifies both
conclusions unconditionally.
[PlanarPoissonIndependentWindowCounts.lean](NHBandPoisson/PlanarPoissonIndependentWindowCounts.lean)
computes those limiting probabilities as products of Poisson masses
with parameters equal to window areas when the pairwise intersections
have zero area. The proof extends the compactly supported Laplace
formula to step tests and determines the joint law on a compact cube.
[PoissonUniformWindowCountVariation.lean](NHBandPoisson/PoissonUniformWindowCountVariation.lean)
strengthens the joint count limit to total variation convergence.
The convergence is uniform both over bulk centers and over all events
in the count-vector space, for the ring and the ordinary open chain.
[PoissonUnfoldedRingWindowMean.lean](NHBandPoisson/PoissonUnfoldedRingWindowMean.lean)
proves that the periodic unfolded mean count approaches planar area
uniformly over bulk centers and Borel subsets of any fixed bounded
observation region.
[PoissonUnfoldedOpenWindowMean.lean](NHBandPoisson/PoissonUnfoldedOpenWindowMean.lean)
gives the corresponding exact density formula and uniform area upper
bound for the open chain with the periodic unfolding scale.
[PoissonBorelWindowCountApplication.lean](NHBandPoisson/PoissonBorelWindowCountApplication.lean)
uses these first-moment bounds to extend uniform total variation
convergence to arbitrary bounded Borel windows, including overlapping
windows and windows with positive-area boundaries. The limiting law
is the joint count law of the constructed unit-intensity Poisson
process. The circular-law extension checks this for both ensembles.
[PlanarPoissonBorelWindowCounts.lean](NHBandPoisson/PlanarPoissonBorelWindowCounts.lean)
identifies this limit explicitly. Windows that meet only in area-zero
sets have independent Poisson counts. For overlapping windows the
law is the sum of independent Poisson counts over disjoint regions of
fixed window membership, with rates equal to the areas of those regions.
[FiniteRingOpenDensityComparison.lean](NHBandPoisson/FiniteRingOpenDensityComparison.lean)
shows that the finite open and periodic mean densities agree
asymptotically throughout the bulk under the single-cut bandwidth
condition of Proposition 5.3. Thus the open density approaches the
same infinite-volume limit.
[PoissonUnfoldedOpenWindowMeanLimit.lean](NHBandPoisson/PoissonUnfoldedOpenWindowMeanLimit.lean)
gives uniform convergence of the open unfolded mean count to planar
area over bulk centers and measurable subsets of fixed bounded
observation regions. The unfolding uses the periodic limiting density.
The same density comparison gives an eventual error bound proportional
to `W log(N) / L` for one seam, where `L` is the number of blocks
and `N = W L`.
[SingleCutWindowTotalVariation.lean](NHBandPoisson/SingleCutWindowTotalVariation.lean)
compares the coupled ring and open chain under the single-seam
bandwidth of Proposition 5.3. Their counts agree simultaneously
with probability tending to one in each finite family of bounded
Borel windows. Their count laws are close in total variation,
uniformly over the bulk centers.
[UniformRadialTail.lean](NHBandPoisson/UniformRadialTail.lean)
gives the explicit count-below-`k` probabilities for disks, uniformly
over bulk centers and all nonnegative radii. For `k = 1`, the limiting
tail of the nearest unfolded eigenvalue distance is `exp(-π r²)`.
The unfolded first moments for both ensembles already converge at
the single-cut scale `W² log(N) / N → 0`. The circular-law extension
checks both first-moment conclusions with the periodic unfolding.
[IndependentCountVectorPoissonError.lean](NHBandPoisson/IndependentCountVectorPoissonError.lean)
gives a finite-array total variation estimate for independent count
vectors. Its error is the sum of the multiple-hit probabilities
and the squared one-hit probabilities. The Poisson rates are the
sums of the corresponding one-hit intensities, and their absolute
deviations from a specified target add to the error bound.
[PartitionWindowCountPoissonError.lean](NHBandPoisson/PartitionWindowCountPoissonError.lean)
applies the estimate to the actual Gaussian ordinary paths formed by
the partition cuts.
[PoissonDisjointDiskDirectLimit.lean](NHBandPoisson/PoissonDisjointDiskDirectLimit.lean)
gives a direct proof of the periodic Poisson count limit in finitely
many disjoint disks. It combines the finite-array error, the Gaussian
path moment estimates, and the count comparison for the original
partition coupling. The convergence is uniform in both the bulk
center and the count event. The circular-law extension checks the
conclusion with the periodic limiting density.
[PoissonBorelWindowDirectLimit.lean](NHBandPoisson/PoissonBorelWindowDirectLimit.lean)
extends the direct proof to arbitrary bounded Borel windows. The
area bound transfers the partition coupling from disks to Borel
sets, and both the Gaussian and Poisson counts add over the same
membership regions. The original single-cut comparison transfers
the direct count limit to the ordinary open chain.

[PoissonLaplaceFromCounts.lean](NHBandPoisson/PoissonLaplaceFromCounts.lean)
recovers the full Laplace limit from the direct count proof for
both ensembles. Finite Borel step functions approximate the continuous
tests, and the unfolded first moment bounds the approximation error.
The circular-law extension checks this proof of Theorem 1.4 as well as
the corresponding periodic and open convergence in the vague topology.

[BulkRingDiskPoissonRate.lean](NHBandPoisson/BulkRingDiskPoissonRate.lean)
checks a finite-size total variation bound for periodic counts in
disjoint unfolded disks. Its terms use the collar fraction, a
prescribed inverse power of the matrix size, the Gaussian path moment
bounds, and the unfolded density error. The density error is bounded
using the same short length as the cut paths. The circular-law
extension supplies the positive density lower bound for unfolding.

[BulkRingLaplacePoissonRate.lean](NHBandPoisson/BulkRingLaplacePoissonRate.lean)
checks an explicit finite-size error for the periodic Laplace
functional of a nonnegative compactly supported Lipschitz test.
Disk averaging at radius `1/N` bounds the ring-to-path comparison
for both the Laplace functional and the linearized intensity.

[BulkRingDiskQuarterRootRate.lean](NHBandPoisson/BulkRingDiskQuarterRootRate.lean)
and [BulkRingLaplaceQuarterRootRate.lean](NHBandPoisson/BulkRingLaplaceQuarterRootRate.lean)
derive a single upper bound proportional to the fourth root of
`W log(N)^(3/2) / sqrt(N)` for the two periodic errors. The disk
bound is uniform over every joint count event and the disk positions
in a fixed observation region. The Lipschitz bound retains the
explicit test factor `1 + Lip(f) + ∫ f`.

[SingleCutDiskCountRate.lean](NHBandPoisson/SingleCutDiskCountRate.lean)
and [SingleCutLipschitzLaplaceRate.lean](NHBandPoisson/SingleCutLipschitzLaplaceRate.lean)
give a uniform single-seam error proportional to `W² log(N) / N`.
The count comparison allows overlapping disks, and the Lipschitz
comparison uses the same unfolding for the periodic and open
matrices. [OpenPoissonQuarterRootRate.lean](NHBandPoisson/OpenPoissonQuarterRootRate.lean)
transfers the fourth-root Poisson error to the open chain for both
the disjoint disk counts and the Lipschitz Laplace tests.

[SingleCutWindowBoundaryCountRate.lean](NHBandPoisson/SingleCutWindowBoundaryCountRate.lean)
bounds the single-seam count-vector difference in bounded Borel windows
by the sum of the areas of their radius-`1/N` frontier neighborhoods
and an area-weighted term of order `W² log(N) / N`.
A linear area bound in the neighborhood radius gives the same rate as
for disks. [SingleCutRotatedRectangleRate.lean](NHBandPoisson/SingleCutRotatedRectangleRate.lean)
checks this rate for finite families of possibly overlapping rectangles
of arbitrary orientation in a fixed unfolded observation region.

[PeriodicWindowBoundaryPoissonRate.lean](NHBandPoisson/PeriodicWindowBoundaryPoissonRate.lean)
uses the same frontier-area argument across all the partition cuts.
[BorelWindowBoundaryPoissonRate.lean](NHBandPoisson/BorelWindowBoundaryPoissonRate.lean)
bounds the joint Poisson error in possibly overlapping windows for both
ensembles by the fourth-root bandwidth term plus the total area of
the frontier neighborhoods. The Poisson target uses the independent
counts on the disjoint membership regions. A linear frontier-area
bound gives the fourth-root rate, including joint counts in rotated
rectangles. These rates allow the windows to vary with the matrix size.

[PoissonPathWindowPositionLimit.lean](NHBandPoisson/PoissonPathWindowPositionLimit.lean)
checks total variation convergence for the full unfolded configuration
of the independent short paths produced by cutting the ring. Inside
any fixed bounded Borel window, the target is the finite Poisson law
with planar area as its intensity on the window. The convergence is
uniform over bulk centers and retains the positions of the points.
The proof bounds the probability of multiple hits in each path and
the squared one-hit probabilities, then compares the summed path
intensity with area. The same file checks existence of partitions with
the required length bounds. The circular-law extension supplies the
bulk density lower bound for the cut-path limit.

[UnitPoissonWindowRestriction.lean](NHBandPoisson/UnitPoissonWindowRestriction.lean)
identifies this finite target with the restriction of the very same
unit planar Poisson process used in Theorem 1.4. The underlying
restriction theorem for finite Poisson processes allows any Borel
window and any finite planar intensity.

[CutPathWindowPoissonQuarterRootRate.lean](NHBandPoisson/CutPathWindowPoissonQuarterRootRate.lean)
bounds the cut-path position law error by a constant times the fourth
root of `W log(N)^(3/2) / sqrt(N)`. The bound is simultaneous over all
Borel windows inside a fixed observation disk, even when the window
varies with the system size. The density contribution uses a
square-root bandwidth bound uniform over the admissible path lengths.

[UniformWindowFamilyPoissonRate.lean](NHBandPoisson/UniformWindowFamilyPoissonRate.lean)
gives a joint Poisson bound for the original periodic matrix that is
uniform over the number of Borel windows, their overlaps, and the
count event. The boundary contribution is the area of the union of
the frontier neighborhoods. One count discrepancy already forces
either an eigenvalue in that union or a disk-count discrepancy, so
the coupling does not sum errors over the individual windows.
[SingleCutUniformWindowFamilyRate.lean](NHBandPoisson/SingleCutUniformWindowFamilyRate.lean)
checks the corresponding comparison across the seam and transfers
the uniform Poisson bound to the open matrix.

[PoissonGridCountRate.lean](NHBandPoisson/PoissonGridCountRate.lean)
applies this estimate to square grids of `m × m` open cells in
`[-R,R]²`. The target is independent Poisson counts of mean
`(2R/m)²` per cell. The total variation error is bounded by a
constant times `m/N + (W log(N)^(3/2) / sqrt(N))^(1/4)`,
so resolutions with `m/N → 0` give convergence for the full count
vector even when the count event and the bulk center vary.

[BulkSquareObservablePoissonRate.lean](NHBandPoisson/BulkSquareObservablePoissonRate.lean)
uses the grid count comparison to bound the error for observables of
the actual point locations in a fixed square. An observable takes
values in `[0,1]` and changes by at most `K` times the sum of distances
between matched point locations. Moving each point to its cell
midpoint contributes an error of order `K/m`. The grid count error
contributes `m/N` and the fourth-root bandwidth term. Choosing
`m = ceil(sqrt(N))` gives a bound proportional to `(1+K)` times the
fourth-root term for both the original periodic matrix and the open
chain. The grid boundaries have zero area, so their
point counts vanish almost surely in both ensembles and in the Poisson process.

[BulkBorelWindowObservableRate.lean](NHBandPoisson/BulkBorelWindowObservableRate.lean)
allows any Borel window inside a fixed observation square. The
fourth-root bound for location-sensitive observables gains one
additional term, the area of the radius-`1/N` neighborhood of the
window frontier. A linear area bound in the neighborhood radius
absorbs this term into the fourth-root error. The result applies
to both ensembles and allows the observation window to vary.

[BulkBorelWindowObservableLimit.lean](NHBandPoisson/BulkBorelWindowObservableLimit.lean)
checks convergence for location-sensitive observables in every fixed
bounded Borel window, including windows with positive-area frontiers.
Finite unions of open rectangles approximate the window in area.
Changing the observation window costs at most the expected number
of matrix eigenvalues in its symmetric difference, and at most
the area of that difference for the Poisson law. The convergence
is uniform over bulk centers and observables with a fixed
displacement bound.

[BorelWindowPointProcessLimit.lean](NHBandPoisson/BorelWindowPointProcessLimit.lean)
checks weak convergence in the vague topology of the full process
restricted to any fixed bounded Borel window in both ensembles.
The count proof gives the Laplace limit for bounded measurable
tests with bounded support. Applying it to an indicator times a
continuous test identifies the target as the unit planar Poisson
process restricted to the window, including windows with
positive-area frontiers.

[WindowImagePointProcessLimit.lean](NHBandPoisson/WindowImagePointProcessLimit.lean)
checks the weak limit after selecting a finite family of bounded
Borel windows and applying a measurable map to the locations in
each window. Membership in several windows contributes a point
to each applicable image. [UnitPoissonWindowImages.lean](NHBandPoisson/UnitPoissonWindowImages.lean)
identifies the limit with the same transformation of the original
unit planar Poisson sample. For disjoint source windows, the
superposed image is Poisson with intensity equal to the sum of
the transported area measures.

[GrowingCutPathWindowPoissonRate.lean](NHBandPoisson/GrowingCutPathWindowPoissonRate.lean)
makes the observation radius explicit. For the independent cut
paths, the total variation error for the full configuration in
a Borel window inside radius `R` is bounded by a constant times
`(1+R)^(5/2) * (W log(N)^(3/2) / sqrt(N))^(1/4)` when that scale is
sufficiently small. The bound retains point locations.
[GrowingWindowFamilyPoissonRate.lean](NHBandPoisson/GrowingWindowFamilyPoissonRate.lean)
and [SingleCutGrowingWindowFamilyRate.lean](NHBandPoisson/SingleCutGrowingWindowFamilyRate.lean)
give the joint count error for the original periodic and open
ensembles. They use the same radius scale at `R+1` and the area of
the union of the radius-`1/N` frontier neighborhoods. Both the
number and the shapes of the windows may vary with matrix size.

[GrowingBorelWindowObservableRate.lean](NHBandPoisson/GrowingBorelWindowObservableRate.lean)
bounds the difference in expectations of a location observable
taking values in `[0,1]` on the original configuration and the
Poisson restriction. If the window is contained in the square
`(-R,R)^2`, the error is a constant times its frontier-neighborhood
area plus `(1+K)` times the observation scale at `2R+1`, where `K`
bounds the observable's sensitivity to the sum of matched point
displacements. For the entire square the frontier error is
absorbed into the observation scale. The limit criterion allows
the window, observable and bulk center to vary with size.

[GrowingWindowPoissonMatchingRate.lean](NHBandPoisson/GrowingWindowPoissonMatchingRate.lean)
constructs a joint law of the matrix and the Poisson restriction
with their exact marginal laws. With high probability the unfolded
eigenvalues and the Poisson points in the window admit a bijection
that moves each point by at most `4R/m`. Here `m` is the number of
grid cells per side. The failure probability is bounded by a constant
times the window's frontier-neighborhood area, the grid term
`(1+R)m/N`, and the observation scale at `2R+1`.
[BorelWindowPoissonMatchingLimit.lean](NHBandPoisson/BorelWindowPoissonMatchingLimit.lean)
gives the qualitative matching limit in every fixed bounded Borel
window, including windows with positive-area frontiers. Both
results hold for the periodic and ordinary open ensembles.

[FullPlanarPoissonMatchingLimit.lean](NHBandPoisson/FullPlanarPoissonMatchingLimit.lean)
preserves the entire unit planar Poisson sample as a marginal of
the matching coupling. [PoissonAlmostSureMatching.lean](NHBandPoisson/PoissonAlmostSureMatching.lean)
selects a subsequence and puts its matrices on one probability
space with that same sample. For all sufficiently large subsequence
indices `j`, almost surely the two configurations in the disk of
radius `j+1` have a bijection with every displacement at most
`2^(-j)`. [PoissonAlmostSureVagueLimit.lean](NHBandPoisson/PoissonAlmostSureVagueLimit.lean)
proves almost-sure convergence of the entire unfolded spectra in
the vague topology on this space. The construction applies to both
the periodic and ordinary open ensembles.

[PoissonFullSequenceMatching.lean](NHBandPoisson/PoissonFullSequenceMatching.lean)
gives a coupling for the full sequence of matrices with one unit
planar Poisson sample. A shared uniform variable selects the matched
mass of each count fiber. At a sufficiently slowly increasing grid
resolution, the counts in all cells agree almost surely for all large
matrix sizes. This gives bijective matching on expanding disks with
vanishing displacement. [PoissonFullSequenceVagueLimit.lean](NHBandPoisson/PoissonFullSequenceVagueLimit.lean)
proves almost-sure vague convergence of the full unfolded spectra on
the resulting space. Every individual matrix has its original
Gaussian law. The result holds for periodic and ordinary open chains.

[RingOpenPoissonJointVagueLimit.lean](NHBandPoisson/RingOpenPoissonJointVagueLimit.lean)
realizes the periodic and open matrices together at every size by
deleting the two wraparound blocks of the periodic matrix. Both
unfolded spectra converge vaguely almost surely to the same
unit planar Poisson sample. The joint law of the periodic matrix
and its cut at each size is the original one-cut law.

[GrowingWindowFamilyPoissonMatchingRate.lean](NHBandPoisson/GrowingWindowFamilyPoissonMatchingRate.lean)
gives one coupling to the full Poisson sample for a finite family of
possibly overlapping moving Borel windows. With high probability every
window admits a bijective matching within distance `4R/m`. The
probability bound has a single grid term and the area of the union of
the frontier neighborhoods. The family size can vary with matrix size.
[GrowingWindowFamilyMatchingLimit.lean](NHBandPoisson/GrowingWindowFamilyMatchingLimit.lean)
uses a square-root grid for displacement at most `4R/sqrt(N)` and
gives the limit criterion when the observation scale and union frontier
area tend to zero. Both results hold for the periodic and ordinary open
ensembles.

[PlanarVagueSecondCountable.lean](NHBandPoisson/PlanarVagueSecondCountable.lean)
gives a countable set of compactly supported rational-polynomial
tests that determine vague convergence. The vague topology is
second countable and metrizable. Every Borel restriction of a
locally finite planar measure is a measurable configuration map.
[PlanarPoissonIndependentConfigurations.lean](NHBandPoisson/PlanarPoissonIndependentConfigurations.lean)
proves the product law of the full Poisson configurations in
bounded Borel windows whose pairwise intersections have area zero.
[PlanarPoissonIndependentImages.lean](NHBandPoisson/PlanarPoissonIndependentImages.lean)
checks independence after separate measurable maps of the locations,
with their exact transported intensities.

[WindowFamilyPointProcessLimit.lean](NHBandPoisson/WindowFamilyPointProcessLimit.lean)
proves joint weak convergence of the configurations in any fixed finite
family of bounded Borel windows. The limit uses the same Poisson sample
for all windows, including overlaps. For windows with pairwise
area-zero intersections the limit law factors as a product. The proof
encodes the configurations in separated translated disks and recovers
the tuple by continuous compactly supported weights.

[WindowFamilyImagePointProcessLimit.lean](NHBandPoisson/WindowFamilyImagePointProcessLimit.lean)
proves joint weak convergence after a separate measurable location map
in each bounded Borel window. The maps may have unbounded images. The
target is obtained by performing all the same transformations on one
unit planar Poisson process. Area-disjoint source windows give independent
transformed configurations with the corresponding pushforwards of area.

[TranslatedBorelWindowCountLimit.lean](NHBandPoisson/TranslatedBorelWindowCountLimit.lean)
proves total variation convergence for counts in moving translates of
fixed bounded Borel windows. All shifts lie within a growing region
where the observation error scale tends to zero. The Poisson comparison
uses the translated windows, so it accounts for overlaps. Area-disjoint
translates give independent Poisson counts with the original window
areas. Under the common unfolding, an offset `a` corresponds to the
spectral center `z + a/s` with the same factor `s`.

[TranslatedBorelWindowMatchingLimit.lean](NHBandPoisson/TranslatedBorelWindowMatchingLimit.lean)
gives simultaneous spatial matching to one full Poisson sample for
translated Borel windows within the admissible growing radius. The
probability of agreement tends to one at any fixed positive displacement
tolerance, and this allows windows with frontiers of positive area.
[TranslatedPoissonConfigurationLaw.lean](NHBandPoisson/TranslatedPoissonConfigurationLaw.lean)
checks the exact product law of the full Poisson restrictions after
subtracting the shifts in area-disjoint translated windows.

[SeparatedWindowPointProcessLimit.lean](NHBandPoisson/SeparatedWindowPointProcessLimit.lean)
proves joint weak convergence of the recentered configurations in a
finite family of eventually area-disjoint translated Borel windows.
It allows the shifts to grow within the admissible observation radius.
The limit consists of independent Poisson restrictions to the fixed
window shapes. The unfolding factor is common to the windows.

[SeparatedNaturalUnfoldingLimit.lean](NHBandPoisson/SeparatedNaturalUnfoldingLimit.lean)
proves joint weak convergence of the full spectra unfolded at finitely
many moving centers to independent unit planar Poisson processes.
The centers lie in one admissible growing observation region, and their
pairwise distances in unfolded coordinates tend to infinity. Both
the common unfolding factor and the factor computed with the limiting
density at each center give the same limit.

[CountableSeparatedSpectraLimit.lean](NHBandPoisson/CountableSeparatedSpectraLimit.lean)
extends the full-spectra convergence to a countable family of center
sequences under the same radius bound. Each fixed pair must separate
in unfolded coordinates. The topology is the product of the vague
topologies, and the limiting law is the countable product of unit
planar Poisson laws for either choice of unfolding.

[CountableSeparatedAlmostSureSpectra.lean](NHBandPoisson/CountableSeparatedAlmostSureSpectra.lean)
gives a coupling of the entire sequence of matrices with independent
full Poisson samples, one at each of countably many separating moving
centers. The Gaussian matrix law at each size is preserved. The spectra
converge almost surely on that space in the product of vague topologies,
using either common unfolding or each center's own unfolding factor.

[CountableSeparatedRingOpenAlmostSureSpectra.lean](NHBandPoisson/CountableSeparatedRingOpenAlmostSureSpectra.lean)
realizes the periodic matrices and their ordinary cuts on that same
type of space, with the exact original one-cut law at every size.
At each center both spectra converge almost surely to the same Poisson
sample. The samples at distinct centers have the product law.

[IndependentBandEmpiricalPoisson.lean](NHBandPoisson/IndependentBandEmpiricalPoisson.lean)
uses the independent product of the matrix laws across sizes. The
empirical distribution of the unfolded configurations converges weakly
almost surely to the Poisson law. This holds for a single moving bulk
center and jointly for countably many separating centers in an admissible
growing region. The proof combines Hoeffding bounds for bounded
observables with a countable family of continuous tests.

[IndependentOneCutEmpiricalPoisson.lean](NHBandPoisson/IndependentOneCutEmpiricalPoisson.lean)
gives the joint empirical limit for independent periodic matrices at
successive sizes and their ordinary cuts. In the target law, the periodic
and open configurations agree at each center. The configurations at
distinct separating centers are independent.

[IndependentSpectralEmpiricalCounts.lean](NHBandPoisson/IndependentSpectralEmpiricalCounts.lean)
proves almost-sure total variation convergence of the empirical count
vectors under independent sampling across sizes. Fixed bounded Borel
windows can overlap or have frontiers of positive area. Separated
moving translates in the admissible growing region have the product
of the Poisson count laws as their empirical limit.

[NaturallyUnfoldedBorelCountVariation.lean](NHBandPoisson/NaturallyUnfoldedBorelCountVariation.lean)
proves joint count approximation for arbitrary bounded Borel windows
with the local limiting density used at each moving center. The Poisson
count law tracks the actual overlaps of the translated windows. If those
overlaps have zero area eventually, the target is the product of Poisson
laws with means given by the window areas. The argument controls area
under small dilations even for windows with positive-area frontiers.

[IndependentMovingWindowCountTracking.lean](NHBandPoisson/IndependentMovingWindowCountTracking.lean)
allows overlaps to change with size. With independent matrix samples,
the empirical count law almost surely approaches the running average of
the Poisson count laws in total variation. Each term in that average
uses the actual translated windows at that size, so the approximation
also covers overlaps that oscillate indefinitely.

[IndependentSpectralLaplaceConcentration.lean](NHBandPoisson/IndependentSpectralLaplaceConcentration.lean)
gives an eventual almost-sure bound for empirical Laplace averages of
independently sampled matrices. For the first n samples the sampling
term is √(log n / n). The bias term averages the existing finite-size
Poisson bounds, including a finite initial segment. The bulk centers and
nonnegative compactly supported Lipschitz tests may vary with size.

[RadialAreaPoissonProcess.lean](NHBandPoisson/RadialAreaPoissonProcess.lean)
pushes the unfolded spectrum through the squared radius multiplied by π.
The full radial process converges to a unit-rate Poisson process on the
nonnegative real axis. Bounded Borel time windows have count convergence
in total variation, and disjoint windows in the limiting process have
independent Poisson counts. The k-th arrival tail converges uniformly
over bulk centers and all nonnegative thresholds to
`exp(-t) * sum_{j<k} t^j/j!`. For the first arrival this is `exp(-t)`.

[PoissonRadialDirectionMarks.lean](NHBandPoisson/PoissonRadialDirectionMarks.lean)
identifies the exact direction law of the limiting process. In any
bounded Borel radial-area window with positive length, draw a Poisson
count with mean equal to the time-window length. Conditional on the
count, the times are independent uniform draws in the window, and the
directions are independent uniform unit-circle draws, independent of
the times. The theorem identifies the law of the resulting marked
counting measure.

[MarkedRadialAreaConfiguration.lean](NHBandPoisson/MarkedRadialAreaConfiguration.lean)
gives weak convergence of the full process with radial areas and
directions together. A point of the marked process is represented
by the complex number whose modulus is its radial area and whose
direction is its original direction. This location map is proper
and continuous. Reading a bounded Borel radial-area window of the
limit gives the independent mark law above.

[SimultaneousWindowEigenlineMarks.lean](NHBandPoisson/SimultaneousWindowEigenlineMarks.lean)
combines the eigenline localization and local density estimates. In
both ensembles, with probability tending to one, every unit left and
right eigenvector in an admissible growing Poisson window has mass
tending to one in an interval occupying a vanishing fraction of the
matrix. The interval may depend on the eigenvector. The finite-size
failure bound is uniform over bulk centers and Borel subsets of the
window.

[LocalizedPoissonWindowCounts.lean](NHBandPoisson/LocalizedPoissonWindowCounts.lean)
keeps only eigenvalues whose left and right eigenlines pass these mass
conditions. The resulting spectra still converge weakly to the unit
planar Poisson process. Their joint count laws in bounded Borel windows
also converge in total variation, uniformly over the bulk centers.

[ProportionalRingPartitionLimit.lean](NHBandPoisson/ProportionalRingPartitionLimit.lean)
cuts one periodic matrix into finitely many consecutive macroscopic
pieces. The joint law of the intact spectrum and all actual cut
spectra converges at a common bulk unfolding. The limiting cut
spectra are independent Poisson processes whose intensities are
the respective fractions of sites. The limiting intact spectrum is
their superposition. The theorem preserves the original matrix
coupling at each size.

[ProportionalOpenPartitionLimit.lean](NHBandPoisson/ProportionalOpenPartitionLimit.lean)
also tracks the ordinary open parent obtained by deleting the
original wraparound bond. Both parents and the same subpaths are
observed on the original joint matrix law. Both parent spectra have
the same limiting superposition. Projecting to the open parent and
its subpaths gives the corresponding ordinary open-chain result.

[ProportionalPartitionBorelCountLimit.lean](NHBandPoisson/ProportionalPartitionBorelCountLimit.lean)
gives total variation convergence of the joint count vectors for both
parents and all subpaths. It permits arbitrary bounded Borel windows
with overlap or positive-area frontiers. Both parent vectors equal the
sum of the independent subpath vectors in the limiting law.

[ProportionalPartitionAlmostSureSpectra.lean](NHBandPoisson/ProportionalPartitionAlmostSureSpectra.lean)
constructs a coupling across the whole sequence of matrix sizes. It
preserves the periodic matrix law and its original open and subpath
restrictions at every size. On the coupling the subpath spectra
converge vaguely almost surely to the independent proportional
Poisson processes, and both parents converge to their sum.

[IndependentProportionalPartitionEmpirical.lean](NHBandPoisson/IndependentProportionalPartitionEmpirical.lean)
uses independent matrices across sizes. The joint empirical law of
the spectra converges weakly almost surely, and the joint empirical
count law for each fixed finite Borel window family converges in
total variation almost surely.

[ProportionalPartitionAllocationLimit.lean](NHBandPoisson/ProportionalPartitionAllocationLimit.lean)
conditions on a fixed periodic eigenvalue count in a bounded Borel
window of positive area. The probability of each allocation to the
actual subpaths with the same count in the open cut tends to its
multinomial weight with parameters given by the subpath fractions.

[ProportionalPartitionConditionalCounts.lean](NHBandPoisson/ProportionalPartitionConditionalCounts.lean)
gives total variation convergence of the entire subpath count law
conditioned on the periodic count being a fixed integer. The
conditioning event has positive probability eventually, and the
limit gives the multinomial weights on allocations of that integer.

[ProportionalPartitionActualMatching.lean](NHBandPoisson/ProportionalPartitionActualMatching.lean)
compares the intact periodic spectrum and its open cut to the union
of their actual subpath spectra in a bounded Borel window. For each
positive displacement bound, both spectra admit a bijection to the
same union with probability tending to one on the original matrix
law.

[ProportionalPartitionBorelWindowCoupling.lean](NHBandPoisson/ProportionalPartitionBorelWindowCoupling.lean)
constructs a full-sequence coupling for the spectra restricted to
any fixed bounded Borel window. All the restricted configurations
converge vaguely almost surely and their counts eventually agree
exactly with the coupled Poisson counts. Positive-area window
boundaries are allowed.

[ProportionalPartitionConditionedWindowLaw.lean](NHBandPoisson/ProportionalPartitionConditionedWindowLaw.lean)
gives joint weak convergence of the positions in bounded Borel
windows. For windows of positive area the same conclusion holds
conditional on a prescribed periodic count, with the corresponding
conditional Poisson law as limit.

[ProportionalPoissonBorelWindowLaw.lean](NHBandPoisson/ProportionalPoissonBorelWindowLaw.lean)
identifies the unconditioned finite-window limit exactly. Each
subpath is an independent finite Poisson process with its site
fraction times the window area measure as intensity. Both parents
are their common sum.

[ProportionalPoissonConditionedPositions.lean](NHBandPoisson/ProportionalPoissonConditionedPositions.lean)
identifies the conditional finite-window limit by independent
sampling. Conditional on the prescribed total, the subpaths receive
a multinomial allocation of that total. Given the allocation, their
positions are independent samples from normalized window area. Both
parent configurations are the sum of these subpath configurations.

[PeriodicPartitionWindowMassLimit.lean](NHBandPoisson/PeriodicPartitionWindowMassLimit.lean)
tracks the actual left and right eigenvectors of the intact periodic
matrix. With probability tending to one, each unit eigenvector in
a fixed bounded unfolded window has a unique path piece containing
a fraction of its mass that tends to one. The partition can have any
bounded number of consecutive pieces.

[PeriodicLeftLeafEigenlineMeanLimit.lean](NHBandPoisson/PeriodicLeftLeafEigenlineMeanLimit.lean)
gives the limiting mean counts by high-mass piece for both left and
right eigenlines. The limiting mean on a piece is its asymptotic
fraction of sites times the area of the spectral observation window.

[PeriodicMeanDensityRotation.lean](NHBandPoisson/PeriodicMeanDensityRotation.lean)
proves pointwise radial symmetry of the finite periodic mean density
and its bulk limit.

[GrowingPeriodicPartitionEigenvectorMass.lean](NHBandPoisson/GrowingPeriodicPartitionEigenvectorMass.lean)
extends unique high-mass path assignment to every admissible growing
unfolded window. The failure probability bound is uniform in the
bulk center and in Borel subsets of the growing disk.

[PeriodicCutEigenvectorEntryLimit.lean](NHBandPoisson/PeriodicCutEigenvectorEntryLimit.lean)
gives arbitrarily strong polynomial suppression of entries next to
prescribed physical cuts. The estimate holds with probability tending
to one for all normalized left and right eigenvectors in a fixed
bounded Borel unfolded window and for every bounded family of cuts.

[OpenResolventFractionalDisk.lean](NHBandPoisson/OpenResolventFractionalDisk.lean)
bounds individual resolvent entries in terms of a planar integral of
fractional moments on a disk free of eigenvalues. The module also
estimates the probability that the area integral is large for an
open Gaussian block band matrix.

[PeriodicPartitionLeafSpectrumApproximation.lean](NHBandPoisson/PeriodicPartitionLeafSpectrumApproximation.lean)
relates intact periodic eigenvectors to the spectra of the actual
cut path matrices. With probability tending to one, every piece
carrying at least half of a normalized left or right eigenvector's
mass has an eigenvalue within any prescribed positive unfolded
distance of the periodic eigenvalue. The result holds simultaneously
throughout a fixed bounded Borel window for any bounded family of
consecutive pieces.

[PhysicalLeafMatching.lean](NHBandPoisson/PhysicalLeafMatching.lean)
matches the periodic spectrum in a fixed bounded Borel window to the
union of the actual cut-path spectra in the same window. With
probability tending to one, the matching moves each point by at most
any prescribed positive unfolded distance. The path label of its
partner is the unique high-mass piece for every normalized left and
right eigenvector at the periodic eigenvalue.

[PhysicalLeafBorelCountLimit.lean](NHBandPoisson/PhysicalLeafBorelCountLimit.lean)
gives joint total variation convergence of the physical left and
right eigenline counts, the actual path spectra and both parent
spectra in every finite family of bounded Borel windows. Each piece's
limiting high-mass eigenline counts are two copies of its cut-path
Poisson counts, on the same realization of the limiting process.

[PhysicalLeafWindowLawLimit.lean](NHBandPoisson/PhysicalLeafWindowLawLimit.lean)
gives joint weak convergence of the unfolded positions in a bounded
Borel window. The physically marked left and right configurations
converge to the same corresponding cut-path Poisson configurations.
Both parent spectra converge to their common superposition.

[PhysicalLeafConditionedWindowLaw.lean](NHBandPoisson/PhysicalLeafConditionedWindowLaw.lean)
gives the joint position law conditional on a prescribed periodic
count in any bounded Borel window of positive area. The limiting
sample allocates that count to the pieces by their multinomial
site proportions, then samples positions independently within each
piece from normalized window area. The left and right marked
positions and the cut-path positions share this sample.

[PhysicalLeafWholeSpectrumLaw.lean](NHBandPoisson/PhysicalLeafWholeSpectrumLaw.lean)
gives joint vague weak convergence on the full unfolded plane for
both parent spectra, every cut-path spectrum, and the periodic
left and right configurations labeled by their high-mass piece.

[PhysicalLeafWholeSpectrumAlmostSure.lean](NHBandPoisson/PhysicalLeafWholeSpectrumAlmostSure.lean)
constructs a coupling on which all full-plane marked spectra converge
vaguely almost surely along the full sequence. Each coupled matrix
has its exact original law, so the within-size observations retain
their original joint distribution.

[PhysicalLeafBorelWindowCoupling.lean](NHBandPoisson/PhysicalLeafBorelWindowCoupling.lean)
constructs a full-sequence coupling for the marked spectra restricted
to any fixed bounded Borel window. The restricted configurations
converge vaguely almost surely and every count eventually equals
its coupled Poisson count.

[IndependentPhysicalLeafEmpirical.lean](NHBandPoisson/IndependentPhysicalLeafEmpirical.lean)
uses independent matrices at successive sizes. The empirical
full-plane marked spectral laws converge weakly almost surely, and
the empirical joint count laws in finite families of bounded Borel
windows converge in total variation almost surely.

[PeriodicEigenlineBarycenterAgreement.lean](NHBandPoisson/PeriodicEigenlineBarycenterAgreement.lean)
assigns the location given by the barycenter of the block mass on the
linearly indexed ring. With probability tending to one, all normalized
left and right eigenvectors at each spectral point in a bounded Borel
window have locations within any fixed positive tolerance of one
another. The argument uses explicit balanced consecutive partitions.

[PhysicalBarycenterPoissonLimit.lean](NHBandPoisson/PhysicalBarycenterPoissonLimit.lean)
gives joint Laplace convergence for the left and right block-mass
barycenters in any bounded Borel window. The two limits share one
location per unfolded spectral point. These locations are uniform on
the unit interval and independent given the Poisson spectrum.
[PhysicalBarycenterPoissonSample.lean](NHBandPoisson/PhysicalBarycenterPoissonSample.lean)
identifies the Laplace limit with the law obtained by independently
sampling the planar position and the uniform location for each point
of a Poisson total with mean equal to the window area.

[PhysicalBarycenterConditionedLimit.lean](NHBandPoisson/PhysicalBarycenterConditionedLimit.lean)
conditions on a prescribed number of periodic eigenvalues in a bounded
Borel window of positive area. The conditioning event has positive
probability for all sufficiently large sizes. The joint conditional
Laplace limit is that of precisely the prescribed number of independent
uniform planar positions in the window, each with one uniform location
shared by the left and right eigenvector marks. The proof extracts the
fixed-count coefficients of the tilted Laplace transforms.

[PhysicalBarycenterWeakLaw.lean](NHBandPoisson/PhysicalBarycenterWeakLaw.lean)
forms the right and left counting measures on the orientation-tagged
spectral and location space. It proves joint weak convergence in the
topology of finite measures against bounded continuous tests. This
holds both unconditionally and conditional on a fixed total in a
positive-area window. The Poisson model carries both orientations
at each shared spectral position and block location.

[PhysicalBarycenterCountVariation.lean](NHBandPoisson/PhysicalBarycenterCountVariation.lean)
gives total variation convergence for any finite family of Borel sets
in the orientation-tagged spectral and location space whose boundaries
have zero probability under the limiting position law in each
orientation. The sets may overlap.
[PhysicalBarycenterConditionedCountVariation.lean](NHBandPoisson/PhysicalBarycenterConditionedCountVariation.lean)
also gives this convergence conditional on a prescribed total in a
positive-area spectral window.

[BarycenterBorelRectangleCountVariation.lean](NHBandPoisson/BarycenterBorelRectangleCountVariation.lean)
allows arbitrary bounded Borel spectral sides in the joint count
theorem for orientation-tagged spectral and location rectangles,
even when those spectral sides have positive-area boundaries. Location
sides have null boundaries under the uniform location law. A planar
observation window of zero area gives zero counts in the limit.

[BarycenterConditionedBorelRectangleCountVariation.lean](NHBandPoisson/BarycenterConditionedBorelRectangleCountVariation.lean)
gives the same count law conditional on a fixed total in a window of
positive area. The spectral-side approximation error is divided by the
probability of the prescribed total, which converges to its positive
Poisson mass.

[PeriodicMaximizerBarycenterAgreement.lean](NHBandPoisson/PeriodicMaximizerBarycenterAgreement.lean)
proves that every block of maximal mass of every normalized left
or right eigenvector in a bounded Borel window has normalized
coordinate asymptotically equal to its barycenter. The proof places
all maximizing blocks in the unique high-mass piece of a fine
balanced partition.
[PhysicalMaximizerWeakLaw.lean](NHBandPoisson/PhysicalMaximizerWeakLaw.lean)
uses the first maximizing block as a measurable location mark.
The joint spectrum and maximizer locations have the same weak
Poisson limit with shared uniform locations for both orientations.

[PhysicalMaximizerConditionedWeakLaw.lean](NHBandPoisson/PhysicalMaximizerConditionedWeakLaw.lean)
gives this weak law conditional on a fixed spectral count in a
positive-area window. The limiting sample has exactly the prescribed
number of independent planar positions and shared uniform locations.
The total mass of the orientation-tagged observation recovers the
count, which yields conditional convergence by Laplace coefficient
extraction.

[PhysicalMaximizerJointRectangleCountLaw.lean](NHBandPoisson/PhysicalMaximizerJointRectangleCountLaw.lean)
proves that the maximizer and barycenter count vectors agree with
probability tending to one. The two vectors converge jointly in
total variation to two identical copies of the marked Poisson
count vector. The same result holds given a fixed total in a
positive-area window. Spectral sides may be arbitrary bounded Borel
sets, and location sides have null boundaries under the uniform law.

[PhysicalLocationWholeSpectrumLaw.lean](NHBandPoisson/PhysicalLocationWholeSpectrumLaw.lean)
gives weak convergence in the vague topology over the entire unfolded plane
for each of the barycenter-marked and maximizer-marked spectra, each carrying
both orientations. [MarkedPoissonWholePlane.lean](NHBandPoisson/MarkedPoissonWholePlane.lean)
constructs the limiting law from independent annular Poisson samples with
uniform locations and computes its compactly supported Laplace functional.

[PhysicalLocationWholeJointLaw.lean](NHBandPoisson/PhysicalLocationWholeJointLaw.lean)
gives joint weak convergence over the full plane when both marks are
observed on the same matrices. The limiting pair consists of two
identical copies of the marked Poisson spectrum. The proof controls
the mean absolute gap between compact-test Laplace observables and
uses products of those observables in the joint law.

[PhysicalLocationWholeAlmostSure.lean](NHBandPoisson/PhysicalLocationWholeAlmostSure.lean)
couples the full sequence of original matrices to a single annular
Poisson sample, keeping each matrix law and the sample law exactly.
Both marked spectra converge vaguely almost surely to the same sample
under this coupling. With independent matrices at successive sizes,
[IndependentPhysicalLocationEmpirical.lean](NHBandPoisson/IndependentPhysicalLocationEmpirical.lean)
instead gives almost-sure convergence of the empirical law of the
paired observations to the diagonal marked Poisson law.

[MarkedPoissonWindowLaw.lean](NHBandPoisson/MarkedPoissonWindowLaw.lean)
identifies the restriction of the full-plane sample to any bounded
Borel spectral window with the finite-window marked Poisson law.
The equality includes windows of zero area. Finite weak observations
use the vague coordinates together with their total mass.

[PhysicalLocationWholeConditionedLaw.lean](NHBandPoisson/PhysicalLocationWholeConditionedLaw.lean)
gives the joint full-plane weak law when an arbitrary bounded Borel
spectral window of positive area is required to have a prescribed
count. The event has positive probability eventually. The common
limiting marked process is the annular sample conditioned on that
count. In the almost-sure coupling, counts agree eventually on each
bounded area-continuity window. Approximating an arbitrary Borel
window in area controls the probability that its count events differ.

[MarkedPoissonWindowIndependence.lean](NHBandPoisson/MarkedPoissonWindowIndependence.lean)
proves independence of the restrictions to bounded spectral windows
whose intersection has zero area.
[MarkedPoissonConditionedDecomposition.lean](NHBandPoisson/MarkedPoissonConditionedDecomposition.lean)
identifies the exact full-plane target of the fixed-count limit.
The inside consists of the prescribed number of independent
area-uniform points with uniform shared location marks. The outside
retains its original marked Poisson law and is independent of
the inside. Their sum is the common limit of both measurements.

[PhysicalLocationWholeBorelCoupling.lean](NHBandPoisson/PhysicalLocationWholeBorelCoupling.lean)
gives a single coupling with exact matrix and Poisson marginals,
joint almost-sure vague convergence, and eventual exact spectral
counts in each member of any prescribed countable family of
bounded Borel windows. The index after which counts agree may
depend on the sample and the window.

[PhysicalLocationWholeConditionedCoupling.lean](NHBandPoisson/PhysicalLocationWholeConditionedCoupling.lean)
couples the exact fixed-count matrix laws to one conditioned Poisson
sample. The two marked observations converge jointly and almost
surely, and the prescribed count holds in the sample and in all
sufficiently large matrices. At any size where conditioning has
zero probability the matrix input uses its original law.

[MarkedRectangleLocationRestriction.lean](NHBandPoisson/MarkedRectangleLocationRestriction.lean)
gives eventual exact agreement for both location measurements in
any prescribed countable family of marked rectangles. Spectral sides
are arbitrary bounded Borel sets. Location sides are Borel sets
whose boundaries have zero uniform mass. The same coupling gives
joint almost-sure vague convergence over the entire plane and keeps
all matrix and Poisson marginals exact.

[PhysicalLocationWholePointMatching.lean](NHBandPoisson/PhysicalLocationWholePointMatching.lean)
matches the actual eigenline labels in any prescribed countable
family of bounded Borel windows to the active labels of the same
Poisson sample. In each window the bijections eventually have
arbitrarily small displacement in both unfolded spectral position
and normalized block location. This holds for both orientations
and both location measurements, together with the exact marginals
and almost-sure full-plane convergence.

[PeriodicLocationSharedMatching.lean](NHBandPoisson/PeriodicLocationSharedMatching.lean)
gives one common matching for the left and right barycenters and
maximizing blocks attached to each eigenvalue. The Poisson spectral
points in each bounded window are almost surely distinct, which
forces the separate matches to use the same target at small error.

[MarkedPoissonIndependentLocations.lean](NHBandPoisson/MarkedPoissonIndependentLocations.lean)
shows that the entire uniform location array is independent of the
unmarked Poisson state, including annulus counts and positions. The
product decomposition persists under conditioning on any measurable
event of the unmarked state.

[PeriodicBlockMassConcentration.lean](NHBandPoisson/PeriodicBlockMassConcentration.lean)
shows that the block-mass-weighted absolute distance from the
barycenter converges to zero in probability, uniformly over all
normalized left and right eigenvectors in each fixed bounded
Borel spectral window. The same bound controls averages of
Lipschitz location tests against the block-mass profile.

[PhysicalBlockProfileCoupling.lean](NHBandPoisson/PhysicalBlockProfileCoupling.lean)
represents all normalized masses of an eigenline as a probability
measure on the unit interval. From any subsequence of sizes, it
extracts a further subsequence on the common coupling where the
left and right profiles of each matched eigenvalue converge almost
surely in Lévy–Prokhorov distance to the same Dirac mass at the
Poisson point's uniform location. The convergence applies to every
window in a prescribed countable family of bounded Borel windows.
The full sequence retains its exact marginals and almost-sure
convergence of the barycenter and maximizing-block observations.

[PhysicalBlockProfileWeakLaw.lean](NHBandPoisson/PhysicalBlockProfileWeakLaw.lean)
gives joint full-sequence convergence in law for the complete
block-mass profiles, barycenters, and maximizing blocks as vague
point measures over the plane. The two profiles at a limiting
spectral point are Dirac masses at the same independent uniform
location. [PhysicalBlockProfileAlmostSure.lean](NHBandPoisson/PhysicalBlockProfileAlmostSure.lean)
realizes this convergence almost surely with exact input marginals.

[PhysicalBlockProfileBorelCoupling.lean](NHBandPoisson/PhysicalBlockProfileBorelCoupling.lean)
also arranges eventual agreement of the spectral count in each
prescribed bounded Borel window. The full profile law and
almost-sure coupling continue to hold after conditioning on a
fixed count in one positive-area window. The original input law
is used at indices where the conditioning event has probability
zero. [IndependentPhysicalBlockProfileEmpirical.lean](NHBandPoisson/IndependentPhysicalBlockProfileEmpirical.lean)
establishes almost-sure empirical weak convergence for independent
matrices across sizes.

[PoissonNearestLocationMarks.lean](NHBandPoisson/PoissonNearestLocationMarks.lean)
constructs the measurable ordering of all active Poisson points
by increasing distance from the origin. Their ordered uniform
marks are independent of one another and of the entire spectral
state. This product law persists under conditioning on any
measurable event of the spectral state.

[PeriodicLocationRadialMatching.lean](NHBandPoisson/PeriodicLocationRadialMatching.lean)
shows that the common bijections between matrix eigenlines and
Poisson points preserve radial rank inside each prescribed bounded
Borel window, simultaneously for both orientations and location
measurements.

[PoissonArrivalGammaLaw.lean](NHBandPoisson/PoissonArrivalGammaLaw.lean)
identifies the (k+1)-st ordered arrival on the radial-area
scale (pi |z|^2) as a gamma law of shape (k+1) and rate one.
The first arrival has the rate-one exponential law.
[PoissonJointArrivalTails.lean](NHBandPoisson/PoissonJointArrivalTails.lean)
expresses each finite joint upper tail using independent Poisson
counts on disjoint regions. The full arrival sequence is
independent of its ordered uniform block locations.

[PeriodicNearestMarkedCoupling.lean](NHBandPoisson/PeriodicNearestMarkedCoupling.lean)
couples the entire radially ordered array of unfolded matrix
eigenvalues and locations to the corresponding ordered Poisson
array. It gives almost-sure convergence on the full sequence
and joint weak convergence for the four location measurements.
[PeriodicNearestArrivalLaw.lean](NHBandPoisson/PeriodicNearestArrivalLaw.lean)
identifies the limiting joint law at each fixed rank as the
product of the gamma radial-area law and the uniform location law.

[PoissonRadialGapLaw.lean](NHBandPoisson/PoissonRadialGapLaw.lean)
identifies the full sequence of successive radial-area gaps,
including the first arrival measured from zero, as independent
rate-one exponentials. The ordered uniform locations are
independent of this sequence. The proof uses the exact law of
equal-width bin occupancies and geometric waiting counts before
taking the mesh to zero.

[PeriodicNearestRadialGaps.lean](NHBandPoisson/PeriodicNearestRadialGaps.lean)
gives joint convergence of the corresponding matrix spacings
and ordered locations to these two independent sequences.

[PeriodicNearestDirections.lean](NHBandPoisson/PeriodicNearestDirections.lean)
gives the joint limit of the ordered radial-area spacings,
angular directions, and block locations. The limiting sequences
are independent. Their entries are respectively rate-one
exponential, uniform on the unit circle, and uniform on the unit
interval.

[PeriodicCenteredEigenlineLaw.lean](NHBandPoisson/PeriodicCenteredEigenlineLaw.lean)
proves exact finite-ring identities for a chosen ordered left or right
eigenline. A block drawn uniformly from all mass maximizers is uniform
on the ring and independent of the full ordered spectrum. Moving this
block to zero produces a matrix law independent of the original anchor.
Its density relative to the original Gaussian ring law is the number
of blocks times the conditional weight of block zero. The centered law
has the original ordered spectrum law and almost surely has block zero
among the mass maximizers of the chosen eigenline.

[PeriodicCenteredEigenlineLocalization.lean](NHBandPoisson/PeriodicCenteredEigenlineLocalization.lean)
proves quantitative localization under this centered law. For any
positive exponents p and K, uniformly over either orientation and
eigenvalue index, the failure probability is at most C times N to
the power -p for sufficiently large N = W L. If the selected
eigenvalue is in the bulk, coordinates outside a cyclic block ball
of radius proportional to W log N are bounded by N to the power
-K, and the mass outside that ball is at most N to the power
1 - 2K. The failure event is measurable.

[PeriodicNearestBlockProfileLaw.lean](NHBandPoisson/PeriodicNearestBlockProfileLaw.lean)
gives joint convergence of the entire radially ordered array of
unfolded eigenvalues and both full block-mass profiles. At each rank
the limiting profiles are both Dirac at the same uniform mark. The
ordered convergence holds jointly with vague convergence of the full
profiles and scalar location observations. The almost-sure coupling
uses exact Gaussian and marked Poisson marginals, and the
[Borel window version](NHBandPoisson/PeriodicNearestBlockProfileBorelCoupling.lean)
gives eventual agreement of the counts in each prescribed bounded
Borel window.

[PeriodicNearestProfileCountConditioning.lean](NHBandPoisson/PeriodicNearestProfileCountConditioning.lean)
proves the joint ordered and vague profile limit under any condition on
the count vector in a finite family of bounded Borel windows, including
overlapping windows, whenever the limiting condition has positive
probability. The conditioned almost-sure coupling eventually matches
the entire vector exactly. If the condition concerns concentric
counts, [PoissonRadialCountConditionedMarks.lean](NHBandPoisson/PoissonRadialCountConditionedMarks.lean)
shows that the two sequences of angular directions and physical
location marks stay independent of each other and of the conditioned
radial state. Their laws remain the same independent uniform products.

[PeriodicConditionedArrivalTails.lean](NHBandPoisson/PeriodicConditionedArrivalTails.lean)
proves convergence of joint upper-tail probabilities for any finite
selection of radial ranks under positive-probability window count
conditions. The limiting probabilities have an exact formula from
independent Poisson counts in disjoint membership regions.
[MarkedPoissonNestedWindowBinomial.lean](NHBandPoisson/MarkedPoissonNestedWindowBinomial.lean)
identifies the Poisson count in a subset of a conditioned window
as binomial with the area ratio as parameter. It gives the
binomial-tail formula for a ranked radial arrival inside a disk
of fixed count.

[UniformConditionedBorelCounts.lean](NHBandPoisson/UniformConditionedBorelCounts.lean)
proves uniform total variation convergence over all bulk centers
for any condition of positive limiting probability on a finite
Borel window count vector, and for every discrete readout of that
vector. The condition has positive matrix probability eventually
and uniformly over the bulk. For nested windows,
[UniformNestedWindowBinomialLimit.lean](NHBandPoisson/UniformNestedWindowBinomialLimit.lean)
applies this result to the actual count in the inner window
given the outer count. Both conclusions hold for the periodic
and open Gaussian ensembles.

[PeriodicSpectralSelectorAnchor.lean](NHBandPoisson/PeriodicSpectralSelectorAnchor.lean)
extends the exact finite anchor and centered laws to a measurable,
rotation-invariant selection of the eigenline index.
[PeriodicRadialRankAnchor.lean](NHBandPoisson/PeriodicRadialRankAnchor.lean)
applies this to the eigenline at any valid rank by unfolded
distance from the center. Its sampled maximizing block is uniform
on the ring and independent of the full ordered spectrum. The
centered matrix is independent of the original anchor and keeps
the selected radial rank.
[PeriodicSelectedEigenlineLocalization.lean](NHBandPoisson/PeriodicSelectedEigenlineLocalization.lean)
proves the same polynomial localization bound uniformly over
measurable selections and either orientation.

[PeriodicCircleBlockProfile.lean](NHBandPoisson/PeriodicCircleBlockProfile.lean)
maps the complete block profile to the unit circle and identifies
the distance of each block from zero as its normalized cyclic
distance. [PeriodicRadialRankCircleProfileLimit.lean](NHBandPoisson/PeriodicRadialRankCircleProfileLimit.lean)
proves that at any fixed radial rank, the centered circular
profile tends in probability to a Dirac mass at zero. The ranked
eigenvalue is in the bulk with probability tending to one under
both the original and centered matrix laws. Both eigenline
orientations are covered.

[PeriodicCenteredRankJointLaw.lean](NHBandPoisson/PeriodicCenteredRankJointLaw.lean)
proves the joint weak limit of the unfolded eigenvalue at any fixed
radial rank, its full circular profile centered at a sampled
maximizer, and the original normalized anchor. The limits are
the corresponding ordered Poisson point, a Dirac profile at zero,
and an independent uniform location. On each finite ring,
[UniformRingBlockGrid.lean](NHBandPoisson/UniformRingBlockGrid.lean)
realizes the uniform block index by rounding down a uniform unit
interval point, with normalized distance at most one block width.

[PeriodicFamilyAnchorLaw.lean](NHBandPoisson/PeriodicFamilyAnchorLaw.lean)
constructs the joint law of the Gaussian matrix and independently
sampled maximizing blocks for a finite family of selected eigenlines,
with ties weighted equally given the matrix. The joint law has the
original Gaussian matrix marginal and is almost surely supported on
actual maximizing blocks. [PeriodicFamilyCenteredLaw.lean](NHBandPoisson/PeriodicFamilyCenteredLaw.lean)
shows that with rotation-invariant selections, the absolute anchor of
one reference eigenline is uniform and independent of the centered
matrix and every relative anchor. The same product law holds when the
matrix is read through a rotation-invariant observable.

[PeriodicSampledFamilyAnchorLimit.lean](NHBandPoisson/PeriodicSampledFamilyAnchorLimit.lean)
proves joint convergence of the eigenvalues and sampled maximizing
blocks at any finite list of radial ranks. Distinct ranks have
independent uniform marks independent of the spectral state.
When ranks are repeated, the limiting marks at those ranks agree.
[PeriodicRelativeRadialFamilyLimit.lean](NHBandPoisson/PeriodicRelativeRadialFamilyLimit.lean)
gives joint convergence of the normalized reference location and
the other offsets around the circle. With distinct ranks, the
limiting offsets are independent Haar points on the circle and
are independent of the reference location and spectral points.

[PeriodicFamilyAnchorMarginal.lean](NHBandPoisson/PeriodicFamilyAnchorMarginal.lean)
identifies each single-anchor and centered-matrix marginal of the
joint finite family sampling law.
[PeriodicRadialFamilyCenteredProfiles.lean](NHBandPoisson/PeriodicRadialFamilyCenteredProfiles.lean)
gives joint convergence of the eigenvalues, original normalized
anchors, and complete circular profiles centered at their respective
anchors. Every centered profile in the finite list converges to the
same Dirac mass at zero. The theorem allows repeated ranks and
different orientations in the list.

[FiniteWeightUniformSampler.lean](NHBandPoisson/FiniteWeightUniformSampler.lean)
proves exact measurable sampling from a finite weight vector
using one uniform unit-interval coordinate.
[PeriodicFamilyAnchorUniformSampler.lean](NHBandPoisson/PeriodicFamilyAnchorUniformSampler.lean)
uses this to realize the full finite family law on a preexisting
matrix coupling. [PeriodicFamilyAnchorSelectedCoordinate.lean](NHBandPoisson/PeriodicFamilyAnchorSelectedCoordinate.lean)
identifies the exact one-eigenline anchor law when the projected
coordinate is itself a measurable function of the matrix.

[PeriodicOrderedSampledAnchorProfileLaw.lean](NHBandPoisson/PeriodicOrderedSampledAnchorProfileLaw.lean)
proves a weak limit and an almost-sure coupling of the entire ordered
array of sampled maximizing anchors and centered circular profiles,
in both orientations. Each finite model has the exact law of one
Gaussian matrix and all its conditionally sampled anchors. At each
radial rank the limit keeps the ordered Poisson eigenvalue and its
uniform location, with a Dirac profile at zero in both orientations.

[PeriodicSampledAnchorVagueLaw.lean](NHBandPoisson/PeriodicSampledAnchorVagueLaw.lean)
adds the corresponding whole-plane marked point measure to the
same almost-sure coupling and weak limit. A compactly supported
test sees only a finite prefix of the radial order. In each
orientation the finite list enumerates every eigenline, and the
Poisson list enumerates exactly the atoms of the limiting measure.

[PeriodicSampledAnchorBorelCoupling.lean](NHBandPoisson/PeriodicSampledAnchorBorelCoupling.lean)
keeps the ordered and vague limits together with eventual exact
spectral counts in any prescribed countable family of bounded
Borel windows. [PeriodicSampledAnchorCountConditioning.lean](NHBandPoisson/PeriodicSampledAnchorCountConditioning.lean)
gives the corresponding weak limit and exact-marginal coupling
after any positive-probability condition on a finite vector of
these counts, including overlapping windows.

[PeriodicSampledAnchorRankProduct.lean](NHBandPoisson/PeriodicSampledAnchorRankProduct.lean)
proves exact independence of a sampled maximizing block and its
unfolded eigenvalue at each valid radial rank. The expected number
of right eigenlines in a spectral-location rectangle factors as the
expected spectral count times the uniform finite-grid probability
of the location set.
[PeriodicSampledAnchorRectangleMean.lean](NHBandPoisson/PeriodicSampledAnchorRectangleMean.lean)
gives the limiting product intensity when the location set has
null boundary under the uniform location law. All sampled finite
locations are rational, whereas every Poisson location is almost
surely irrational.

[IndependentSampledAnchorEmpirical.lean](NHBandPoisson/IndependentSampledAnchorEmpirical.lean)
shows that independently sampled matrices with their full anchor
assignments have the same almost-sure empirical limit for the
ordered and whole-plane observations. The result also includes
independent sampling under a positive-probability condition on a
finite Borel window count vector. The conditioned matrices
eventually satisfy the count condition almost surely.

[PeriodicSampledAnchorRectangleCoupling.lean](NHBandPoisson/PeriodicSampledAnchorRectangleCoupling.lean)
gives eventual exact spectral and sampled-anchor counts in any
countable family of bounded spectral-location rectangles,
jointly with the ordered and vague profile limits. The
spectral sides are arbitrary Borel sets. The location sides
are continuity sets of the uniform unit-interval law.

[PeriodicSampledAnchorRectangleConditioning.lean](NHBandPoisson/PeriodicSampledAnchorRectangleConditioning.lean)
gives joint total variation convergence of any finite vector of
spectral and sampled-anchor counts. The ordered and vague profile
laws converge after conditioning on any event in this vector
with positive limiting probability.

[PeriodicNearbySampledAnchorLaw.lean](NHBandPoisson/PeriodicNearbySampledAnchorLaw.lean)
proves joint full-plane convergence at a countable family of fixed
offsets in unfolded coordinates, with the common unfolding factor.
The limiting configurations are translates of the same marked
Poisson sample. The exact finite recentering identity keeps each
eigenline's sampled anchor and centered profile.

[PeriodicMovingSampledAnchorLaw.lean](NHBandPoisson/PeriodicMovingSampledAnchorLaw.lean)
allows each unfolded offset to converge along the sequence.
The common unfolding and each moving center's natural unfolding
converge jointly to the same family of translates. All the finite
observations use one matrix and one full assignment of sampled
maximizers at each size.

[MarkedPoissonMembershipCountLaw.lean](NHBandPoisson/MarkedPoissonMembershipCountLaw.lean)
identifies the limiting law for arbitrary overlapping spectral-location
windows inside a bounded spectral region. Counts on the disjoint
membership cells are independent Poisson variables with rates given
by planar area times uniform location measure. Summing the cell
counts gives the full vector of spectral and sampled-anchor counts,
and the finite-matrix vector converges to it in total variation.

[MarkedPoissonAnchorBinomial.lean](NHBandPoisson/MarkedPoissonAnchorBinomial.lean)
proves that conditional on (m) spectral points in a bounded window,
the number of their marks in a Borel location set has the binomial law
with (m) trials and success probability given by uniform location
measure. [PeriodicSampledAnchorBinomialLimit.lean](NHBandPoisson/PeriodicSampledAnchorBinomialLimit.lean)
proves the corresponding conditional total variation limit for the
finite Gaussian model on location continuity sets.

[PeriodicSampledAnchorPairMean.lean](NHBandPoisson/PeriodicSampledAnchorPairMean.lean)
checks the exact product first moment of the finite sampled-anchor
process in both orientations. Mean counts converge on bounded
spectral-location windows when almost every spectral point has a
location section with null boundary under uniform location measure.
[MarkedPairWindowApproximation.lean](NHBandPoisson/MarkedPairWindowApproximation.lean)
approximates Borel windows of finite marked intensity by finite unions
of compact rectangles with null boundaries and null section boundaries.

[PeriodicSampledAnchorPairBorelCoupling.lean](NHBandPoisson/PeriodicSampledAnchorPairBorelCoupling.lean)
gives eventual exact counts in a prescribed countable family of
spectral-location windows with bounded spectral projection. For
almost every spectral point the location section must have null
boundary under uniform location measure. The same coupling carries
the ordered and vague profile limits.
[PeriodicSampledAnchorPairConditionalLaw.lean](NHBandPoisson/PeriodicSampledAnchorPairConditionalLaw.lean)
gives total variation convergence to the Poisson membership-cell
model and conditional weak convergence for events in any finite
count vector with positive limiting probability.

[PeriodicRankFamilyAnchorLaw.lean](NHBandPoisson/PeriodicRankFamilyAnchorLaw.lean)
identifies the exact law of the full finite anchor assignment
reindexed by radial rank. Centering at any valid reference
rank and orientation makes the original reference block uniform
and independent of the centered matrix and all relative anchors.
[PeriodicOrderedRelativeAnchors.lean](NHBandPoisson/PeriodicOrderedRelativeAnchors.lean)
gives joint convergence of the entire array referenced to one
anchor. One almost-sure coupling works for every reference
rank and orientation. For each fixed reference rank, the limiting
relative locations at all other ranks are independent Haar
points independent of the original reference mark and the spectral state.

[PeriodicRelativeAnchorVague.lean](NHBandPoisson/PeriodicRelativeAnchorVague.lean)
keeps both the absolute anchor and its displacement from a chosen
reference in the whole-plane marked point measure. It gives joint
ordered and vague convergence on one coupling, for every reference
rank and orientation. The limiting measure has an exact radial
point-sum representation.

[PeriodicCircleRelativeAnchorVague.lean](NHBandPoisson/PeriodicCircleRelativeAnchorVague.lean)
projects the whole-plane observation onto circular displacements
and centered profiles. It gives exact atom formulas for the finite
and Poisson observations and joint ordered and vague convergence.
The continuous map uses a compactly supported weight equal to one
throughout the interval that contains every absolute anchor.

[PoissonCircleRelativeAnchorProduct.lean](NHBandPoisson/PoissonCircleRelativeAnchorProduct.lean)
identifies the law of the whole displacement configuration. Given
the planar Poisson sample, assign displacement zero to the reference
rank and independent Haar marks to the other ranks. The two
orientations share each mark. The original reference anchor is
uniform and independent of the resulting whole-plane configuration.

[PeriodicCircleRelativeAnchorProduct.lean](NHBandPoisson/PeriodicCircleRelativeAnchorProduct.lean)
gives the corresponding exact finite product. The normalized
reference block is uniform on the finite grid and independent of
the whole relative configuration, including every centered profile.

[BulkBlockMassParticipation.lean](NHBandPoisson/BulkBlockMassParticipation.lean)
and [BulkBlockMassEntropy.lean](NHBandPoisson/BulkBlockMassEntropy.lean)
give simultaneous consequences of Theorem 1.1. If every relative
block mass error is at most $\varepsilon$, the variation distance to
uniform is at most $\varepsilon/2$, and both the normalized block
inverse participation ratio minus one and the Shannon entropy
deficit are at most $\varepsilon^2$. These inherit a polynomial
exceptional probability with a deterministic vanishing error.
[LocalizedSiteParticipation.lean](NHBandPoisson/LocalizedSiteParticipation.lean)
and [SiteParticipationAcrossRegimes.lean](NHBandPoisson/SiteParticipationAcrossRegimes.lean)
give a simultaneous wide-band upper bound on the site inverse
participation ratio and conditional lower bounds on the ring and
open chain. Under $W^2/N \to 0$, the dimension-normalized site inverse
participation ratio of the conditioned periodic eigenline exceeds
every fixed threshold with probability tending to one.

[PoissonSiteParticipation.lean](NHBandPoisson/PoissonSiteParticipation.lean)
gives a dimension-normalized site inverse participation threshold
that diverges throughout the Poisson regime. Keeping eigenvalues
whose left and right eigenlines both exceed the threshold preserves
the point-process limit and the joint total variation limit of
bounded Borel window counts on the ring and open chain. A separate
bound controls the chance of discarding an eigenvalue anywhere in
an admissible growing observation window.

[EigenlineBlockDirectionLaw.lean](NHBandPoisson/EigenlineBlockDirectionLaw.lean)
identifies the entire array of within-block coordinate shares under
the periodic marked eigenpair intensity. The array is independent of
the eigenvalue and block masses, and consists of independent
squared normalized Gaussian directions across blocks. The proof
also gives the exact product law for left and right expected counting
measures and under conditioning on a Borel event in the spectral
coordinate and block masses.

[EigenlineSiteParticipationMean.lean](NHBandPoisson/EigenlineSiteParticipationMean.lean)
computes the exact conditional mean site inverse participation ratio.
For width $W$, the mean is $2/(W+1)$ times the sum of the squared
block masses. The identity holds when tested against any measurable
nonnegative function of the spectral coordinate and the block profile.

[DelocalizedSiteParticipationLimit.lean](NHBandPoisson/DelocalizedSiteParticipationLimit.lean)
proves that the dimension-normalized site inverse participation
ratio approaches two simultaneously for every unit left and right
bulk eigenvector when $W^2/(N\log N) \to \infty$. For each positive
$D$ a deterministic vanishing tolerance makes the exceptional
probability eventually at most $N^{-D}$. The proof uses finite
Hoeffding bounds for truncated exponential powers in the complex
Gaussian directions and the block mass estimate of Theorem 1.1.

[OpenEigenlineBlockDirectionLaw.lean](NHBandPoisson/OpenEigenlineBlockDirectionLaw.lean)
and [OpenEigenlineSiteParticipationMean.lean](NHBandPoisson/OpenEigenlineSiteParticipationMean.lean)
give the same exact conditional coordinate-share product and site
inverse participation mean for the left and right open-chain
eigenpair counting measures. The proofs use the block-unitary
invariance of the open Gaussian ensemble.

[PeriodicRadialAnchorDirectionVariation.lean](NHBandPoisson/PeriodicRadialAnchorDirectionVariation.lean)
controls the joint law of sampled spatial anchors, microscopic
eigenvalues, and within-block coordinate shares at any finite
family of distinct radial ranks. In the finite model, the total
variation distance from independent spherical coordinate shares
is bounded by the probability that two anchors select the same
block. The latter tends to zero in the Poisson regime.

[PeriodicRadialAnchorDirectionLimits.lean](NHBandPoisson/PeriodicRadialAnchorDirectionLimits.lean)
gives joint product limits at finitely many distinct radial ranks.
At fixed width the full share vectors are independent spherical
vectors. At growing width a fixed number of coordinate shares,
multiplied by the width, converge to independent rate-one
exponentials. In each case the direction law is independent of the
limiting unfolded eigenvalues and spatial anchors.

[PeriodicCountConditionedAnchorDirections.lean](NHBandPoisson/PeriodicCountConditionedAnchorDirections.lean)
extends both direction limits to conditioning on any event defined
by finitely many bounded Borel spectral window counts with positive
limiting Poisson probability. The finite conditional variation is
bounded by the unconditional anchor collision probability divided
by the finite count-event probability. The limiting direction laws
factor from the conditioned eigenvalues, spatial anchors, and counts.

[PeriodicFullAnchorDirectionLimits.lean](NHBandPoisson/PeriodicFullAnchorDirectionLimits.lean)
joins the direction limits at distinct ranks with the entire ordered
and vague sampled-anchor profile observation. The finite variation
bound still depends only on collisions among the selected anchors.
The limiting spherical or exponential shares are independent of the
whole marked spectral process.

[PeriodicOrderedAnchorDirectionLimits.lean](NHBandPoisson/PeriodicOrderedAnchorDirectionLimits.lean)
gives weak convergence of the whole countable array of sampled-anchor
directions, taking one prescribed left or right orientation at each rank.
The limiting array is independent across ranks and independent of the
whole marked spectral process. The fixed-width rows have the spherical
share law, and the growing-width rows have independent rate-one
exponential coordinates after width scaling.

[PeriodicAnchorDirectionPointProcessLimits.lean](NHBandPoisson/PeriodicAnchorDirectionPointProcessLimits.lean)
gives vague weak convergence of the point process with eigenvalue,
sampled anchor, centered block mass profile, and within-anchor
direction marks. The limit marks each radial Poisson point with an
independent spherical vector at fixed width or a fixed vector of
rate-one exponential coordinates at growing width. This holds for
either prescribed orientation of eigenlines.

[AnchorDirectionPoissonLaplace.lean](NHBandPoisson/AnchorDirectionPoissonLaplace.lean)
identifies the limit by its Poisson Laplace functional. The intensity
uses planar Lebesgue area, a uniform spatial anchor, the deterministic
zero-centered profile, and the independent chosen direction law.
For every nonnegative compactly supported continuous test, the
finite-model Laplace expectations converge to the explicit formula.

[PeriodicOrderedCountConditionedDirectionLimits.lean](NHBandPoisson/PeriodicOrderedCountConditionedDirectionLimits.lean)
gives the conditional limit of the whole direction array together
with the ordered and vague sampled-anchor profile process and its
spectral window counts. The windows may be arbitrary bounded Borel
sets. Every count event of positive limiting probability preserves the
independent spherical or scaled exponential direction law in the limit.

[PeriodicCountConditionedAnchorDirectionProcessLimits.lean](NHBandPoisson/PeriodicCountConditionedAnchorDirectionProcessLimits.lean)
gives vague convergence of the direction-marked point process after
conditioning on any positive-probability count event in finitely many
bounded Borel spectral windows. The limiting Poisson spectrum and
anchor profiles are drawn under the count condition, and the directions
retain their independent spherical or width-scaled exponential laws.

[PeriodicWindowAnchorDirectionLimit.lean](NHBandPoisson/PeriodicWindowAnchorDirectionLimit.lean)
gives uniform total variation convergence for the direction-marked
configuration restricted to every Borel spectral window in a fixed
microscopic disk. The independent spherical reference uses the exact
finite eigenvalues, anchors, and profiles. The same conclusion holds
on a deterministic nondecreasing sequence of disks whose radii tend
to infinity.

[PeriodicAnchorMaximumPointProcess.lean](NHBandPoisson/PeriodicAnchorMaximumPointProcess.lean)
marks each microscopic eigenvalue by the maximum squared coordinate share
inside its sampled anchor. At growing width, multiplication by the width
and subtraction of its logarithm yield independent standard Gumbel marks,
with distribution function $\exp(-\exp(-t))$. The vague limit also holds
under positive-probability count conditions in bounded Borel windows.

[PeriodicAnchorExtremeCoordinateLaws.lean](NHBandPoisson/PeriodicAnchorExtremeCoordinateLaws.lean)
gives the joint limit of the spectral process and the full ordered
array of within-anchor extreme-coordinate point measures. At each
spectral rank, the points are the width-scaled shares minus the
logarithm of the width. The limiting inner processes have intensity
$e^{-x}\,dx$, are independent across ranks, and are independent of
the spectral observation. The result also holds with Borel spectral
count conditioning.

[PeriodicAnchorParticipationPointProcess.lean](NHBandPoisson/PeriodicAnchorParticipationPointProcess.lean)
gives Gaussian fluctuation marks for the participation of individual
sampled anchors at growing width. For the normalized coordinate shares
$u_j$, the mark $\sqrt{W}(W\sum_j u_j^2-2)$ converges to a centered normal
law of variance four. The marks are independent across limiting Poisson
points, including after conditioning on positive-probability spectral
count events.

### Simultaneous site-to-block participation ratio

For unit left and right eigenvectors at all eigenvalues, the ratio of
the normalized site IPR to the normalized block IPR tends to two
simultaneously whenever the width eventually satisfies
\(W\ge N^a\) for some fixed \(a>0\). This holds for both the ring and the
open chain. The finite failure probability is bounded by twice \(NL\)
times the corresponding one-block spherical failure probability.
For each \(D>0\), the error tolerance can be chosen to vanish
deterministically while both matrix failure probabilities are at most
\(N^{-D}\) eventually. The proof uses the exact block direction law,
so the block mass profile can be either localized or delocalized.

### Joint participation and extreme-coordinate law

The variance-four Gaussian fluctuation of the spherical participation
and the full Poisson process of extreme coordinates are independent in
the joint weak limit. Both measurements use the same spherical block
direction. The exponential coupling splits the coordinates at
\(\tfrac34\log W\). Only its exceedances contribute to any fixed
compact extreme test eventually, and replacing those exceedances
changes the centered quadratic sum by a quantity tending to zero in
probability. The joint limit holds at all ordered sampled spectral
ranks, with independent marks across ranks and from the limiting
spectral configuration. It also holds under finite spectral count
conditioning on any event of positive limiting probability.

The largest coordinate and participation fluctuation also converge
jointly to independent Gumbel and Gaussian variables. A scalar pair
is locally compact, so these two measurements are included together
as marks of the vague spectral point process. The same convergence
holds under positive-probability spectral count conditioning.

### Joint Gaussian fluctuations of spherical power moments

For any finite list of orders \(k\), the centered and scaled moments
\(\sqrt W(W^{-1}\sum_j(Wu_j)^k-k!)\) of one spherical direction
converge jointly to a centered Gaussian vector. The covariance at
orders \(k,l\) is \((k+l)!-(1+kl)k!l!\). This covariance is positive
definite for distinct orders at least two. The Gaussian vectors are
independent across sampled spectral ranks in the limiting marked
Poisson process, including under positive-probability spectral count
conditioning.

### Exact conditional participation moments

For squared shares \(u_j\) of a uniform complex direction at width
\(W\ge 1\), the mixed moment of the monomial with powers \(a_j\) is
\((W-1)!\prod_j a_j!/(W-1+\sum_j a_j)!\).
The normalized spherical IPR \(W\sum_j u_j^2\) has mean \(2W/(W+1)\)
and variance \(4W^2(W-1)/((W+1)^2(W+2)(W+3))\).
For a fixed nonzero block mass profile \(m\), the site-to-block IPR
ratio has the same mean, and its conditional variance equals the
single-block variance times \(\sum_b m_b^4/(\sum_b m_b^2)^2\).
The conditional variance identity holds against arbitrary nonnegative
measurable tests of the eigenvalue and block profile, for both ring
and open-chain right eigenpair measures.

### Gaussian limit with arbitrary block profiles

Let the width \(W\) tend to infinity, and let \(m\) be any
deterministic sequence of nonzero block mass profiles. Center the
site-to-block IPR ratio at \(2W/(W+1)\) and multiply it by
\(\sqrt W\,(\sum_b m_b^2)/\sqrt{\sum_b m_b^4}\). Under the independent
spherical direction law conditional on the profile, this statistic
converges to \(\mathcal{N}(0,4)\). The number of blocks and the masses
can vary arbitrarily with the width. The proof couples each
single-block fluctuation to its Gaussian limit in mean square and
uses independence to control sums with unit square-sum weights.

The same limit applies under the sampled eigenpair laws of the ring
and open chain, jointly with any convergent observation of the
eigenvalue and block masses. The limiting Gaussian is independent of
that observation. The result permits varying Borel conditioning
events in the eigenvalue and block masses whenever each event has
positive probability. The coupling error bound is uniform over the
profile and the number of blocks.

### Joint participation marks from anchor neighborhoods

At distinct fixed sampled spectral ranks, take cyclic neighborhoods
around the sampled maximizing blocks with radii \(r_N=o(L)\). For each
rank, compute the centered participation statistic with the block
mass weights restricted to its neighborhood. The marks converge
jointly to independent variance-four Gaussians and are independent of
the limiting sampled spectral and profile geometry. A finite
variation bound controls the full spherical share arrays by the
probability that two neighborhoods intersect.

### Joint participation marks of whole eigenvectors

The simultaneous bulk envelopes permit replacing each restricted mark
by the whole-eigenvector statistic. For a suitable radius of order
\(W\log N\), the discrepancy is at most \(6N^{-4}\) on an event whose
probability tends to one. The full marks at finitely many distinct
spectral ranks converge jointly to independent \(\mathcal N(0,4)\)
variables, independently of the sampled spectral and profile geometry.
The product-topology result covers the entire ordered sequence with
one prescribed left or right orientation at each rank.

For either orientation, the full statistic can also mark every atom
in the vague spectral limit. The limit has independent variance-four
Gaussian marks on the Poisson spectrum, jointly with the sampled
anchor and centered profile. The convergence also holds after
conditioning on any positive-probability count-vector event for
finitely many bounded Borel spectral windows.

### Finite-width covariance of spherical power sums

For a complex sphere of dimension \(W\), put
\(M_k=W^{-1}\sum_j(Wu_j)^k\) and
\(R_k=\prod_{j=0}^{k-1}(1+j/W)^{-1}\).
Then \(\mathbb E M_k=k! R_k\) and
\(\mathbb E(M_kM_l)=R_{k+l}\left(k!l!+((k+l)!-k!l!)/W\right)\).
The formula includes orders zero and one. Multiplying the covariance
by \(W\) gives the Gaussian covariance in the limit. Subtracting the
exact finite-width means preserves the joint limit and gives a
mean-square coupling to the whole limiting Gaussian vector.

### Gaussian limit for profile-weighted site power sums

The genuine site power sum of order \(k\), divided by the block mass
power sum, uses weights proportional to \(m_b^k\). The exact-centered
statistic uses unit square-sum weights
\(m_b^k/\sqrt{\sum_b m_b^{2k}}\).
A uniform mean-square comparison allows the block count and each
weight row to vary. If the Gram matrices of these rows converge,
the entire vector converges to a centered Gaussian. Its covariance is
the entrywise product of the one-block Gaussian covariance and the
limiting Gram matrix. At finite width the corresponding covariance
is the within-block covariance times the exact overlap of the two
weight rows.

For sampled ring and open-chain right eigenlines, the same theorem
holds with random profiles and any convergent geometric observation.
If the geometry and covariance converge jointly, the limiting mark
is Gaussian conditional on that covariance and geometry. The proof
uses a continuous covariance square-root readout so it includes
singular covariance matrices. It allows varying Borel conditioning
events in the eigenvalue and block profile with positive probability
at each size.

If only the geometric marginal converges in a complete separable
metric space, compactness of the covariance marks gives a subsequence
with a joint conditionally Gaussian limit and the prescribed
geometric marginal. This conclusion applies to both conditioned
eigenline laws.

### Joint Gaussian power fluctuations in the delocalized regime

Uniformly flat block mass profiles make the weight Gram matrix tend
entrywise to one. Theorem 1.1 gives this flatness for sampled bulk
right eigenlines when the conditioning events stay in the bulk and
their probabilities are bounded below by an inverse power of the
dimension. The full vectors of exact-centered power sums then have
the one-block Gaussian covariance and are independent of any jointly
convergent geometric observation.

For a unit eigenvector \(v\), the same vector limit holds for the
dimension-scale fluctuations of \(N^{-1}\sum_x(N|v_x|^2)^k\).
The centering is \(L^{-1}\sum_b(Lm_b)^k\) times the exact spherical
mean of order \(k\). Multiplying the centered expression by
\(\sqrt N\) gives the same joint Gaussian limit with the observed
geometry.

At the same dimension scale the exact finite-width spherical mean
can be replaced by \(k!\) in the delocalized regime. The profile
factor \(L^{-1}\sum_b(Lm_b)^k\) still multiplies this centering.

If \(N^{3/2}\log N/W^2\to0\), block mass normalization cancels the
linear profile bias and the remaining quadratic error vanishes at
scale \(\sqrt N\). Under this stronger bandwidth condition the raw
statistic \(\sqrt N\bigl(N^{-1}\sum_x(N|v_x|^2)^k-k!\bigr)\)
has the same joint Gaussian limit, with the same bulk and
conditioning assumptions.

The checked circular-law module also provides `theorem1_4_periodicFullPowerMomentLaw`. For a finite set of distinct spectral ranks, one positive power order can be prescribed at each rank. The normalized whole-eigenline fluctuation marks converge jointly to independent centered Gaussians, independent of the limiting sampled geometry. For power order k the variance is (2k)! − (1 + k²)(k!)².

For a fixed positive order, [PeriodicFullPowerMomentPointProcess.lean](NHBandPoisson/PeriodicFullPowerMomentPointProcess.lean) gives the vague Poisson limit with a whole-eigenline Gaussian power mark at each point. The same result holds after conditioning on any positive-probability event of the count vector in finitely many bounded Borel windows. [PowerMomentParticipationAgreement.lean](NHBandPoisson/PowerMomentParticipationAgreement.lean) checks exact agreement at order two with the earlier participation mark and its variance-four Gaussian law.

[PeriodicGroupedFullPowerLimit.lean](NHBandPoisson/PeriodicGroupedFullPowerLimit.lean) allows several positive power orders on the same sampled eigenline. Within each rank the Gaussian covariance is the entrywise product of the spherical power covariance and the Gram matrix of normalized full block-mass power weights. When the geometry and this covariance converge jointly, the resulting fluctuation limit is the corresponding Gaussian mixture. Convergence of the geometry alone in a complete separable metric space guarantees such subsequences. Distinct rank vectors are independent conditional on the limiting covariance.

[CenteredSphericalEntropy.lean](NHBandPoisson/CenteredSphericalEntropy.lean) gives Gaussian fluctuations of the entropy deficit of complex spherical coordinates. At width W the exact mean is 1 + log W − H_W, with H_W the harmonic number. The square-root width Gaussian limit is the same with the exact mean or with 1 minus the Euler–Mascheroni constant. The variance is π²/3 − 3. [ExponentialEntropyVariance.lean](NHBandPoisson/ExponentialEntropyVariance.lean) evaluates it using the logistic law of the difference of two independent log-exponentials and a recurrence for tilted log moments.

[SphericalEntropySecondMoment.lean](NHBandPoisson/SphericalEntropySecondMoment.lean) gives the variance convergence and mean-square coupling needed for arbitrary unit-normalized block weights. [EigenlineSiteEntropyLimit.lean](NHBandPoisson/EigenlineSiteEntropyLimit.lean) applies this to sampled right eigenlines on rings and open chains under positive-probability conditioning on the eigenvalue and block masses. In the regime of Theorem 1.1 the whole-eigenline entropy deficit, after subtracting its block entropy deficit and 1 minus the Euler–Mascheroni constant, has a centered Gaussian limit at square-root dimension scale. [DelocalizedRawSiteEntropyLimit.lean](NHBandPoisson/DelocalizedRawSiteEntropyLimit.lean) removes the block term when the stronger scale N^(3/2) log(N) / W^2 → 0 holds. The delocalized results allow the same inverse-polynomial lower bound on the bulk selection probability as the site power limits.

[PeriodicFullEntropyPointProcess.lean](NHBandPoisson/PeriodicFullEntropyPointProcess.lean) gives the periodic Poisson limit with a whole-eigenline entropy fluctuation at every point. Each mark subtracts the block entropy deficit and the exact within-block entropy mean before normalization by the occupied block masses. The vague limit has independent Gaussian marks. The same marking law holds under positive-probability conditioning on the count vector of any finite family of bounded Borel windows.

[EntropyPowerScoreCovariance.lean](NHBandPoisson/EntropyPowerScoreCovariance.lean) evaluates the mixed covariance of the entropy and order-k power scores as k!((k + 1)H_k − 2k). For the participation score at order two this covariance equals 1.

[CenteredSphericalEntropyPowerFluctuations.lean](NHBandPoisson/CenteredSphericalEntropyPowerFluctuations.lean) gives the joint Gaussian limit of entropy and any finite family of power moments after subtracting their exact spherical means. [SphericalEntropyPowerMeanSquareCoupling.lean](NHBandPoisson/SphericalEntropyPowerMeanSquareCoupling.lean) gives a single mean-square coupling for the vector. [RandomProfileGaussianLimit.lean](NHBandPoisson/RandomProfileGaussianLimit.lean) passes a centered vector Gaussian approximation through random weight rows, multiplying each entry of the reference covariance by the corresponding weight overlap.

[EigenlineSiteEntropyPowerLimit.lean](NHBandPoisson/EigenlineSiteEntropyPowerLimit.lean) applies this joint approximation to actual sampled right eigenlines on rings and open chains. The limit retains the joint distribution of the observed geometry and the overlaps of the normalized mass powers. The covariance between the entropy and participation fluctuations is the sum of the cubed block masses divided by the product of the square roots of their second and fourth power sums.

[DelocalizedEigenlineEntropyPowerLimit.lean](NHBandPoisson/DelocalizedEigenlineEntropyPowerLimit.lean) applies Theorem 1.1 to the joint entropy and power fluctuations under inverse-polynomial bulk selection. The asymptotically flat profiles give the spherical covariance and the Gaussian vector is independent of the observed limiting geometry.

For finitely many selected periodic Poisson ranks, [PeriodicGroupedFullEntropyPowerLimit.lean](NHBandPoisson/PeriodicGroupedFullEntropyPowerLimit.lean) allows an entropy reading and any finite family of positive power readings assigned to those ranks, including the same eigenline. The joint limit includes correlations between entropy and powers on a rank. Convergence of the geometry alone in a complete separable metric space gives joint subsequences with the same geometric marginal. The Gaussian rank vectors are independent conditional on the limiting covariance.

[DelocalizedDimensionScaledSiteEntropyPowerLimit.lean](NHBandPoisson/DelocalizedDimensionScaledSiteEntropyPowerLimit.lean) gives the same joint Gaussian law at square-root dimension scale. Replacing the exact spherical means by their limits preserves the joint law with the block-profile correction. [RawSiteEntropyPowerLimit.lean](NHBandPoisson/RawSiteEntropyPowerLimit.lean) removes this correction simultaneously for entropy and all finitely many powers at the stronger scale N^(3/2) log(N) / W^2 → 0.

[PeriodicGroupedReindexedEntropyPowerSubsequence.lean](NHBandPoisson/PeriodicGroupedReindexedEntropyPowerSubsequence.lean) allows an entropy reading and arbitrarily many power readings at every selected rank. The covariance of the full block-mass weights governs the Gaussian vector at each rank. The limiting rank vectors are conditionally independent, with subsequences available under convergence of the geometry alone.

[PeriodicOrderedEntropyPowerSubsequence.lean](NHBandPoisson/PeriodicOrderedEntropyPowerSubsequence.lean) extends the mixed marks to the full ordered sequence. Joint weak convergence of the geometry and covariance array determines the limit. Geometry convergence alone gives subsequences by compactness of the covariance array. [PeriodicEntropyPowerPointProcess.lean](NHBandPoisson/PeriodicEntropyPowerPointProcess.lean) transfers this limit to the vague topology on marked Poisson point processes. Conditional on the limiting array, the ranks receive independent Gaussian vectors with the covariance prescribed at each rank.

[PeriodicCountConditionedEntropyPowerPointProcess.lean](NHBandPoisson/PeriodicCountConditionedEntropyPowerPointProcess.lean) includes counts in any finite family of bounded Borel windows in the joint observation. One subsequence then gives the vague Gaussian marking law for every event of that count vector with positive Poisson probability.

[SphericalEntropyExactVariance.lean](NHBandPoisson/SphericalEntropyExactVariance.lean) gives the entropy deficit variance at every positive width W. It is H_W^(2) − π²/6 + 2(π²/6 − 1)/(W + 1), where H_W^(2) is the sum of the inverse squares from 1 through W.

[SphericalEntropyPowerExactCovariance.lean](NHBandPoisson/SphericalEntropyPowerExactCovariance.lean) evaluates the exact finite-width covariance between entropy and each centered spherical power statistic. At order two, the square-root-width fluctuations have covariance W²(W − 1)/((W + 1)²(W + 2)). [SiteEntropyPowerExactCovariance.lean](NHBandPoisson/SiteEntropyPowerExactCovariance.lean) multiplies the finite-width covariance entries by the overlap of the full block-mass weight rows.

[OrderedEntropyPowerCovarianceFloor.lean](NHBandPoisson/OrderedEntropyPowerCovarianceFloor.lean) proves a uniform positive eigenvalue bound across all ranks and profiles for distinct power orders at least two. [OrderedEntropyPowerMarginalLaw.lean](NHBandPoisson/OrderedEntropyPowerMarginalLaw.lean) identifies each fixed scalar coordinate of the full ordered limit as an iid Gaussian marking independent of the geometry. Joint correlations between coordinates within a rank retain their profile dependence.

[PeriodicThresholdConditionedEntropyPowerPointProcess.lean](NHBandPoisson/PeriodicThresholdConditionedEntropyPowerPointProcess.lean) uses the same subsequence for every event formed from the Borel count vector and finitely many ordered mark thresholds, provided the limiting event has positive probability.

[OrderedGaussianMarkDensity.lean](NHBandPoisson/OrderedGaussianMarkDensity.lean) shows that each finite prefix of nondegenerate ordered Gaussian marks has exactly the null events of the geometry law times Lebesgue measure. [PeriodicPrefixConditionedEntropyPowerPointProcess.lean](NHBandPoisson/PeriodicPrefixConditionedEntropyPowerPointProcess.lean) applies that fact to count-dependent Borel selections of a finite prefix with Lebesgue-null boundaries. A limiting selection has positive probability precisely when at least one count vector of positive Poisson probability has a mark section of positive Lebesgue measure.

[OrderedProfileWindowMembershipLimit.lean](NHBandPoisson/OrderedProfileWindowMembershipLimit.lean) retains the individual spectral membership of every fixed rank in a countable family of prescribed bounded Borel windows. [PeriodicEntropyPowerRectangleCountLimit.lean](NHBandPoisson/PeriodicEntropyPowerRectangleCountLimit.lean) uses one covariance subsequence for joint weak convergence of the marked process and the counts of points passing any finite collection of mark tests with Lebesgue-null boundaries. The count law converges in total variation, and conditioning on each positive-probability event of the count vector preserves the vague limit.

[PeriodicEntropyPowerLaplaceLimit.lean](NHBandPoisson/PeriodicEntropyPowerLaplaceLimit.lean) gives the limiting marked Laplace functional as the expectation of a product of Gaussian integrals, one for each relevant rank. [PeriodicEntropyPowerRectangleLaplaceLimit.lean](NHBandPoisson/PeriodicEntropyPowerRectangleLaplaceLimit.lean) gives the analogous joint transform for counts in bounded Borel spectral windows with mark tests having Lebesgue-null boundaries. Each factor uses the full profile-dependent covariance at its rank.

[UnitaryHaarCoordinateCovariance.lean](NHBandPoisson/UnitaryHaarCoordinateCovariance.lean) calculates the exact covariance of two coordinate shares rotated by the same Haar matrix, for both equal and distinct rows. [ConditionedPairedEigenlineCoordinateCovariance.lean](NHBandPoisson/ConditionedPairedEigenlineCoordinateCovariance.lean) transfers it to pairs of selected eigenlines for the ring or open chain under positive-probability invariant conditioning. For the shares multiplied by W, the covariance is `(W r − 1)/(W + 1)` in the same row and `(1 − W r)/((W − 1)(W + 1))` in different rows, where `r` is the expected squared overlap of the two normalized block directions under the conditional law. [BlockProjectorDirectionOverlap.lean](NHBandPoisson/BlockProjectorDirectionOverlap.lean) computes this overlap from the two line projectors.

[UnitaryHaarPairSphereReadout.lean](NHBandPoisson/UnitaryHaarPairSphereReadout.lean) represents both same-row shares using one spherical vector. [GaussianPairedCoordinateNumerators.lean](NHBandPoisson/GaussianPairedCoordinateNumerators.lean) identifies the corresponding unnormalized coordinate and projection as a linear image of a pair of independent circular Gaussians.

### Joint same-row coordinate laws

[CanonicalScaledPairedShare.lean](NHBandPoisson/CanonicalScaledPairedShare.lean) proves that the finite-width scaled pair of same-row coordinate shares under a common Haar unitary depends on the two unit directions through their squared overlap `r`. [PairedShareOverlapKernelLimit.lean](NHBandPoisson/PairedShareOverlapKernelLimit.lean) identifies the limit jointly with any converging invariant geometry and overlap. Given the limiting geometry and overlap $(g,r)$, the two shares have law $(|Z_1|^2, |\sqrt r Z_1 + \sqrt{1-r} Z_2|^2)$ for independent standard circular Gaussians with mean squared modulus one.

[SelectedEigenlinePairedShareLimit.lean](NHBandPoisson/SelectedEigenlinePairedShareLimit.lean) applies this to selected left or right eigenlines in a common block chosen measurably from the invariant matrix data. [PeriodicPairedEigenlineShareLimit.lean](NHBandPoisson/PeriodicPairedEigenlineShareLimit.lean) establishes subsequential convergence for any two fixed radial ranks in the growing-width regime of Theorem 1.4, with the Poisson law as the marginal of the full ordered spectral sequence. The overlap law is kept as part of the limit. The closed theorem is `theorem1_4_periodicPairedEigenlineShareSubsequenceLaw`.

[PeriodicOrderedSpectralCountGeometry.lean](NHBandPoisson/PeriodicOrderedSpectralCountGeometry.lean) observes the ordered spectral sequence jointly with the counts in any finite family of bounded Borel windows. [PeriodicCountConditionedPairedShareLimit.lean](NHBandPoisson/PeriodicCountConditionedPairedShareLimit.lean) obtains one subsequence for every event of that count vector with positive limiting probability. The conditioned limit uses the same Gaussian-square kernel with the geometry and overlap drawn from their conditioned joint law. The closed theorem is `theorem1_4_periodicCountConditionedPairedShareSubsequenceLaw`.

[SelectedEigenlinePairedShareFamilyLaw.lean](NHBandPoisson/SelectedEigenlinePairedShareFamilyLaw.lean) proves the finite product of exact pair kernels when the chosen blocks are almost surely distinct. Each pair can use its own two left or right radial ranks and row. [PeriodicPairedEigenlineShareFamilyLimit.lean](NHBandPoisson/PeriodicPairedEigenlineShareFamilyLimit.lean) gives one joint subsequence for the geometry of the ordered spectrum, counts in any prescribed finite family of bounded Borel windows, and the entire vector of overlaps. Conditional on the limiting geometry and overlaps, different blocks use independent Gaussian pairs and each block uses its own overlap. The closed theorem is `theorem1_4_periodicPairedEigenlineShareFamilySubsequenceLaw`.

The finite product approximation also has an event-wise variation bound by the probability that two selected block indices coincide. [PeriodicCountConditionedPairedShareFamilyLimit.lean](NHBandPoisson/PeriodicCountConditionedPairedShareFamilyLimit.lean) therefore requires only that the collision probability tend to zero. Its common subsequence is valid under every event of the observed count vector with positive Poisson probability. The closed result is `theorem1_4_periodicCountConditionedPairedShareFamilySubsequenceLaw`.

[PairedGaussianSquareLaplace.lean](NHBandPoisson/PairedGaussianSquareLaplace.lean) evaluates the joint Laplace factor of a limiting pair with squared overlap $r$. At nonnegative parameters $s,t$ it equals $1/(1+s+t+(1-r)st)$. [PairedShareFamilyLaplace.lean](NHBandPoisson/PairedShareFamilyLaplace.lean) proves the corresponding product formula for a family, integrated against the joint geometry and overlap law. The same formula applies to the conditioned limits using their conditioned overlap law.

[ConditionedPairedEigenlineShareLaw.lean](NHBandPoisson/ConditionedPairedEigenlineShareLaw.lean) proves the exact finite-width same-row kernel for either the ring or open chain under any positive-probability invariant conditioning event. It also gives the growing-width joint limit when the conditional geometry and overlap law converges.

### A common row of one block for several eigenlines

[ComplexProjectionGram.lean](NHBandPoisson/ComplexProjectionGram.lean) identifies the real covariance of a family of circular-Gaussian projections from the full complex Gram matrix. [NormalizedBlockProjectorDirection.lean](NHBandPoisson/NormalizedBlockProjectorDirection.lean) reads measurable unit directions in positive blocks from the line projectors. Their chosen phases cancel when taking squared moduli. [SelectedSameRowEigenlineShareLimit.lean](NHBandPoisson/SelectedSameRowEigenlineShareLimit.lean) gives a joint subsequential limit for the scaled shares of any finite number of left or right eigenlines read in one common row of an invariantly selected block.

[PeriodicCountConditionedSameRowShareLimit.lean](NHBandPoisson/PeriodicCountConditionedSameRowShareLimit.lean) gives the ordered Poisson spectral marginal and the joint counts in finitely many bounded Borel windows. The limiting marks are squared moduli of a centered Gaussian with the realified Gram covariance drawn from its joint limit with the observed geometry. One subsequence works under every positive Poisson count event. The closed theorem is `theorem1_4_periodicCountConditionedSameRowShareSubsequenceLaw`.

[SelectedSharedBlockEigenlineShares.lean](NHBandPoisson/SelectedSharedBlockEigenlineShares.lean) allows an invariantly chosen block for each mark and one row index per block. [SharedBlockComplexGram.lean](NHBandPoisson/SharedBlockComplexGram.lean) computes the Gram entries using the chosen block directions. Entries vanish for selections in different blocks, and selections in the same block use their full complex Gram entries. Block choices can coincide with any probability.

[PeriodicCountConditionedBlockCoincidenceShareLimit.lean](NHBandPoisson/PeriodicCountConditionedBlockCoincidenceShareLimit.lean) retains the full matrix of block coincidences jointly with the ordered Poisson points and Borel window counts. The limiting Gaussian covariance vanishes between marks whose blocks differ in that coincidence matrix. All positive count events use the same subsequence. The closed theorem is `theorem1_4_periodicCountConditionedBlockCoincidenceShareSubsequenceLaw`.

[GaussianQuadraticDeterminantLaplace.lean](NHBandPoisson/GaussianQuadraticDeterminantLaplace.lean) derives the reciprocal square-root determinant for a real Gaussian quadratic form, including singular positive semidefinite forms. For the realified complex Gram covariance, [ComplexGramLimitLaplace.lean](NHBandPoisson/ComplexGramLimitLaplace.lean) writes the factor as $1/\det(I+DG)$, where $G$ is the reconstructed complex Gram matrix and $D$ is diagonal with the nonnegative Laplace weights. The determinant is positive real. [PeriodicBlockCoincidenceGramLaplaceLimit.lean](NHBandPoisson/PeriodicBlockCoincidenceGramLaplaceLimit.lean) integrates this factor over the joint Poisson geometry, block coincidences, and Gram data, including under every positive window-count event. The closed theorem is `theorem1_4_periodicCountConditionedBlockCoincidenceGramLaplaceSubsequenceLaw`.

### Projections from distinct Haar rows

[GaussianRowFrameHaarLaw.lean](NHBandPoisson/GaussianRowFrameHaarLaw.lean) proves that polar normalization of a rectangular matrix with iid circular Gaussian entries gives the selected row frame of a Haar unitary. The row Gram matrix is almost surely nonsingular when the row indices admit an embedding into the column indices. [PolarRowFactorConcentration.lean](NHBandPoisson/PolarRowFactorConcentration.lean) shows that the inverse square root of the column-averaged row Gram matrix tends to the identity in probability as the width grows.

[HaarProjectionRowsLimit.lean](NHBandPoisson/HaarProjectionRowsLimit.lean) applies this representation to any finite family of directions and any fixed number of distinct rows. If the direction covariance has a joint weak limit with the geometry, the projections scaled by the square root of the width converge to centered complex Gaussian rows, independent conditional on that geometry and covariance. Every row uses the same limiting covariance.

[HaarScaledSubmatrixGaussianLimit.lean](NHBandPoisson/HaarScaledSubmatrixGaussianLimit.lean) gives joint convergence of any fixed rectangular submatrix of a Haar unitary, multiplied by the square root of the width, to iid standard circular Gaussian entries. The row and column embeddings may vary with the width.

### Several rows of selected eigenline blocks

[PeriodicCountConditionedMultiRowShareLimit.lean](NHBandPoisson/PeriodicCountConditionedMultiRowShareLimit.lean) gives the joint squared-modulus limits for several rows of one invariantly selected block. [PeriodicCountConditionedBlockCoincidenceMultiRowLimit.lean](NHBandPoisson/PeriodicCountConditionedBlockCoincidenceMultiRowLimit.lean) allows each eigenline to select its own block and each block to use its own embedding of the finite row set. The joint observation retains the full ordered Poisson spectral sequence, the Borel window counts, and the block-coincidence matrix. Given this observation and the limiting Gram matrix, different rows are independent. In a common row the Gram entries can correlate eigenlines in the same block, and entries connecting different blocks vanish.

[PeriodicBlockCoincidenceMultiRowGramLaplaceLimit.lean](NHBandPoisson/PeriodicBlockCoincidenceMultiRowGramLaplaceLimit.lean) gives the product of the reciprocal complex Gram determinants, one per row with its own nonnegative weights. [PeriodicCountConditionedBlockCoincidenceOrderedRowsLimit.lean](NHBandPoisson/PeriodicCountConditionedBlockCoincidenceOrderedRowsLimit.lean) gives weak convergence for the full row sequence in the product topology, with zeros for row indices absent at a finite width. A common subsequence works for every conditioning event of positive Poisson window-count probability. The closed theorem is `theorem1_4_periodicCountConditionedBlockCoincidenceOrderedRowsSubsequenceLaw`.

### Thresholds on eigenline rows

[UnitComplexGramLimitSupport.lean](NHBandPoisson/UnitComplexGramLimitSupport.lean) preserves unit diagonal under weak limits of normalized direction families. [UnitGramOrderedMarginalLaw.lean](NHBandPoisson/UnitGramOrderedMarginalLaw.lean) gives each eigenline's entire limiting row sequence as iid standard exponentials independent of the observed geometry. The result allows singular joint Gram matrices. [EigenlineRowBernoulliThresholdLaw.lean](NHBandPoisson/EigenlineRowBernoulliThresholdLaw.lean) gives the product Bernoulli threshold law for distinct rows of a single eigenline. At threshold $d$ its success probability is $e^{-\max(d,0)}$.

[PeriodicThresholdConditionedEigenlineRowsLimit.lean](NHBandPoisson/PeriodicThresholdConditionedEigenlineRowsLimit.lean) gives total variation convergence of the joint label consisting of the Borel spectral window counts and any finite family of row threshold tests. Every event of positive limiting label probability has positive probability for all sufficiently large indices on the same subsequence. Conditioning on each such event preserves joint weak convergence to the conditioned limiting law. The closed theorem is `theorem1_4_periodicThresholdConditionedEigenlineRowsSubsequenceLaw`.

### Ordered spectra and eigenline rows for the open chain

[RingOpenOrderedSpectralCoupling.lean](NHBandPoisson/RingOpenOrderedSpectralCoupling.lean) gives almost-sure convergence of both radially ordered spectra to the same Poisson sample on the coupling that deletes the periodic wraparound blocks. Stability of each rank uses the radial gaps immediately around that rank. [OpenOrderedSpectralCountGeometry.lean](NHBandPoisson/OpenOrderedSpectralCountGeometry.lean) uses the vanishing probability of a count disagreement to preserve joint convergence with the counts in any finite family of bounded Borel windows.

[OpenCountConditionedBlockCoincidenceOrderedRowsLimit.lean](NHBandPoisson/OpenCountConditionedBlockCoincidenceOrderedRowsLimit.lean) gives the full ordered row sequence for selected open-chain eigenlines with the Poisson spectrum, Borel counts, and block coincidences. The limiting unit-diagonal Gram matrix can be singular. [OpenThresholdConditionedEigenlineRowsLimit.lean](NHBandPoisson/OpenThresholdConditionedEigenlineRowsLimit.lean) gives total variation convergence of the joint count and threshold labels and conditional weak convergence under every event of positive limiting label probability. The closed theorem is `proposition5_3_openThresholdConditionedEigenlineRowsSubsequenceLaw`.

### Ordered spectra and window labels at separated centers

[CountableSeparatedRingOpenAlmostSureOrderedSpectra.lean](NHBandPoisson/CountableSeparatedRingOpenAlmostSureOrderedSpectra.lean) couples the original ring and its wraparound deletion simultaneously to a family of independent Poisson samples, one per center. At each center the entire radial spectrum converges almost surely for both ensembles on the same coupling. The result includes common-scale unfolding and unfolding by the local limiting density.

[SeparatedOrderedBorelCountCoupling.lean](NHBandPoisson/SeparatedOrderedBorelCountCoupling.lean) couples either ensemble to independent Poisson samples at countably many separating centers, with almost-sure convergence of radially ordered spectra and countably many prescribed bounded Borel counts per center at the common unfolding scale. Windows within a center may overlap.

[SeparatedThresholdConditionedEigenlineRowsLimit.lean](NHBandPoisson/SeparatedThresholdConditionedEigenlineRowsLimit.lean) allows a separate center and radial rank for each selected left or right eigenline. Along a subsequence for either ensemble, the joint law includes all the ordered spectra, all the prescribed counts, block coincidences, and the entire ordered row sequence of the selected lines. The row limit retains the block-supported complex Gram matrix. Finite joint count and threshold labels converge in total variation, and conditioning on any positive limiting label event preserves joint weak convergence.

[SeparatedRingOpenOrderedBorelCountCoupling.lean](NHBandPoisson/SeparatedRingOpenOrderedBorelCountCoupling.lean) puts both ensembles on the same wraparound-deletion coupling with the countably many windows and their radially ordered spectra. The two views at any given center converge almost surely to the same spectrum and counts. At different centers the Poisson samples are independent. The closed theorem is `proposition5_3_ringOpenSeparatedBorelCountCoupling`.

[SeparatedRingOpenThresholdConditionedEigenlineRowsLimit.lean](NHBandPoisson/SeparatedRingOpenThresholdConditionedEigenlineRowsLimit.lean) allows each selected left or right eigenline and each count label to choose the ring or open view independently. The subsequential limit retains both spectra, all counts, block coincidences, and the common-block Gram dependence across the views. Finite count and row threshold labels converge in total variation and allow conditioning on any event with positive limiting probability. The closed theorem is `proposition5_3_ringOpenSeparatedThresholdConditionedEigenlineRowsSubsequenceLaw`.

### Eigenline rows in distinct blocks

[SeparatedRingOpenDistinctBlockEigenlineRowsLimit.lean](NHBandPoisson/SeparatedRingOpenDistinctBlockEigenlineRowsLimit.lean) gives full-sequence convergence when the selected eigenline blocks are distinct with probability tending to one. Every limiting row coordinate is standard exponential. The coordinates are mutually independent and independent of the full joint spectral geometry. The result applies to selections across centers, orientations, and the ring and open views. The closed theorem is `proposition5_3_ringOpenSeparatedDistinctBlockEigenlineRowsLaw`.

[IndependentEigenlineRowThresholds.lean](NHBandPoisson/IndependentEigenlineRowThresholds.lean) gives the exact joint product law of counts and thresholds when the tests refer to distinct row and eigenline coordinates. Each threshold at $d$ has success probability $e^{-\max(d,0)}$. The full-sequence convergence of finite count and threshold labels in total variation also covers repeated coordinates.

### Joint unfolding at common and local density scales

[SeparatedRingOpenBothScaleOrderedBorelCountCoupling.lean](NHBandPoisson/SeparatedRingOpenBothScaleOrderedBorelCountCoupling.lean) strengthens the joint coupling to include the common unfolding factor and the local factor computed at each center. On the same coupling, both views at both scales converge almost surely to the same ordered sample and all prescribed Borel counts at each center. A count at a fixed bounded Borel window agrees eventually across the two scales almost surely on this coupling. [SeparatedRingOpenBothScaleOrderedBorelCountGeometryLaw.lean](NHBandPoisson/SeparatedRingOpenBothScaleOrderedBorelCountGeometryLaw.lean) gives the corresponding joint weak convergence. The closed coupling is `proposition5_3_ringOpenSeparatedBothScaleBorelCountCoupling`.

[SeparatedRingOpenBothScaleThresholdConditionedEigenlineRowsLimit.lean](NHBandPoisson/SeparatedRingOpenBothScaleThresholdConditionedEigenlineRowsLimit.lean) retains both unfolding scales in the joint spectral and eigenline row limit. Each radial eigenline may use its center's limiting density, and each selected count can use either scale and either ensemble. [SeparatedRingOpenBothScaleDistinctBlockEigenlineRowsLimit.lean](NHBandPoisson/SeparatedRingOpenBothScaleDistinctBlockEigenlineRowsLimit.lean) gives full-sequence convergence to independent exponential rows when collisions of the selected blocks have vanishing probability. Both theorems include total variation convergence and conditional weak convergence for finite count and threshold labels.

### Full point configurations and Borel membership of individual ranks

[PlanarVaguePolish.lean](NHBandPoisson/PlanarVaguePolish.lean) proves that the rational test-integral coordinates have closed range. Their radius cutoffs give local mass bounds, and compact test approximation gives a positive linear functional represented by a locally finite measure. The vague topology is therefore completely metrizable as well as second countable.

[SeparatedRingOpenBothScaleSpectralGeometryLaw.lean](NHBandPoisson/SeparatedRingOpenBothScaleSpectralGeometryLaw.lean) retains the whole vague point configuration jointly with the radial sequence and prescribed bounded Borel counts at each center and scale. All four views converge on the same coupling to one Poisson sample per center. [SeparatedRingOpenBothScaleSpectralEigenlineRowsLimit.lean](NHBandPoisson/SeparatedRingOpenBothScaleSpectralEigenlineRowsLimit.lean) includes those configurations in the limiting eigenline row law.

[SeparatedRingOpenBothScaleRankMembershipCoupling.lean](NHBandPoisson/SeparatedRingOpenBothScaleRankMembershipCoupling.lean) adds countably many arbitrary Borel membership tests for each individual rank. A rational radial shell isolates the limiting point, and the count in the intersection of the shell with the test set identifies its membership. [SeparatedRingOpenBothScaleRankMembershipEigenlineRowsLimit.lean](NHBandPoisson/SeparatedRingOpenBothScaleRankMembershipEigenlineRowsLimit.lean) gives total variation convergence of the joint finite count, rank membership, and row threshold labels, with conditional weak convergence on every event of positive limiting label probability.

### Explicit densities for ranked Poisson points

[PoissonJointRadialArrivalDensity.lean](NHBandPoisson/PoissonJointRadialArrivalDensity.lean) gives the joint density of the first $k+1$ radial-area arrivals as $e^{-t_k}$ on $0\le t_0\le\cdots\le t_k$. [PoissonOrderedPlanePrefixDensity.lean](NHBandPoisson/PoissonOrderedPlanePrefixDensity.lean) gives the joint planar density $e^{-\pi |z_k|^2}$ on $|z_0|\le\cdots\le|z_k|$. [PoissonPlaneRankDensity.lean](NHBandPoisson/PoissonPlaneRankDensity.lean) gives each rank $q$ the planar density $e^{-\pi |z|^2}(\pi |z|^2)^q/q!$. Rank zero is circular Gaussian with real and imaginary variances $1/(2\pi)$.

[SeparatedPoissonPlanePrefixDensities.lean](NHBandPoisson/SeparatedPoissonPlanePrefixDensities.lean) factors the ranked prefix laws across any finite family of separated centers, with possibly different prefix lengths. [SeparatedNearestPointEventLimit.lean](NHBandPoisson/SeparatedNearestPointEventLimit.lean) gives the resulting limit for the probability that one chosen rank per center belongs to a prescribed Borel set. It allows any rank, either ensemble, either scale, and arbitrary Borel sets. [SeparatedRingOpenRankLabelLaw.lean](NHBandPoisson/SeparatedRingOpenRankLabelLaw.lean) gives full-sequence total variation for finite families of count and membership labels and conditional weak convergence of the spectral geometry on each positive limiting event. These spectral statements include constant block widths.

### Complex entries of the normalized block projectors

[NormalizedEigenlineProjectorEntries.lean](NHBandPoisson/NormalizedEigenlineProjectorEntries.lean) restricts each line projector to its selected block and divides by the mass of that block. This observable is invariant under the vector phase. [OrderedRingOpenEigenlineProjectorRowsLimit.lean](NHBandPoisson/OrderedRingOpenEigenlineProjectorRowsLimit.lean) gives the exact Haar law for the width-scaled entries, padded by zeros outside the block, and the weak limit of the entire ordered array when the Gram law converges. Each limiting entry array is the outer product of complex Gaussian rows for that selected line. The shared block Gram retains dependence between lines and between the two matrix views.

[SeparatedRingOpenRankMembershipEigenlineProjectorLimit.lean](NHBandPoisson/SeparatedRingOpenRankMembershipEigenlineProjectorLimit.lean) gives one subsequence with these projector marks jointly with the full spectral geometry, both scales and both matrix views. The exact real diagonal readout recovers the scaled coordinate shares. Finite count, rank membership and real diagonal threshold labels converge in total variation, with conditional weak convergence of the whole projector array on every event of positive limiting label probability. The closed theorem is `proposition5_3_ringOpenSeparatedRankMembershipEigenlineProjectorSubsequenceLaw`.

[OrderedEigenlineProjectorMarginal.lean](NHBandPoisson/OrderedEigenlineProjectorMarginal.lean) identifies the entire limiting projector of any one selected line with the outer product of iid circular Gaussian rows, independently of the spectral geometry. Both parts of every off-diagonal entry are atomless. [OrderedEigenlineProjectorThresholds.lean](NHBandPoisson/OrderedEigenlineProjectorThresholds.lean) includes strict thresholds on either off-diagonal part and on the real diagonal in the same total variation and conditional weak limits. The closed theorem is `proposition5_3_ringOpenSeparatedRankMembershipEigenlineProjectorEntryThresholdSubsequenceLaw`.

[CircularGaussianProductComponentLaw.lean](NHBandPoisson/CircularGaussianProductComponentLaw.lean) identifies each real or imaginary off-diagonal entry with half the difference of two independent unit exponentials. Its upper tail at $t\ge 0$ is $e^{-2t}/2$, and at $t<0$ it is $1-e^{2t}/2$. [OrderedEigenlineProjectorComponentLimit.lean](NHBandPoisson/OrderedEigenlineProjectorComponentLimit.lean) gives the product of this tail and any prescribed discrete spectral event probability in the joint limit.

[SeparatedRingOpenRankMembershipDistinctBlockEigenlineProjectorLimit.lean](NHBandPoisson/SeparatedRingOpenRankMembershipDistinctBlockEigenlineProjectorLimit.lean) gives full-sequence convergence with the full spectral geometry when selected blocks collide with probability tending to zero. Each selected line's projector is generated from its own iid Gaussian row sequence independently of the other lines and the spectral geometry. The threshold and rank membership conditionings also hold along the full sequence. The closed theorem is `proposition5_3_ringOpenSeparatedRankMembershipDistinctBlockEigenlineProjectorLaw`.

[IndependentEigenlineProjectorFactorization.lean](NHBandPoisson/IndependentEigenlineProjectorFactorization.lean) gives a product law over the entire limiting projector of each line and allows arbitrary separate measurable readouts. [IndependentEigenlineProjectorThresholdBernoulli.lean](NHBandPoisson/IndependentEigenlineProjectorThresholdBernoulli.lean) gives an explicit product of Bernoulli laws for a single strict threshold on each distinct selected line. The real diagonal parameter is $e^{-\max(t,0)}$, and each off-diagonal component uses the signed tail above.

### Fixed-width normalized projectors

[FixedWidthRingOpenEigenlineProjectorLaw.lean](NHBandPoisson/FixedWidthRingOpenEigenlineProjectorLaw.lean) gives the exact joint projector law at every positive width, including width one. A representative of each selected block lets the law use a fixed finite number of independent Haar unitaries, even as the number of blocks grows. Lines in the same block share their unitary. [FixedWidthEigenlineProjectorMarginal.lean](NHBandPoisson/FixedWidthEigenlineProjectorMarginal.lean) identifies each individual line projector as the width-scaled outer product of a uniform unit vector independently of the spectral geometry, already at finite size.

[SeparatedRingOpenFixedWidthEigenlineProjectorLimit.lean](NHBandPoisson/SeparatedRingOpenFixedWidthEigenlineProjectorLimit.lean) gives the full-sequence single-line limit on the coupled Poisson geometry and a joint subsequential limit for several lines retaining the selected block partition and the unit directions. Both matrix views and both unfolding scales are included. The closed theorem is `proposition5_3_ringOpenSeparatedRankMembershipFixedWidthEigenlineProjectorSubsequenceLaw`.

[SphericalProjectorEntryTail.lean](NHBandPoisson/SphericalProjectorEntryTail.lean) gives the full signed tail for either off-diagonal component at width $W$. For $0\le t<W/2$ it equals $(1-2t/W)^{W-1}/2$, and it vanishes for $t\ge W/2$. The two parts have the same symmetric, atomless law. [SphericalProjectorDiagonalLaw.lean](NHBandPoisson/SphericalProjectorDiagonalLaw.lean) gives the real diagonal tail $(1-t/W)^{W-1}$ for $0\le t<W$ and atomlessness when $W\ge 2$.

[SeparatedRingOpenFixedWidthProjectorThresholdLimit.lean](NHBandPoisson/SeparatedRingOpenFixedWidthProjectorThresholdLimit.lean) gives total variation convergence of finite count, membership, and projector entry threshold labels at fixed width $W\ge 2$. Conditioning on any positive limiting label event preserves joint weak convergence of all the projector entries and the full spectral geometry. The closed theorem is `proposition5_3_ringOpenSeparatedRankMembershipFixedWidthProjectorThresholdSubsequenceLaw`.

[SeparatedRingOpenFixedWidthSingleProjectorBorelLaw.lean](NHBandPoisson/SeparatedRingOpenFixedWidthSingleProjectorBorelLaw.lean) combines the spectral labels with arbitrary Borel membership tests of a single full projector at every fixed positive width. Exact independence at finite size makes these label and conditional limits hold along the whole sequence. [FixedWidthDistinctBlockProjectorVariation.lean](NHBandPoisson/FixedWidthDistinctBlockProjectorVariation.lean) bounds the error in every joint event probability for a projector family by the probability of a selected block collision. When that probability tends to zero, [SeparatedRingOpenFixedWidthDistinctProjectorBorelLaw.lean](NHBandPoisson/SeparatedRingOpenFixedWidthDistinctProjectorBorelLaw.lean) gives the full-sequence independent spherical projector family law, including arbitrary Borel label tests on the whole family and conditional weak limits. The closed theorems are `proposition5_3_ringOpenSeparatedRankMembershipFixedWidthSingleProjectorBorelLaw` and `proposition5_3_ringOpenSeparatedRankMembershipFixedWidthDistinctProjectorBorelLaw`.

### Poisson limits at clustered centers

[ClusteredRingOpenPoissonCoupling.lean](NHBandPoisson/ClusteredRingOpenPoissonCoupling.lean) gives a full-sequence coupling for countably many separated anchors with countably many fixed offsets around each anchor. Each anchor carries one unit-intensity planar Poisson sample. At unfolded offset $d$, the limit consists of its points shifted by $-d$. The samples at distinct anchors are independent.

[MovingClusteredPoissonGeometry.lean](NHBandPoisson/MovingClusteredPoissonGeometry.lean) permits offsets converging to $d$ and includes both common and center-specific unfolding. [MovingClusteredRingOpenPoissonCoupling.lean](NHBandPoisson/MovingClusteredRingOpenPoissonCoupling.lean) gives almost-sure joint vague convergence and eventual agreement for every prescribed bounded Borel count. The finite ring and open matrices retain the joint law given by wraparound deletion. The closed theorems are `proposition5_3_ringOpenMovingClusteredSpectralGeometryLaw` and `proposition5_3_ringOpenMovingClusteredVagueBorelCountCoupling`.

[ClusteredPoissonCountVectorLaw.lean](NHBandPoisson/ClusteredPoissonCountVectorLaw.lean) gives the exact joint count law for finite selections of windows. Translate the chosen windows back to their anchors. Each anchor has independent Poisson counts on the disjoint regions defined by window membership, with rates given by planar area. Summing the regions belonging to a window gives its count. Distinct anchors have independent count vectors. The finite count labels converge in total variation. Every event of positive limiting label probability preserves weak convergence of the joint geometry under conditioning.

[ClusteredPoissonCountCovariance.lean](NHBandPoisson/ClusteredPoissonCountCovariance.lean) gives a pairwise covariance formula for the limiting counts. Two windows at one anchor have covariance equal to the area of their intersection after translation to the anchor. Counts at distinct anchors have zero covariance.

[PoissonTranslatedRadialOrder.lean](NHBandPoisson/PoissonTranslatedRadialOrder.lean) gives the measurable radial ordering at every prescribed offset in a cluster. [FiniteRankedReadoutVagueLimit.lean](NHBandPoisson/FiniteRankedReadoutVagueLimit.lean) derives convergence of each fixed rank from vague convergence to a simple configuration with distinct radii. [MovingClusteredRankMembershipCoupling.lean](NHBandPoisson/MovingClusteredRankMembershipCoupling.lean) adds all radial ranks and eventual agreement of prescribed Borel rank memberships to the moving-center coupling. Each center orders its own translated view of the shared Poisson configuration. The closed theorem is `proposition5_3_ringOpenMovingClusteredRankMembershipCoupling`.

[PoissonTranslatedRadialLaw.lean](NHBandPoisson/PoissonTranslatedRadialLaw.lean) identifies the marginal law of every translated ordered sequence by stationarity and uniqueness of the radial enumeration. Its finite prefixes have the same explicit density as the prefixes at the origin.

[MovingClusteredRankCoincidenceCoupling.lean](NHBandPoisson/MovingClusteredRankCoincidenceCoupling.lean) compares selected ranks at nearby centers in the common anchor coordinates, within either matrix view. Two selected eigenvalues eventually coincide exactly if the two limiting selections identify the same Poisson atom. [ClusteredRankCoincidenceLabels.lean](NHBandPoisson/ClusteredRankCoincidenceLabels.lean) gives total variation convergence of any finite family of these labels and conditional weak convergence of the full ranked spectral geometry on each positive limiting label event. The closed coupling theorem is `proposition5_3_ringOpenMovingClusteredRankCoincidenceCoupling`.

[MovingClusteredNearestCoincidenceLimit.lean](NHBandPoisson/MovingClusteredNearestCoincidenceLimit.lean) gives the limiting probability that two nearby centers select the same nearest eigenvalue, for the ring and its open-chain deletion. [PoissonNearestAtomDistanceProfile.lean](NHBandPoisson/PoissonNearestAtomDistanceProfile.lean) identifies it as a universal function of the distance between the limiting offsets. The function is continuous, equals one at zero, lies strictly between zero and one at every positive distance, and tends to zero at infinity. [PoissonNearestAtomDistanceMonotonicity.lean](NHBandPoisson/PoissonNearestAtomDistanceMonotonicity.lean) proves it is nonincreasing. [PoissonNearestAtomCoincidenceBounds.lean](NHBandPoisson/PoissonNearestAtomCoincidenceBounds.lean) gives explicit disk-count bounds. The closed theorem is `proposition5_3_ringOpenMovingClusteredNearestCoincidenceProbability`.

[FinitePoissonExclusionFormula.lean](NHBandPoisson/FinitePoissonExclusionFormula.lean) calculates the expected number of candidates with no forbidden competitor for a finite Poisson configuration. [PoissonSharedNearestDensity.lean](NHBandPoisson/PoissonSharedNearestDensity.lean) applies it to the shared nearest location for centers $a$ and $b$. The measure of a Borel set of shared locations has density
$$
u \longmapsto \exp\!\left(-\operatorname{Area}\bigl(B(a,|u-a|)\cup B(b,|u-b|)\bigr)\right).
$$
Its integral is the coincidence probability. [PoissonSharedNearestPositionLaw.lean](NHBandPoisson/PoissonSharedNearestPositionLaw.lean) normalizes this density to give the conditional location law. The closed eigenvalue limit with the exact integral is `proposition5_3_ringOpenMovingClusteredNearestCoincidenceIntegral`.

[SharedNearestGaussianBounds.lean](NHBandPoisson/SharedNearestGaussianBounds.lean) gives two-sided Gaussian bounds, and [NearestAtomDistanceLogAsymptotic.lean](NHBandPoisson/NearestAtomDistanceLogAsymptotic.lean) gives the logarithmic rate $\log p(r)/r^2\to-\pi/2$. [NearestAtomDistanceSharpAsymptotic.lean](NHBandPoisson/NearestAtomDistanceSharpAsymptotic.lean) gives the prefactor $e^{\pi r^2/2}p(r)\to 1/2$. In midpoint coordinates, the overlap of the two disks vanishes pointwise as separation grows and the integrands have an integrable Gaussian bound. [SharedNearestConditionalGaussianLimit.lean](NHBandPoisson/SharedNearestConditionalGaussianLimit.lean) gives total variation convergence of the shared location relative to the midpoint, conditional on a coincidence, to a centered circular Gaussian with variance $1/(4\pi)$ per real component.

[SharedNearestQuantitativeAsymptotic.lean](NHBandPoisson/SharedNearestQuantitativeAsymptotic.lean) bounds the prefactor error by $0\le e^{\pi r^2/2}p(r)-1/2\le 3/(\pi r)$ for $r>0$. [SharedNearestConditionalGaussianRate.lean](NHBandPoisson/SharedNearestConditionalGaussianRate.lean) bounds the conditional Gaussian error by $6/(\pi r)$ uniformly over all Borel events. [SharedNearestDistanceStrictMonotonicity.lean](NHBandPoisson/SharedNearestDistanceStrictMonotonicity.lean) proves that the coincidence probability strictly decreases with distance.

[PoissonSharedNearestFamilyDensity.lean](NHBandPoisson/PoissonSharedNearestFamilyDensity.lean) extends the shared position formula to any bounded countable family of centers, with one competitor disk per center. [SharedNearestClosedConvexHull.lean](NHBandPoisson/SharedNearestClosedConvexHull.lean) proves that the disk union and hence the shared position law depend only on the closed convex hull of the centers. For a finite family of moving centers, [MovingClusteredNearestFamilyLimit.lean](NHBandPoisson/MovingClusteredNearestFamilyLimit.lean) gives this exact integral as the limiting common-nearest-eigenvalue probability in either matrix view. The closed theorem is `proposition5_3_ringOpenMovingClusteredNearestFamilyCoincidenceProbability`.

[PoissonSharedNearestFamilyPositionLaw.lean](NHBandPoisson/PoissonSharedNearestFamilyPositionLaw.lean) gives the normalized shared location density for a bounded countable family. [MovingClusteredSharedNearestPositionLimit.lean](NHBandPoisson/MovingClusteredSharedNearestPositionLimit.lean) proves that the anchor-relative conditional eigenvalue position converges weakly to this law for finite families of moving centers. The conditioning event has positive probability for all sufficiently large matrices. The closed theorem is `proposition5_3_ringOpenMovingClusteredSharedNearestPositionConditionedLaw`.

[FinitePoissonPairExclusionFormula.lean](NHBandPoisson/FinitePoissonPairExclusionFormula.lean) computes the expected number of eligible ordered pairs of distinct active labels with no forbidden competitor. The intensity product comes from the second factorial generating function of the Poisson count.

[PoissonNearestPairJointLaw.lean](NHBandPoisson/PoissonNearestPairJointLaw.lean) gives the two-center joint law on the entire product plane. Its diagonal part sends a shared location $u$ to $(u,u)$ with the shared position density. Its other part has product-area density
$$
\mathbf{1}_{\{|u-a|<|v-a|,\ |v-b|<|u-b|\}}\,
  \exp\!\left(-\operatorname{Area}\bigl(B(a,|u-a|)\cup B(b,|v-b|)\bigr)\right).
$$
[MovingClusteredNearestPairLimit.lean](NHBandPoisson/MovingClusteredNearestPairLimit.lean) proves that the unfolded nearest-eigenvalue pair converges weakly to this law at two moving offsets within one cluster. When the limiting offsets are distinct, the event of distinct selected eigenvalues has positive probability eventually, and the conditional pair limit is the normalized product-area density. The closed theorem is `proposition5_3_ringOpenMovingClusteredNearestPairLaw`.

[PoissonNearestPartitionLaw.lean](NHBandPoisson/PoissonNearestPartitionLaw.lean) gives the exact law for any prescribed partition of a finite family of centers by equality of their nearest atoms. Each group has one position variable. On the open set where every center is strictly closer to its assigned position than to the other group positions, the density is the exponential of the negative area of the union of all its competitor disks. The probability of the partition is positive exactly when this open set is nonempty. [PoissonNearestFamilyJointLaw.lean](NHBandPoisson/PoissonNearestFamilyJointLaw.lean) sends each group's position to all the centers in that group and sums these measures over the finite set of partitions.

[MovingClusteredNearestFamilyJointLimit.lean](NHBandPoisson/MovingClusteredNearestFamilyJointLimit.lean) gives weak convergence of the finite nearest-eigenvalue array in either matrix view and convergence of the probability of each partition. Each feasible partition has positive probability for all sufficiently large matrices. The conditional array converges to the corresponding normalized Poisson measure. The closed theorem is `proposition5_3_ringOpenMovingClusteredNearestFamilyJointLaw`.

The density for a prescribed partition into finitely many groups also holds for bounded countable center families. [NearestPartitionConvexHull.lean](NHBandPoisson/NearestPartitionConvexHull.lean) shows that the density depends only on the convex hull within each group, and positive probability for a finite family requires pairwise disjoint hulls. [NearestTwoGroupConvexSeparation.lean](NHBandPoisson/NearestTwoGroupConvexSeparation.lean) gives sufficiency for two groups of a finite family. A strictly separating line can be realized as the perpendicular bisector of their candidate positions.

[PoissonBoundedNearestRange.lean](NHBandPoisson/PoissonBoundedNearestRange.lean) proves that bounded countable center families select only finitely many distinct atoms almost surely. If the nearest atom at the origin has norm less than $r$, all selections from centers of norm at most $R$ lie within radius $2R+r$. The tail of the number selected is bounded by the sum of the nearest-origin tail and the Poisson count tail in this disk.

[NearestCompactPreferenceBoundary.lean](NHBandPoisson/NearestCompactPreferenceBoundary.lean) proves that ties along supporting bisectors have zero product area. It follows that the grouped position law of a bounded countable family depends only on the closed convex hull of each group. The partition has positive probability exactly when some distinct candidate tuple places each closed hull in its assigned open Voronoi cell. For two groups, this is equivalent to disjoint closed convex hulls.

[PoissonBoundedNearestRangeTail.lean](NHBandPoisson/PoissonBoundedNearestRangeTail.lean) gives the exponential bound $e^{-k/16}+e^{-k/2}$ for at least $k$ distinct selections when $k\ge 64\pi R^2$.

[NearestAtomDistanceSmallLower.lean](NHBandPoisson/NearestAtomDistanceSmallLower.lean) gives an explicit positive linear lower bound on $1-p(r)$ for $0\le r\le1$. [NearestAtomDistanceLipschitz.lean](NHBandPoisson/NearestAtomDistanceLipschitz.lean) bounds $1-p(r)$ by $2\pi r$ for all $r\ge0$ and gives a global $2\pi$ Lipschitz bound for $p$. Subadditivity of the disagreement probability removes the quadratic term in the disk-area estimate.

[PoissonNearestSmallSeparationRate.lean](NHBandPoisson/PoissonNearestSmallSeparationRate.lean) proves $(1-p(r))/r\to 4/\pi$ as $r\downarrow0$. The two-location density is integrated in polar coordinates with the radial gap divided by separation. The limiting domain has gap between zero and the positive part of the difference of two cosines. The radial integral is $1/(4\pi)$ and the angular integral is $16$. [NearestAtomDistanceSharpLipschitz.lean](NHBandPoisson/NearestAtomDistanceSharpLipschitz.lean) gives the right derivative $-4/\pi$ of the coincidence profile and proves that $4/\pi$ is its best Lipschitz constant on the nonnegative half-line.

[PoissonNearestConditionalGapVariation.lean](NHBandPoisson/PoissonNearestConditionalGapVariation.lean) conditions on distinct nearest atoms at $0$ and $r$. In the coordinates $(\rho,\theta,s,\phi)$, where $s$ is the positive radial gap divided by $r$, the conditional law converges in total variation as $r\downarrow0$. The limiting density is
$$
\frac{\pi}{4}\rho^2 e^{-\pi\rho^2}
  \mathbf{1}_{\{0<s<\cos\phi-\cos\theta\}}
$$
for $\rho>0$ and $\theta,\phi\in(-\pi,\pi)$. [PoissonNearestGapLimitFactorization.lean](NHBandPoisson/PoissonNearestGapLimitFactorization.lean) proves that the common radius is independent of the angular pair and scaled gap. Its density is $4\pi\rho^2e^{-\pi\rho^2}$ and the remaining coordinates have constant density $1/16$ on their stated domain.

[MovingClusteredConditionalNearestGapLimit.lean](NHBandPoisson/MovingClusteredConditionalNearestGapLimit.lean) gives the scaled polar gap limit for two moving matrix centers at limiting offsets zero and a fixed positive real separation. The distinct-selection event has positive probability eventually. In either matrix view, the conditional law converges weakly to the explicit Poisson gap law. The closed theorem is `proposition5_3_ringOpenMovingClusteredConditionalNearestGapLaw`. [PoissonNearestConditionalGapWeakLimit.lean](NHBandPoisson/PoissonNearestConditionalGapWeakLimit.lean) gives the next limit in the weak topology as that positive separation decreases to zero.

[BulkJointNearestPairGapAtSeparation.lean](NHBandPoisson/BulkJointNearestPairGapAtSeparation.lean) uses the same Gaussian matrix sample for the ring and its open cut. At fixed positive unfolded separation, the two change events agree with probability tending to one, and conditioning on both changes gives a diagonal joint limit of the gap readouts. [BulkNearestPairShrinkingGap.lean](NHBandPoisson/BulkNearestPairShrinkingGap.lean) selects a vanishing displacement for which each view's change probability divided by the displacement tends to $4/\pi$. [BulkJointNearestPairShrinkingGap.lean](NHBandPoisson/BulkJointNearestPairShrinkingGap.lean) selects a common vanishing displacement with the same sharp rate for simultaneous changes, probability of a one-view-only change of smaller order than the displacement, and the diagonal joint limit of the small-separation conditional gap law. The closed joint theorem is `proposition5_3_bandJointNearestPairShrinkingGap`.

[BulkNearestPairShrinkingGapMarginals.lean](NHBandPoisson/BulkNearestPairShrinkingGapMarginals.lean) gives the same sharp disagreement rate in each view along the joint shrinking sequence. The limiting joint conditional gap law is unchanged when conditioning on a change in either specified view. [PoissonNearestGapFractionLaw.lean](NHBandPoisson/PoissonNearestGapFractionLaw.lean) shows that the scaled gap divided by its angular range is uniform on the unit interval and independent of the two angles. [PoissonNearestPairBisectorLimit.lean](NHBandPoisson/PoissonNearestPairBisectorLimit.lean) then gives the uniform limit for the fraction of the segment where the two endpoint winners have equal distance. [BulkNearestPairBisectorLimit.lean](NHBandPoisson/BulkNearestPairBisectorLimit.lean) gives the joint matrix readout under all three conditioning events, with the same uniform fraction in both views in the limit. The closed theorem is `proposition5_3_bandJointNearestPairShrinkingBisector`.

[PoissonThirdRadialNear.lean](NHBandPoisson/PoissonThirdRadialNear.lean) bounds the probability that the third atom from the origin lies within twice the displacement of the first radius by $160\pi^2 r^2$ for $0\le r\le 1$. If the endpoint winners differ and this third-atom event fails, the only nearest switch on the entire segment is the endpoint bisector. [PoissonNearestSingleSwitchLimit.lean](NHBandPoisson/PoissonNearestSingleSwitchLimit.lean) proves that this measurable sufficient event has conditional probability tending to one, so the Poisson nearest switch has an asymptotically uniform location as a fraction of the segment length.

[BulkJointSingleSwitchLimit.lean](NHBandPoisson/BulkJointSingleSwitchLimit.lean) proves an actual single nearest-eigenvalue change along the whole shrinking segment in each matrix view with conditional probability tending to one. The event conditions on distinct endpoint winners in both views and has probability asymptotic to $4r/\pi$. A single sequence controls third-atom competition and endpoint ties, and both switch fractions converge jointly to the same uniform draw. The closed theorem is `proposition5_3_bandJointSingleNearestSwitch`.

[PoissonSegmentSwitchInteger.lean](NHBandPoisson/PoissonSegmentSwitchInteger.lean) counts nearest-atom changes along dyadic grids of any complex segment. The counts increase and stabilize almost surely. Their laws converge uniformly over events to the integer-valued limit law, whose mean is $4/\pi$ times the segment length. [PoissonDyadicSwitchCount.lean](NHBandPoisson/PoissonDyadicSwitchCount.lean) gives the exact finite-grid mean from the two-center disagreement profile.

[PoissonSegmentSwitchVoid.lean](NHBandPoisson/PoissonSegmentSwitchVoid.lean) identifies the probability of zero changes with the two-endpoint coincidence profile. Its large-length asymptotic is $\tfrac12 e^{-\pi r^2/2}$. [BulkSegmentSwitchCountLimit.lean](NHBandPoisson/BulkSegmentSwitchCountLimit.lean) finds a common growing grid resolution for the ring and open spectra. The joint count laws converge in total variation to the same Poisson-segment count in both views, and each mean tends to $4/\pi$ times the segment length. The closed theorem is `proposition5_3_bandJointSegmentSwitchCountLimit`.

[PoissonSegmentSwitchSmallLength.lean](NHBandPoisson/PoissonSegmentSwitchSmallLength.lean) bounds the probability of two or more changes by $160\pi^2r^2$ for $0<r\le1$. The probability of exactly one change divided by $r$ tends to $4/\pi$. The void probabilities rule out an exponential void law at any fixed rate.

[PoissonGeometricSegmentSwitchCount.lean](NHBandPoisson/PoissonGeometricSegmentSwitchCount.lean) identifies the limiting grid count on a positive real segment with the number of actual ties for nearest distance in its interior. Only a finite radial prefix can compete anywhere on the segment. Every fine grid edge with distinct strict winners contains exactly one tie, and the other edges contain none.

[PoissonSegmentSwitchTail.lean](NHBandPoisson/PoissonSegmentSwitchTail.lean) gives the exponential large-count bound by counting distinct winning atoms. [PoissonSegmentTripleTieNull.lean](NHBandPoisson/PoissonSegmentTripleTieNull.lean) rules out triple equidistance anywhere on a prescribed real segment. [BulkGeometricSwitchCountLimit.lean](NHBandPoisson/BulkGeometricSwitchCountLimit.lean) proves eventual equality of the actual geometric matrix counts with the Poisson count on a common coupling. A finite witness grid from the limiting configuration controls all competitive labels and survives perturbation of the radial prefix. This yields joint total-variation convergence directly for the geometric counts on a fixed positive unfolded real segment. The closed results are `proposition5_3_bandGeometricSwitchCountCoupling` and `proposition5_3_bandJointGeometricSwitchCountLaw`.

[BulkGeometricSwitchTimeCoupling.lean](NHBandPoisson/BulkGeometricSwitchTimeCoupling.lean) matches all actual switch locations in both matrix views to the same finite set of Poisson locations. The witness grid assigns each location its own edge, and the bisector formula gives convergence of the matched locations. [BulkGeometricSwitchTimeTests.lean](NHBandPoisson/BulkGeometricSwitchTimeTests.lean) gives almost-sure convergence of all continuous test sums and uniform convergence over unit Lipschitz tests. The closed results are `proposition5_3_bandGeometricSwitchTimeCoupling` and `proposition5_3_bandGeometricSwitchTimeTestsCoupling`.

[PoissonSwitchIntensity.lean](NHBandPoisson/PoissonSwitchIntensity.lean) identifies the mean Poisson switch measure as Lebesgue measure on the segment interior times $4/\pi$. [BulkGeometricSwitchWindowCoupling.lean](NHBandPoisson/BulkGeometricSwitchWindowCoupling.lean) gives eventual exact agreement of the matrix and Poisson counts in each of countably many windows with null boundary inside the segment. The closed theorem is `proposition5_3_bandGeometricSwitchWindowCoupling`.

[BulkGeometricSwitchPointProcess.lean](NHBandPoisson/BulkGeometricSwitchPointProcess.lean) defines measurable point measures of the actual switch times and proves joint weak convergence to the same Poisson switch measure in both matrix views. The closed theorems are `proposition5_3_bandGeometricSwitchPointProcessCoupling` and `proposition5_3_bandJointSegmentSwitchLaw`. [PoissonRealSwitchTranslation.lean](NHBandPoisson/PoissonRealSwitchTranslation.lean) proves the translation law for every real segment. [PoissonAdjacentSwitchVoid.lean](NHBandPoisson/PoissonAdjacentSwitchVoid.lean) gives the exact joint void probability on adjacent equal-length segments and its asymptotic deficit relative to independence.

[PoissonLineSwitchProcess.lean](NHBandPoisson/PoissonLineSwitchProcess.lean) constructs the stationary, locally finite switch point process along the real line. Its expected measure is $4/\pi$ times Lebesgue measure. The process almost surely has infinitely many points in each direction, and [PoissonLineSwitchDependence.lean](NHBandPoisson/PoissonLineSwitchDependence.lean) proves dependence of counts on adjacent long intervals. [PoissonLineSwitchSeparation.lean](NHBandPoisson/PoissonLineSwitchSeparation.lean) bounds the joint law's difference from the product of its marginals over every Borel event by $2m\exp(-\pi d^2/16)$ for $m$ intervals of length at most $R$ with left-endpoint separation $d\ge8R$. [PoissonLineSwitchCountAdditivity.lean](NHBandPoisson/PoissonLineSwitchCountAdditivity.lean) gives almost-sure additivity of unit-interval counts.

[PoissonSwitchStrongLaw.lean](NHBandPoisson/PoissonSwitchStrongLaw.lean) proves that the actual number of geometric nearest ties on $(0,r)$ divided by $r$ tends almost surely to $4/\pi$ as $r$ tends to infinity. The proof combines Gaussian threshold covariance, clipped count variance, and Borel–Cantelli along fourth powers, followed by monotone interpolation.

[BulkGrowingGeometricSwitchRate.lean](NHBandPoisson/BulkGrowingGeometricSwitchRate.lean) selects a deterministic sequence of unfolded segment lengths tending to infinity with physical lengths tending to zero. One coupling gives eventual exact agreement of both matrix switch counts with the Poisson count at each chosen length. Both counts per unit unfolded length converge almost surely to $4/\pi$. The closed theorem is `proposition5_3_bandGrowingGeometricSwitchRateCoupling`.

[BulkGrowingSwitchProfile.lean](NHBandPoisson/BulkGrowingSwitchProfile.lean) strengthens the growing-segment result to uniform convergence of the cumulative count per unit unfolded length to $t\mapsto(4/\pi)t$ on $[0,1]$ in both matrix views. [BulkGrowingSwitchEmpiricalLaw.lean](NHBandPoisson/BulkGrowingSwitchEmpiricalLaw.lean) proves joint weak convergence of the rescaled empirical switch measures to $(4/\pi)$ times Lebesgue measure on $(0,1)$ in both views, almost surely on the coupling and in law. The closed theorems are `proposition5_3_bandGrowingSwitchProfileCoupling`, `proposition5_3_bandGrowingSwitchEmpiricalMeasureCoupling`, and `proposition5_3_bandGrowingSwitchEmpiricalLaw`.

[PoissonAffineSwitchStrongLaw.lean](NHBandPoisson/PoissonAffineSwitchStrongLaw.lean) extends the exact rate to any prescribed family of affine lines with countably many starting points and unit directions. [BulkAffineSwitchPointProcess.lean](NHBandPoisson/BulkAffineSwitchPointProcess.lean) gives the joint weak switch-measure law on countably many unfolded affine segments in both matrix views. [BulkAffineSwitchWindowCoupling.lean](NHBandPoisson/BulkAffineSwitchWindowCoupling.lean) gives eventual exact counts in each prescribed null-boundary window. The closed results are `proposition5_3_bandAffineSwitchMeasureFamilyCoupling`, `proposition5_3_bandJointAffineSwitchLaw`, and `proposition5_3_bandAffineSwitchWindowFamilyCoupling`.

[BulkAffineSwitchPointProcess.lean](NHBandPoisson/BulkAffineSwitchPointProcess.lean) allows the start, direction, and positive length of each observed segment to vary and converge. The joint limit uses one Poisson sample for all segments and both matrix views. [BulkMovingAffineIntervalWindows.lean](NHBandPoisson/BulkMovingAffineIntervalWindows.lean) gives eventual agreement of exact counts in intervals with converging endpoints. The closed results include `proposition5_3_bandJointMovingAffineSwitchLaw` and `proposition5_3_bandMovingAffineIntervalWindowFamilyCoupling`.

[BulkEndpointSwitchFractionLaw.lean](NHBandPoisson/BulkEndpointSwitchFractionLaw.lean) records each switch as a fraction of the way between two converging endpoints. Both matrix measures converge jointly to the same Poisson fraction measure on each prescribed segment. Its expected measure is $4|b-a|/\pi$ times Lebesgue measure on $(0,1)$. [BulkEndpointSwitchFractionWindows.lean](NHBandPoisson/BulkEndpointSwitchFractionWindows.lean) gives eventual exact counts in the prescribed fractional windows. The closed results include `proposition5_3_bandJointMovingEndpointSwitchFractionLaw` and `proposition5_3_bandMovingEndpointSwitchFractionWindowCoupling`.

[BulkAffineMarkedSwitchLaw.lean](NHBandPoisson/BulkAffineMarkedSwitchLaw.lean) records each switch time together with the unfolded eigenvalues winning just before and just after it. A common witness grid matches every ordered pair in both matrix views to its Poisson pair. The marked measures converge almost surely on the coupling and jointly in law on countably many moving segments. The closed results are `proposition5_3_bandMovingAffineMarkedSwitchCoupling` and `proposition5_3_bandJointMovingAffineMarkedSwitchLaw`.

[PoissonCenteredLineSwitchProcess.lean](NHBandPoisson/PoissonCenteredLineSwitchProcess.lean) constructs the stationary real-line process of switch times marked by the two atom displacements from each switch. Its time projection is the original switch process. [PoissonAffineCenteredSwitchIntensity.lean](NHBandPoisson/PoissonAffineCenteredSwitchIntensity.lean) proves that the mean marked measure factors as restricted Lebesgue time times a fixed mark intensity on any oriented segment. The mark intensity has total mass $4/\pi$ and is supported on displacements of equal positive length with increasing real projection.

[PoissonCenteredSwitchSeparation.lean](NHBandPoisson/PoissonCenteredSwitchSeparation.lean) extends the Gaussian independence estimate to the full marked switch measures. If $m$ intervals have lengths at most $R$ and their starting points are separated by $d\ge8R$, the joint law differs from the product of its marginals by at most $2m\exp(-\pi d^2/16)$ on every measurable event.

[PoissonCenteredMarkStrongLaw.lean](NHBandPoisson/PoissonCenteredMarkStrongLaw.lean) proves that the number of switches with a mark in a prescribed Borel set, divided by the observation length, converges almost surely to the intensity of that set. One probability-one event works for any prescribed countable family of mark sets.

[PoissonCenteredMarkEmpiricalLaw.lean](NHBandPoisson/PoissonCenteredMarkEmpiricalLaw.lean) turns the countable mark-frequency law into almost-sure weak convergence of the empirical displacement measure per unit length. [BulkGrowingCenteredMarkLaw.lean](NHBandPoisson/BulkGrowingCenteredMarkLaw.lean) selects one deterministic sequence of growing unfolded segments whose physical lengths shrink. The empirical displacement measures of both matrix views converge to the fixed Poisson mark intensity, almost surely on the coupling and jointly in law. The closed results are `proposition5_3_bandGrowingCenteredMarkEmpiricalCoupling` and `proposition5_3_bandGrowingCenteredMarkEmpiricalLaw`.

[PoissonCenteredSpaceTimeLimit.lean](NHBandPoisson/PoissonCenteredSpaceTimeLimit.lean) proves almost-sure weak convergence of the joint empirical measure of each switch fraction and its two centered displacements. Its limit is the product of uniform time on $(0,1)$ and the Poisson mark intensity. [BulkGrowingCenteredSpaceTimeLaw.lean](NHBandPoisson/BulkGrowingCenteredSpaceTimeLaw.lean) gives that joint limit in both matrix views on one deterministic growing schedule. The centers are observed over a physical segment whose length tends to zero. The closed results are `proposition5_3_bandGrowingCenteredSpaceTimeEmpiricalCoupling` and `proposition5_3_bandGrowingCenteredSpaceTimeEmpiricalLaw`.

[PoissonSwitchMarkPolarLaw.lean](NHBandPoisson/PoissonSwitchMarkPolarLaw.lean) identifies the normalized stationary switch mark law. Both displacements share a radius independent of their ordered angles. The radius has density $4\pi\rho^2 e^{-\pi\rho^2}$ on $(0,\infty)$ and the angles have joint density $(\cos\phi-\cos\theta)_+/16$ on $(-\pi,\pi)^2$. The proof compares the short-segment mean mark measure with the conditional endpoint displacements on the event of a unique switch.

[PoissonJointShortSwitchLaw.lean](NHBandPoisson/PoissonJointShortSwitchLaw.lean) proves joint convergence of bisector fraction and ordered displacements conditional on different endpoint winners. The limiting fraction is uniform and independent of the displacement pair. [PoissonUniqueSwitchFractionMark.lean](NHBandPoisson/PoissonUniqueSwitchFractionMark.lean) gives the same limit in total variation conditional on exactly one actual switch. The variation is bounded by one minus the probability of exactly one switch divided by the mean switch count.

[BulkUniqueSwitchFractionLaw.lean](NHBandPoisson/BulkUniqueSwitchFractionLaw.lean) conditions the two matrix views on exactly one geometric switch in each. At fixed positive unfolded length with nonzero Poisson one-switch probability, their fraction and ordered displacements converge jointly to the same Poisson readout. [BulkShrinkingUniqueSwitchFractionLaw.lean](NHBandPoisson/BulkShrinkingUniqueSwitchFractionLaw.lean) chooses one deterministic shrinking unfolded length sequence. The joint event probability divided by length tends to $4/\pi$, and the probability of a one-view-only event divided by length tends to zero. The conditional limit in both views is one shared uniform fraction and independent polar pair. The physical lengths also tend to zero. The closed results are `proposition5_3_bandJointConditionalUniqueSwitchFractionMarkProbability` and `proposition5_3_bandShrinkingUniqueSwitchFractionMarkProbability`.

[PoissonShortSwitchCountTail.lean](NHBandPoisson/PoissonShortSwitchCountTail.lean) bounds the probability of at least $m$ switches on a segment of length $0<r\le 1$ by $e^2(4\pi r)^m$. That many switches require at least $m+1$ nearby radial atoms. Independence and the exponential tail of the first radial gap give the bound. [PoissonUniqueSwitchVariationRate.lean](NHBandPoisson/PoissonUniqueSwitchVariationRate.lean) sums this tail. For $4\pi r\le 1/2$, the mean count minus the exactly-one probability is at most $4e^2(4\pi r)^2$. Where the exactly-one event has positive probability, the variation error of its conditional joint mark law is at most $16e^2\pi^3r$.

[PoissonShortMarkedWindowBernoulli.lean](NHBandPoisson/PoissonShortMarkedWindowBernoulli.lean) compares the full marked measure on a short window to an empty window or a single mark with probability $4r/\pi$. The exact total variation distance is the mean count minus the exactly-one probability, attained by the event of mass one. It is at most $4e^2(4\pi r)^2$ when $4\pi r\le1/2$. [PoissonSeparatedShortMarkWindows.lean](NHBandPoisson/PoissonSeparatedShortMarkWindows.lean) allows many translated windows. If the lengths are at most $R$ and the starts are separated by $d\ge8R$, the error against independent Bernoulli marked windows is bounded by $2m\exp(-\pi d^2/16)$ plus the sum of the quadratic local errors.

[PoissonSparseSwitchWindowLimit.lean](NHBandPoisson/PoissonSparseSwitchWindowLimit.lean) pools the fractional positions and centered displacements from a growing collection of sparse windows. When the sum of lengths times $4/\pi$ tends to $q$, the sum of squared lengths vanishes, and the summed Gaussian separation error vanishes, the pooled law converges in total variation. The limit has a Poisson($q$) number of independent marks, each with uniform fraction and the explicit polar displacement law. The finite-family error is the Gaussian separation error plus a constant times the sum of squared lengths, with an additional absolute rate error for a fixed target $q$.

[BulkSparseSwitchWindowLaw.lean](NHBandPoisson/BulkSparseSwitchWindowLaw.lean) gives the joint pooled limit in both matrix views for any fixed finite family of positive-length real windows. [BulkEquallySpacedSparseSwitchWindows.lean](NHBandPoisson/BulkEquallySpacedSparseSwitchWindows.lean) then realizes any prescribed $q>0$ with $m_n$ equally spaced windows whose unfolded lengths are $q\pi/(4m_n)$ and whose starts are $i m_n$. One deterministic schedule has $m_n\to\infty$ while the whole physical observation region shrinks to the bulk center. The two pooled matrix measures converge jointly to a shared Poisson($q$) number of iid fraction and displacement marks. The closed theorem is `proposition5_3_bandJointEquallySpacedSparseSwitchProbability`.

[PoissonSwitchWaitingGeometry.lean](NHBandPoisson/PoissonSwitchWaitingGeometry.lean) constructs the two distances from a fixed real location to its nearest geometric switches. Both are finite, positive and attained almost surely. The joint survival at distances $s,t\ge0$ is the nearest-winner coincidence probability at $s+t$. [PoissonBackwardGapIntensity.lean](NHBandPoisson/PoissonBackwardGapIntensity.lean) attaches the distance to the previous switch to each point of the stationary line process. The expected marked measure is Lebesgue time times a finite gap intensity of mass $4/\pi$. Normalizing the gap intensity defines the gap probability for a typical switch.

[PoissonBackwardGapSurvival.lean](NHBandPoisson/PoissonBackwardGapSurvival.lean) identifies the survival of the typical-switch predecessor gap from the right derivative of the void profile. If $V(s)$ is the nearest-winner coincidence probability, the survival at $s\ge0$ is $\pi/4$ times the right limit of $(V(s)-V(s+h))/h$. [PoissonBackwardGapMean.lean](NHBandPoisson/PoissonBackwardGapMean.lean) proves that the gap is almost surely finite and positive and has mean $\pi/4$. [PoissonBackwardGapTail.lean](NHBandPoisson/PoissonBackwardGapTail.lean) gives the sharp large-gap survival asymptotic $(\pi^2/8)s\exp(-\pi s^2/2)$.

[PoissonBackwardGapNoAtoms.lean](NHBandPoisson/PoissonBackwardGapNoAtoms.lean) proves that the typical-switch gap law has no atoms. A prescribed positive gap between two distinct tie times would force one conditional planar coordinate onto a circle of area zero. [PoissonSwitchVoidDerivative.lean](NHBandPoisson/PoissonSwitchVoidDerivative.lean) proves that the void profile is continuously differentiable at positive lengths and its derivative is $-(4/\pi)$ times the typical-gap survival.

[PoissonObservationCellLaw.lean](NHBandPoisson/PoissonObservationCellLaw.lean) identifies the joint backward and forward waits at a fixed site. The length of the containing cell has the size-biased typical-switch gap law, and the site's fractional position is independent and uniform. The integrated excess of the gap intensity at length $s$ equals the void probability $V(s)$. [PoissonObservationCellTail.lean](NHBandPoisson/PoissonObservationCellTail.lean) gives exact cell-length survival $V(s)-sV'(s)$ for positive $s$, with sharp asymptotic $(\pi/2)s^2\exp(-\pi s^2/2)$.

[BulkAffineSwitchWaitCoupling.lean](NHBandPoisson/BulkAffineSwitchWaitCoupling.lean) matches the whole-line backward and forward geometric waits in both matrix views to the same Poisson waits. Exact hit events on all positive rational distances give almost-sure convergence on any prescribed countable family of converging affine observation sites and directions. [BulkAffineSwitchWaitLaw.lean](NHBandPoisson/BulkAffineSwitchWaitLaw.lean) gives joint weak convergence for measurable readouts continuous at the limiting waits almost surely. The cell length and fractional position are one such readout, with the size-biased length and independent uniform fraction at each limit site. The closed results are `proposition5_3_bandMovingAffineSwitchWaitCoupling` and `proposition5_3_bandJointMovingAffineSwitchCellLaw`.

[PoissonSwitchGapDensity.lean](NHBandPoisson/PoissonSwitchGapDensity.lean) proves absolute continuity of the real gap intensity. Conditioning on the other planar points and the selected point's real coordinate reduces the bisector difference to a nonconstant affine function of the squared imaginary coordinate. A one-dimensional Jacobian argument on both half-lines shows that a prescribed Lebesgue-null set contains no positive gap almost surely. If $k$ is the gap-intensity density, the typical-gap probability density is $(\pi/4)k(s)$ and the containing-cell length density is $s k(s)$ on positive lengths. [PoissonVoidSecondDerivative.lean](NHBandPoisson/PoissonVoidSecondDerivative.lean) identifies $V''(s)=k(s)$ and the cell-survival derivative $-s k(s)$ almost everywhere.

[PoissonJointSwitchWaitDensity.lean](NHBandPoisson/PoissonJointSwitchWaitDensity.lean) proves that the real backward and forward waits have joint Lebesgue density $k(b+f)$ for $b,f>0$, where $k$ is the typical-switch gap-intensity density. Integrating over upper rectangles gives the void probability at the sum of the two thresholds. These rectangles determine the joint law.

[PoissonBackwardGapStrongLaw.lean](NHBandPoisson/PoissonBackwardGapStrongLaw.lean) proves almost-sure convergence of predecessor-gap frequencies per unit length to the gap intensity, simultaneously for any prescribed countable collection of Borel gap sets. A fixed gap cutoff gives an exact bounded-window readout. The Gaussian separation bound gives a strong law for clipped counts, and the total count controls the complementary marks. [PoissonBackwardGapEmpiricalLaw.lean](NHBandPoisson/PoissonBackwardGapEmpiricalLaw.lean) proves weak convergence of the empirical finite measure per unit length and of its normalization to the typical-switch gap probability.

[PoissonInternalBackwardGapLimit.lean](NHBandPoisson/PoissonInternalBackwardGapLimit.lean) shows that recording only gaps between consecutive switches inside the segment omits at most one mark, so the growing empirical law is unchanged. [BulkGrowingBackwardGapLaw.lean](NHBandPoisson/BulkGrowingBackwardGapLaw.lean) uses the finite geometric switch matches to preserve predecessor labels and gap convergence. On one deterministic sequence with growing unfolded and shrinking physical lengths, both matrix views converge almost surely to the same gap intensity per unit unfolded length and the same typical-gap probability after normalization. Their unnormalized empirical measures also converge jointly in law. The closed results are `proposition5_3_bandGrowingBackwardGapEmpiricalCoupling` and `proposition5_3_bandGrowingBackwardGapEmpiricalLaw`.

[BulkGrowingObservationCellEmpirical.lean](NHBandPoisson/BulkGrowingObservationCellEmpirical.lean) gives weak convergence of the length-weighted internal gap measure in both matrix views on the same growing schedule. The disjoint internal cells bound its total mass by one, which is the limiting first moment. [InternalCellFractionSampling.lean](NHBandPoisson/InternalCellFractionSampling.lean) identifies uniform sampling over those cells with the length-weighted measure times open-unit uniform fraction. [BulkGrowingInternalCellFractionLaw.lean](NHBandPoisson/BulkGrowingInternalCellFractionLaw.lean) gives the joint limit of these empirical sampling measures in both views. The limiting length is size biased and independent of the uniform fraction. The closed coupling and law declarations are `proposition5_3_bandGrowingEmpiricalObservationCellLengthCoupling`, `proposition5_3_bandGrowingEmpiricalObservationCellLengthLaw`, `proposition5_3_bandGrowingInternalCellLengthFractionCoupling`, and `proposition5_3_bandGrowingInternalCellLengthFractionLaw`.

[PoissonUnitSwitchCovariance.lean](NHBandPoisson/PoissonUnitSwitchCovariance.lean) combines exponential count tails with spatial separation to obtain exponential covariance decay for full unit-window counts. [PoissonSwitchCountVarianceBound.lean](NHBandPoisson/PoissonSwitchCountVarianceBound.lean) gives a variance bound linear in integer window length and a Chebyshev error of order $1/(n\varepsilon^2)$ for the count per unit length. [PoissonSwitchVarianceRate.lean](NHBandPoisson/PoissonSwitchVarianceRate.lean) identifies the normalized variance limit as the absolutely convergent sum $\sigma^2$ of stationary integer-lag covariances and proves $\sigma^2\ge0$. A bounded residual window extends the limit to real lengths. [PoissonSwitchMacroscopicCovariance.lean](NHBandPoisson/PoissonSwitchMacroscopicCovariance.lean) gives limiting covariance $\sigma^2\min(s,t)$ after dividing the covariance of counts on $(0,sr)$ and $(0,tr)$ by $r$.

[PoissonSwitchVariancePositive.lean](NHBandPoisson/PoissonSwitchVariancePositive.lean) proves that the asymptotic switch-count variance $\sigma^2$ is strictly positive. Two guard atoms confine the effect of inserting a middle atom to a fixed interval, where the count increases by one. Independent Poisson restrictions give a bounded centered score for each guarded disk, with covariance against the total count bounded below uniformly in the disk location. Placing such disks twenty units apart gives a linear lower bound on the variance and an explicit positive lower bound on $\sigma^2$.

[PoissonSwitchGaussianLimit.lean](NHBandPoisson/PoissonSwitchGaussianLimit.lean) proves the central limit theorem for the Poisson switch count $N(0,r)$. The laws of $(N(0,r)-4r/\pi)/\sqrt r$ converge weakly to the centered Gaussian with variance $\sigma^2>0$ as real $r\to\infty$. The proof localizes finite blocks in disjoint unions of disks and clips their unit counts. The discarded windows and the localization and clipping errors have vanishing normalized variance. The independent centered block sums converge by a bounded triangular-array characteristic-function argument, and the remainder between adjacent blocking lengths extends the limit to all real lengths.

[BulkGrowingSwitchGaussianLimit.lean](NHBandPoisson/BulkGrowingSwitchGaussianLimit.lean) transfers the centered switch-count limit to both matrix views on one deterministic sequence of growing unfolded segments with shrinking physical lengths. On the ordered coupling, both centered counts eventually equal the same centered Poisson count almost surely. Their joint laws therefore converge to the diagonal law of a single centered Gaussian with variance $\sigma^2$. The closed results are `proposition5_3_bandGrowingSwitchGaussianCoupling` and `proposition5_3_bandGrowingSwitchGaussianLaw`.

[PoissonJointSwitchIncrementGaussianLimit.lean](NHBandPoisson/PoissonJointSwitchIncrementGaussianLimit.lean) proves joint weak convergence of the centered switch counts on a finite family of disjoint macroscopic intervals, including adjacent intervals. After division by the square root of the common scale, the limits are independent Gaussians with variances equal to the corresponding macroscopic lengths times $\sigma^2$. Square-root buffers separate the finite Poisson restrictions and contribute vanishing normalized variance. [PoissonCumulativeSwitchGaussianLimit.lean](NHBandPoisson/PoissonCumulativeSwitchGaussianLimit.lean) obtains the joint limits of cumulative counts at any finite list of ordered nonnegative times starting at zero by summing the successive Gaussian increments.

[PoissonCumulativeSwitchBrownianLaw.lean](NHBandPoisson/PoissonCumulativeSwitchBrownianLaw.lean) identifies the limiting cumulative law with mathlib's Brownian marginal law at the observation times multiplied by $\sigma^2$. [BulkGrowingCumulativeSwitchGaussianLimit.lean](NHBandPoisson/BulkGrowingCumulativeSwitchGaussianLimit.lean) gives the same finite-dimensional limit in both matrix views on one deterministic schedule with growing unfolded and shrinking physical lengths. On the ordered coupling the two centered count vectors eventually equal the centered Poisson vector almost surely. The closed results are `proposition5_3_bandGrowingCumulativeSwitchGaussianCoupling` and `proposition5_3_bandGrowingCumulativeSwitchGaussianLaw`.

[PoissonSwitchFourthMoment.lean](NHBandPoisson/PoissonSwitchFourthMoment.lean) bounds the fourth moment of the centered count on $(0,n)$ by $Cn^2$. [PoissonSwitchMomentDecay.lean](NHBandPoisson/PoissonSwitchMomentDecay.lean) gives exponential decay when one of four unit windows is separated from the other three. For ordered windows this gives a summable bound in the two outer gaps, including quadruples with repetitions.

[PoissonInterpolatedSwitchPath.lean](NHBandPoisson/PoissonInterpolatedSwitchPath.lean) defines continuous centered switch paths on $[0,1]$ by linearly interpolating counts at integer unfolded times and normalizing by the square root of the unfolded length. The fourth moment of an increment is bounded by $C(t-s)^2$, with one constant for every mesh and pair of times. [PoissonInterpolatedSwitchMarginals.lean](NHBandPoisson/PoissonInterpolatedSwitchMarginals.lean) proves that the interpolated paths have the same Brownian finite-dimensional limit.

[PoissonSwitchFunctionalGaussianLimit.lean](NHBandPoisson/PoissonSwitchFunctionalGaussianLimit.lean) proves weak convergence on $C([0,1],mathbb R)$ with the uniform topology to the Brownian law with variance rate $sigma^2$. The fourth-moment estimate gives tightness through adjacent dyadic increments and Arzelà–Ascoli. The Brownian marginal laws on the nested dyadic grids uniquely determine every subsequential limit.

[BulkGrowingSwitchFunctionalGaussianLimit.lean](NHBandPoisson/BulkGrowingSwitchFunctionalGaussianLimit.lean) gives joint weak convergence of the periodic and open-cut interpolants to the same Brownian path. One ordered spectral coupling matches all integer times on a deterministic growing unfolded mesh whose physical length shrinks. The closed circular-law companion checks `proposition5_3_bandGrowingSwitchPathCoupling` and `proposition5_3_bandGrowingSwitchFunctionalGaussianLaw`.

[PoissonRawSwitchProfileApproximation.lean](NHBandPoisson/PoissonRawSwitchProfileApproximation.lean) proves almost-sure uniform approximation of the actual centered Poisson counts by the interpolated paths. [BulkGrowingRawSwitchProfile.lean](NHBandPoisson/BulkGrowingRawSwitchProfile.lean) gives the same approximation for both matrix views on one coupling. [BulkGrowingRawSwitchMaximum.lean](NHBandPoisson/BulkGrowingRawSwitchMaximum.lean) proves joint weak convergence of the two maximal absolute deviations to the same absolute Brownian supremum. The closed results are `proposition5_3_bandGrowingRawSwitchProfileApproximationCoupling` and `proposition5_3_bandGrowingRawSwitchMaximumLaw`.

[PoissonSwitchBridgeMarginals.lean](NHBandPoisson/PoissonSwitchBridgeMarginals.lean) identifies the endpoint-centered limit as the centered Gaussian bridge with covariance $sigma^2(min(s,t)-st)$. [BulkGrowingSwitchBridge.lean](NHBandPoisson/BulkGrowingSwitchBridge.lean) gives joint path convergence to the same bridge in both views. [BulkGrowingRawSwitchBridgeMaximum.lean](NHBandPoisson/BulkGrowingRawSwitchBridgeMaximum.lean) gives the absolute supremum limit for the actual count discrepancy $[N(rt)-tN(r)]/sqrt r$. The closed results are `proposition5_3_bandGrowingSwitchBridgePathLaw` and `proposition5_3_bandGrowingRawSwitchBridgeMaximumLaw`.

[PoissonSwitchBridgeEndpoint.lean](NHBandPoisson/PoissonSwitchBridgeEndpoint.lean) proves that the Gaussian endpoint is independent of the full Brownian bridge path. [BulkGrowingSwitchEndpointBridge.lean](NHBandPoisson/BulkGrowingSwitchEndpointBridge.lean) gives the joint endpoint and bridge path limit in both matrix views, and the joint limit of the actual endpoint fluctuation and the raw bridge maximum. The closed results are `proposition5_3_bandGrowingSwitchEndpointBridgePathLaw` and `proposition5_3_bandGrowingRawSwitchEndpointBridgeMaximumLaw`.

[PoissonSwitchBrownianReflection.lean](NHBandPoisson/PoissonSwitchBrownianReflection.lean) proves the Brownian reflection identity, including the joint crossing and endpoint tail. [PoissonSwitchBrownianUpperMaximum.lean](NHBandPoisson/PoissonSwitchBrownianUpperMaximum.lean) identifies the one-sided maximum law as $|N(0,sigma^2)|$. [BulkGrowingRawSwitchUpperMaximum.lean](NHBandPoisson/BulkGrowingRawSwitchUpperMaximum.lean) transfers this exact limit to the largest upward deviations of both actual count profiles. The closed result is `proposition5_3_bandGrowingRawSwitchUpperMaximumLaw`.

[PoissonSwitchBridgeUpperMaximum.lean](NHBandPoisson/PoissonSwitchBridgeUpperMaximum.lean) proves that the one-sided bridge maximum has tail $exp(-2a^2/sigma^2)$ for $age0$. [BulkGrowingRawSwitchBridgeUpperMaximum.lean](NHBandPoisson/BulkGrowingRawSwitchBridgeUpperMaximum.lean) gives the joint limit of the largest upward discrepancies $[N(rt)-tN(r)]/sqrt r$ in the two matrix views. The closed result is `proposition5_3_bandGrowingRawSwitchBridgeUpperMaximumLaw`.

## Switch quantiles and integrated squared error

[SwitchQuantileOrderStatistic.lean](NHBandPoisson/SwitchQuantileOrderStatistic.lean)
identifies empirical quantiles with normalized ordered switch locations.
[SwitchEmpiricalInverseJointPathLimit.lean](NHBandPoisson/SwitchEmpiricalInverseJointPathLimit.lean)
gives the joint functional limits of the CDF and quantile fluctuations in the Poisson model and both matrix views.
[SwitchProfileEnergyTailLimit.lean](NHBandPoisson/SwitchProfileEnergyTailLimit.lean)
gives convergence of the integrated squared discrepancy at every threshold and convergence of the Poisson expectations.
[PoissonSwitchBridgeEnergySecondMoment.lean](NHBandPoisson/PoissonSwitchBridgeEnergySecondMoment.lean)
computes the limiting second moment and variance.
[SwitchProfileEnergyLaplaceLimit.lean](NHBandPoisson/SwitchProfileEnergyLaplaceLimit.lean)
gives the Gaussian series and exact Laplace transform of the limiting error,
with a joint transform limit for the two finite matrix energies.

[CountNormalizedSwitchBridgeEnergyTruncatedLaw.lean](NHBandPoisson/CountNormalizedSwitchBridgeEnergyTruncatedLaw.lean)
gives the finite approximation as a weighted sum of independent squared standard Gaussians and bounds its mean error.
[CountNormalizedSwitchBridgeEnergyLinearTruncation.lean](NHBandPoisson/CountNormalizedSwitchBridgeEnergyLinearTruncation.lean)
uses independence of the remaining modes to bound its error in exceedance probability by $1/N$
for every threshold and every $N$ of at least two.

[CountNormalizedSwitchBridgeEnergyExponentialMoment.lean](NHBandPoisson/CountNormalizedSwitchBridgeEnergyExponentialMoment.lean)
gives the exact positive exponential moment and a Chernoff bound for every threshold.
The critical exponent is the switch intensity times $\pi^2$ divided by twice the variance rate.
The exponential moment is finite precisely below this exponent.

[CountNormalizedSwitchBridgeEnergyLogTail.lean](NHBandPoisson/CountNormalizedSwitchBridgeEnergyLogTail.lean)
shows that the log exceedance probability divided by its threshold tends to the negative critical exponent.
[CountNormalizedSwitchBridgeEnergyTailAsymptotic.lean](NHBandPoisson/CountNormalizedSwitchBridgeEnergyTailAsymptotic.lean)
gives the leading tail term. Multiplying the exceedance probability by the square root of the threshold
and by the exponential at the critical rate gives a limit of the first sine coordinate's standard deviation.

[SwitchEndpointEnergyJointTailLimit.lean](NHBandPoisson/SwitchEndpointEnergyJointTailLimit.lean)
gives independent Gaussian and integrated discrepancy limits for the total count fluctuation
and the empirical energy. Both matrix views share the same pair of limits.
The closed circular-law companion checks the joint law and the corresponding joint exceedance probabilities.
[SwitchEndpointConditionedLaws.lean](NHBandPoisson/SwitchEndpointConditionedLaws.lean)
gives the conditional Poisson bridge and energy limits when the total count fluctuation exceeds a fixed threshold.
The closed companion gives the same conditional energy law for any pairing of the two matrix views.

[SwitchEnergyUniformTailLimit.lean](NHBandPoisson/SwitchEnergyUniformTailLimit.lean)
gives uniform convergence over energy thresholds and an eventual error bound of $1/N+\varepsilon$
when the limiting energy is approximated by $N$ Gaussian modes.
The closed companion checks the uniform limits for the unconditioned and count-conditioned matrix energies.
[PoissonSwitchEndpointConditionedEnergyMean.lean](NHBandPoisson/PoissonSwitchEndpointConditionedEnergyMean.lean)
gives convergence of the conditional Poisson mean energy.

[SwitchEndpointConditionedTailCalibration.lean](NHBandPoisson/SwitchEndpointConditionedTailCalibration.lean)
shows that the tail probabilities calculated from a growing number of Gaussian modes converge to a uniform law.
Both matrix views share one uniform draw in the limit, including after conditioning on the count fluctuation.
[DiagonalUniformThresholdProbabilities.lean](NHBandPoisson/DiagonalUniformThresholdProbabilities.lean)
gives joint threshold limits and agreement of the two decisions at any common threshold.

[BulkGrowingSwitchEndpointEmpiricalInverseLimit.lean](NHBandPoisson/BulkGrowingSwitchEndpointEmpiricalInverseLimit.lean)
gives the joint functional limits of the CDF and quantile paths under fixed upper count-threshold conditioning.
The same two signed bridges appear in both matrix views.

[SwitchEndpointConditionedExtremeReadouts.lean](NHBandPoisson/SwitchEndpointConditionedExtremeReadouts.lean)
gives the exact joint signed-extrema CDF and threshold-uniform Kuiper range tail for count-conditioned observations.

[SwitchEndpointConditionedKolmogorovLimit.lean](NHBandPoisson/SwitchEndpointConditionedKolmogorovLimit.lean)
gives the uniform Kolmogorov tail limit under upper count-threshold conditioning.
[PoissonSwitchEndpointConditionedRangeMoments.lean](NHBandPoisson/PoissonSwitchEndpointConditionedRangeMoments.lean)
gives convergence of the first two conditional Poisson Kuiper moments to their exact bridge values.

[CountNormalizedSwitchBridgeEnergyMeanCorrectedTruncation.lean](NHBandPoisson/CountNormalizedSwitchBridgeEnergyMeanCorrectedTruncation.lean)
adds the exact omitted mean to the finite Gaussian sum.
For at least two modes, the absolute exceedance error is bounded by the square root of 2/(3 N³), uniformly in the threshold.
[SwitchEnergyMeanCorrectedCalibration.lean](NHBandPoisson/SwitchEnergyMeanCorrectedCalibration.lean)
carries that error bound and the joint uniform score limit to the count-conditioned matrix observations.

[CountNormalizedSwitchBridgeEnergySecondOrderTruncation.lean](NHBandPoisson/CountNormalizedSwitchBridgeEnergySecondOrderTruncation.lean)
improves the same mean-corrected tail bound to 17/(3 N³) for at least four modes.
Polar integration gives the two-mode density, and convolution of two such pairs gives a globally Lipschitz density.
The mean correction cancels the linear term in the tail difference, leaving a bound proportional to the omitted variance.

[CountNormalizedSwitchBridgeEnergyTruncationSharp.lean](NHBandPoisson/CountNormalizedSwitchBridgeEnergyTruncationSharp.lean)
shows that the inverse-cubic order is sharp for mean correction.
The exact scaled difference of Laplace transforms tends to a positive constant at every positive argument.
A Laplace test then yields a matching lower bound on the worst threshold error.

[CountNormalizedSwitchBridgeEnergyMomentMatchedLaw.lean](NHBandPoisson/CountNormalizedSwitchBridgeEnergyMomentMatchedLaw.lean)
adds one independent Gaussian with the exact omitted mean and variance.
The finite product law agrees with the bridge in its mean and variance.
[CountNormalizedSwitchBridgeEnergyMomentMatchedLaplace.lean](NHBandPoisson/CountNormalizedSwitchBridgeEnergyMomentMatchedLaplace.lean)
gives the exact positive N⁻⁵ leading term for the difference of Laplace transforms at any fixed positive argument.

[CountNormalizedSwitchBridgeEnergyMomentMatchedTail.lean](NHBandPoisson/CountNormalizedSwitchBridgeEnergyMomentMatchedTail.lean)
gives a threshold-uniform O(N⁻⁹ᐟ²) bound for at least six Gaussian modes.
Six modes yield a density with Lipschitz derivative. The mean and variance cancel in its quadratic tail expansion, and the absolute third moments bound the remainder.
[SwitchEnergyMomentMatchedCalibration.lean](NHBandPoisson/SwitchEnergyMomentMatchedCalibration.lean)
transfers the bound and the joint uniform calibration limit to the count-conditioned matrix observations.

[CountNormalizedSwitchBridgeEnergyMomentMatchedFifthPowerTail.lean](NHBandPoisson/CountNormalizedSwitchBridgeEnergyMomentMatchedFifthPowerTail.lean)
sharpens the uniform threshold error to O(N⁻⁵) by replacing individual omitted squares by Gaussians of the same variance.
[CountNormalizedSwitchBridgeEnergyMomentMatchedSharp.lean](NHBandPoisson/CountNormalizedSwitchBridgeEnergyMomentMatchedSharp.lean)
proves a matching lower bound for the worst threshold, using a bounded Laplace test and the exponentially small clipping error.

[CountNormalizedSwitchBridgeEnergyShiftedGammaLaw.lean](NHBandPoisson/CountNormalizedSwitchBridgeEnergyShiftedGammaLaw.lean)
gives a nonnegative shifted-gamma replacement for the omitted energy.
Its parameters match the first three log-Laplace coefficients.
[CountNormalizedSwitchBridgeEnergyShiftedGammaLaplaceLimit.lean](NHBandPoisson/CountNormalizedSwitchBridgeEnergyShiftedGammaLaplaceLimit.lean)
gives the exact positive N⁻⁷ leading term of the Laplace difference.
The same test yields an order N⁻⁷ lower bound on the worst threshold error.

[CountNormalizedSwitchBridgeEnergyShiftedGammaMoments.lean](NHBandPoisson/CountNormalizedSwitchBridgeEnergyShiftedGammaMoments.lean)
checks equality of the ordinary mean and the second and third central moments.
[CountNormalizedSwitchBridgeEnergyShiftedGammaTail.lean](NHBandPoisson/CountNormalizedSwitchBridgeEnergyShiftedGammaTail.lean)
uses eight retained modes to give a density with Lipschitz second derivative.
The first three terms cancel in the cubic tail expansion, giving uniform O(N⁻⁶) error.
[SwitchEnergyShiftedGammaCalibration.lean](NHBandPoisson/SwitchEnergyShiftedGammaCalibration.lean)
transfers the bound to count-conditioned matrix observations and checks the common uniform score limit as the mode count grows.

[CountNormalizedSwitchBridgeEnergyShiftedGammaSharp.lean](NHBandPoisson/CountNormalizedSwitchBridgeEnergyShiftedGammaSharp.lean)
keeps the exact fourth central moment difference in the threshold expansion.
Ten retained modes give a density with Lipschitz third derivative, and scaled exponential bounds control the fifth absolute moments of both remainders.
The resulting worst-threshold error is of exact order N⁻⁷.

[CountNormalizedSwitchBridgeEnergyShiftedGammaTailProfile.lean](NHBandPoisson/CountNormalizedSwitchBridgeEnergyShiftedGammaTailProfile.lean)
gives the uniform signed limit of the scaled tail error as a multiple of the third derivative of the bridge energy density.
[CountNormalizedSwitchBridgeEnergyShiftedGammaWorstTail.lean](NHBandPoisson/CountNormalizedSwitchBridgeEnergyShiftedGammaWorstTail.lean)
identifies the positive leading constant of the worst threshold error through the supremum norm of that derivative.

[SwitchEnergyShiftedGammaMatrixTailProfile.lean](NHBandPoisson/SwitchEnergyShiftedGammaMatrixTailProfile.lean)
chooses one increasing truncation count for any finite family of endpoint conditioning levels.
After multiplication by N⁷, the conditioned matrix error has the same signed profile in both models.

[SwitchEnergyUniformConditioningLevel.lean](NHBandPoisson/SwitchEnergyUniformConditioningLevel.lean)
checks uniform convergence across every upper-bounded range of count-conditioning thresholds.
The closed signed matrix profile uses one mode count for all such ranges and both matrix models.

The mean-corrected, variance-matched Gaussian, and shifted gamma approximations have uniform signed tail profiles at scales N³, N⁵, and N⁷.
Their leading terms are multiples of the first, second, and third derivatives of the same bridge-energy density.
The corresponding scaled Kolmogorov distances converge to positive constants given by the supremum norms of those derivatives.

The same increasing mode count transfers all three profiles to the conditioned ring and open-chain observations.
Each profile holds uniformly in the energy threshold and across every upper-bounded range of count-conditioning thresholds.

[PoissonSwitchBridgeEnergyWorstThresholdLocalization.lean](NHBandPoisson/PoissonSwitchBridgeEnergyWorstThresholdLocalization.lean)
checks that all three worst-threshold errors are attained at finite mode count.
Their maximizing thresholds eventually lie in one compact interval of positive energies.
Any convergent subsequence of maximizers has a limit maximizing the corresponding density-derivative profile.

[CompensatedBridgeEnergyTailCrossings.lean](NHBandPoisson/CompensatedBridgeEnergyTailCrossings.lean)
gives fixed positive thresholds where each reference has opposite signs of tail error.
[SwitchEnergyCompensatedMatrixTailCrossings.lean](NHBandPoisson/SwitchEnergyCompensatedMatrixTailCrossings.lean)
checks both strict comparisons after count conditioning, uniformly on each upper-bounded range of conditioning levels.

[IntegratedBridgeEnergyTailCorrection.lean](NHBandPoisson/IntegratedBridgeEnergyTailCorrection.lean)
gives a quartic tail expansion whose error is bounded in the integral over energy thresholds.
The retained-mode density and its first three derivatives have uniform bounds under translation in L¹.
The integrated quartic remainder is controlled by the fifth absolute central moments of the omitted energy and its replacement.

[IntegratedCompensatedBridgeEnergyProfiles.lean](NHBandPoisson/IntegratedCompensatedBridgeEnergyProfiles.lean)
checks convergence of the signed scaled tail errors in L¹ over the full real threshold axis.
[IntegratedCompensatedBridgeEnergyDistances.lean](NHBandPoisson/IntegratedCompensatedBridgeEnergyDistances.lean)
identifies the positive leading constants of the integrated absolute tail errors at scales N³, N⁵ and N⁷.
The constants use the L¹ norms of the first, second and third derivatives of the raw energy density, including the count-normalization factor.

[RealWassersteinOne.lean](NHBandPoisson/RealWassersteinOne.lean)
proves for real probability laws that the integrated absolute tail difference equals the minimum expected absolute displacement.
The coupling that uses the same uniform level for both quantiles attains the minimum.
[CompensatedBridgeEnergyWassersteinLimits.lean](NHBandPoisson/CompensatedBridgeEnergyWassersteinLimits.lean)
gives finite Wasserstein-1 distances from ten retained modes onward and the exact positive limits at scales N³, N⁵ and N⁷.

[SwitchEnergyClippedMatrixWasserstein.lean](NHBandPoisson/SwitchEnergyClippedMatrixWasserstein.lean)
gives the three sharp transport constants for the count-conditioned ring and open-chain energies.
Both the observed energy and each reference are clipped at the common growing mode count.
The limits are uniform across all count-conditioning thresholds below any fixed upper level.

[PoissonConditionedEnergyWasserstein.lean](NHBandPoisson/PoissonConditionedEnergyWasserstein.lean)
gives Wasserstein-1 convergence of the finite count-conditioned Poisson energies on the full real axis.
A uniform inverse-square bound controls the integrated tails after conditioning.
One common growing mode count gives the exact positive constants for all three references without clipping.

[CountNormalizedSwitchBridgeEnergyTwoGammaLaw.lean](NHBandPoisson/CountNormalizedSwitchBridgeEnergyTwoGammaLaw.lean)
constructs a nonnegative replacement using a shifted sum of two independent gamma variables.
The two positive quadrature weights match the second through fifth omitted power sums and the shift matches the mean.
The exact Laplace transform and the scaled sixth-power quadrature defect are checked.

[CountNormalizedSwitchBridgeEnergyTwoGammaLaplaceLimit.lean](NHBandPoisson/CountNormalizedSwitchBridgeEnergyTwoGammaLaplaceLimit.lean)
gives the exact positive N⁻¹¹ Laplace bias of the shifted sum of two gammas.
The underlying resolvent difference is a weighted sum of squares, so the bias has the same strict sign at every positive argument and every mode count.
[CountNormalizedSwitchBridgeEnergyTwoGammaTailLower.lean](NHBandPoisson/CountNormalizedSwitchBridgeEnergyTwoGammaTailLower.lean)
uses that bias to give an N⁻¹¹ lower bound for the worst threshold.

[PoissonSwitchBridgeEnergyDerivativeChainLimit.lean](NHBandPoisson/PoissonSwitchBridgeEnergyDerivativeChainLimit.lean)
gives bounded Lipschitz derivatives through any fixed order m from 4 + 2m retained modes.
The partial and full densities share the same bounds and the derivative differences are bounded by the omitted mean in both the supremum and L¹ norms.

[PoissonSwitchBridgeEnergyTwoGammaComparison.lean](NHBandPoisson/PoissonSwitchBridgeEnergyTwoGammaComparison.lean)
represents the difference of the Laplace transforms as the sixth power of
the Laplace argument times the quadrature defect and a probability transform.
That probability law adds an independent nonnegative energy to the
retained modes. The mean of the added energy tends to zero.
[CountNormalizedSwitchBridgeEnergyTwoGammaExactTail.lean](NHBandPoisson/CountNormalizedSwitchBridgeEnergyTwoGammaExactTail.lean)
uses Laplace uniqueness to give the signed tail error at every threshold
for each mode count with a fifth-order density chain, available from 14 modes.

[CountNormalizedSwitchBridgeEnergyTwoGammaProfiles.lean](NHBandPoisson/CountNormalizedSwitchBridgeEnergyTwoGammaProfiles.lean)
proves that the signed error times N¹¹ converges uniformly and in L¹ to
−1024(σ²/π²)⁶/130977 times the fifth derivative of the raw energy density
at the count-rescaled threshold.
[CountNormalizedSwitchBridgeEnergyTwoGammaSharp.lean](NHBandPoisson/CountNormalizedSwitchBridgeEnergyTwoGammaSharp.lean)
gives positive leading constants for the Kolmogorov distance and
Wasserstein-1 distance. The constants are the corresponding supremum
and integrated norms of that profile. The tail error eventually takes
both signs at two fixed positive thresholds.

[PoissonConditionedTwoGammaEnergyWasserstein.lean](NHBandPoisson/PoissonConditionedTwoGammaEnergyWasserstein.lean)
transfers the exact Wasserstein-1 constant to the finite Poisson energy
under count conditioning, on the full threshold axis.
[SwitchEnergyTwoGammaMatrixProfiles.lean](NHBandPoisson/SwitchEnergyTwoGammaMatrixProfiles.lean)
transfers the signed threshold profile and clipped Wasserstein-1
constant to the periodic and open matrix observations on one growing
mode schedule. Both comparisons hold uniformly over count-conditioning
thresholds below any fixed upper level.

[RealPositiveGaussianQuadrature.lean](NHBandPoisson/RealPositiveGaussianQuadrature.lean)
constructs a positive degree-\(2d-1\) Gaussian quadrature with \(d\) simple
interior nodes from a positive definite polynomial moment functional.
[PoissonSwitchBridgeEnergyGammaQuadrature.lean](NHBandPoisson/PoissonSwitchBridgeEnergyGammaQuadrature.lean)
uses the nodes for a shifted sum of \(d\) independent gamma variables.
The shift is strictly positive, the mean is exact, and the parameters
match the omitted power sums of orders 2 through \(2d+1\).
[PoissonSwitchBridgeEnergyGammaQuadratureLogBias.lean](NHBandPoisson/PoissonSwitchBridgeEnergyGammaQuadratureLogBias.lean)
gives the exact signed log-Laplace bias at any positive argument.
Its integrand has a positive squared-polynomial representation.

[PoissonSwitchBridgeEnergyGammaQuadratureRate.lean](NHBandPoisson/PoissonSwitchBridgeEnergyGammaQuadratureRate.lean)
identifies the limit of the first unmatched power sum times \(N^{4d+3}\).
The positive constant is the ratio of two moment determinants for
the limiting sine-variance weights.
[PoissonSwitchBridgeEnergyGammaQuadratureLaplaceLimit.lean](NHBandPoisson/PoissonSwitchBridgeEnergyGammaQuadratureLaplaceLimit.lean)
gives the exact leading Laplace and log-Laplace constants at that rate.
It also gives a threshold error lower bound of order \(N^{-(4d+3)}\).

[PoissonSwitchBridgeEnergyGammaQuadratureComparison.lean](NHBandPoisson/PoissonSwitchBridgeEnergyGammaQuadratureComparison.lean)
factors the exact Laplace bias into the power \(u^{2d+2}\), a positive
quadrature coefficient, and the transform of a probability law.
That law adds an independent nonnegative remainder with mean tending
to zero to the retained modes.
[CountNormalizedSwitchBridgeEnergyGammaQuadratureProfiles.lean](NHBandPoisson/CountNormalizedSwitchBridgeEnergyGammaQuadratureProfiles.lean)
uses this factorization to prove the signed \(N^{4d+3}\)-scaled tail
profile uniformly and in L¹. The profile is a negative coefficient
times the \((2d+1)\)-st raw density derivative at the count-rescaled
threshold. [CountNormalizedSwitchBridgeEnergyGammaQuadratureSharp.lean](NHBandPoisson/CountNormalizedSwitchBridgeEnergyGammaQuadratureSharp.lean)
gives the positive sharp Kolmogorov and Wasserstein-1 constants and
fixed positive thresholds with opposite error signs.

### Density derivatives and total variation

[PoissonSwitchBridgeEnergyGammaQuadratureDensityProfiles.lean](NHBandPoisson/PoissonSwitchBridgeEnergyGammaQuadratureDensityProfiles.lean)
proves a signed error profile at each fixed derivative order \(j\).
For gamma order \(d\), the raw density derivative difference times
\(N^{4d+3}\) converges uniformly and in L¹ to a positive coefficient
times the \((j+2d+2)\)-nd derivative of the full raw energy density.
[CountNormalizedSwitchBridgeEnergyGammaQuadratureTotalVariation.lean](NHBandPoisson/CountNormalizedSwitchBridgeEnergyGammaQuadratureTotalVariation.lean)
proves the sharp positive leading total variation constant. It is
the same coefficient times the L¹ norm of the \((2d+2)\)-nd density
derivative. A change of count normalization preserves total variation.
Mathlib's `tvDist` is the variation norm and takes values in
\([0,2]\) for probabilities. Under the \([0,1]\) convention, the
leading constant is half as large.

### Increasing gamma order at fixed mode count

[PoissonSwitchBridgeEnergyGammaQuadratureGeometric.lean](NHBandPoisson/PoissonSwitchBridgeEnergyGammaQuadratureGeometric.lean)
bounds the log-Laplace error for every retained mode count \(N\).
The bound is \(u^2\sum_{k\geq N}v_k^2\) times
\([4uv_N/(1+4uv_N)]^{2d}\) at raw argument \(u\geq0\).
The geometric factor comes from approximating the reciprocal by a
polynomial integrated exactly by the quadrature.
[CountNormalizedSwitchBridgeEnergyGammaOrderLimit.lean](NHBandPoisson/CountNormalizedSwitchBridgeEnergyGammaOrderLimit.lean)
proves convergence uniformly over all thresholds and in Wasserstein-1
as \(d\) tends to infinity, including when \(N=0\).

### Gamma comparisons for finite observations

[PoissonConditionedGammaQuadratureWasserstein.lean](NHBandPoisson/PoissonConditionedGammaQuadratureWasserstein.lean)
proves the sharp full Wasserstein-1 limit for finite conditioned
Poisson observations for every positive gamma order. A single slow
mode schedule works for all fixed orders.
[SwitchEnergyGammaQuadratureMatrixProfiles.lean](NHBandPoisson/SwitchEnergyGammaQuadratureMatrixProfiles.lean)
transfers the signed threshold profiles, the clipped Wasserstein-1
constants, and the two fixed positive thresholds with opposite error
signs to the two matrix laws. One matrix mode schedule works for all
orders, both choices of matrix law, and all upper-bounded sets of
conditioning levels. The companion file closes the matrix statement as
`proposition5_3_bandGrowingSwitchEnergyGivenEndpointGammaQuadratureApproximation`.

### Closed formula for the gamma rate constant

[PoissonSwitchBridgeEnergyGammaQuadratureConstant.lean](NHBandPoisson/PoissonSwitchBridgeEnergyGammaQuadratureConstant.lean)
evaluates the limiting moment determinant ratio. Writing
\(a=\sigma^2/\pi^2\), the defect coefficient is
\[
  C_d=\frac{a^{2d+2}4^d(d!)^2}
    {(4d+3)\left(\prod_{i=0}^{d-1}(2d+2i+3)\right)^2}.
\]
The proof eliminates the last column of the reciprocal moment matrix
and factors the two diagonal rescalings out of the determinant. The
values for \(d=1\) and \(d=2\) give the earlier one- and two-gamma
error coefficients after multiplying by \(2^{2d+1}/(2d+2)\).

### Monotone Laplace convergence and the discrete spectrum

[RealGaussianQuadratureReciprocalMinimum.lean](NHBandPoisson/RealGaussianQuadratureReciprocalMinimum.lean)
proves that normalizing the monic nodal polynomial at the reciprocal
pole produces the unique minimizer of the weighted squared error.
[PoissonSwitchBridgeEnergyGammaQuadratureOrderMonotonicity.lean](NHBandPoisson/PoissonSwitchBridgeEnergyGammaQuadratureOrderMonotonicity.lean)
uses the nested polynomial spaces to show that at any positive
Laplace argument the approximate transform strictly increases with
gamma order. The positive mean-matching shift strictly decreases.
[PoissonSwitchBridgeEnergyGammaQuadratureDiscreteBound.lean](NHBandPoisson/PoissonSwitchBridgeEnergyGammaQuadratureDiscreteBound.lean)
uses a trial polynomial vanishing at the first \(d\) omitted sine
variances. It bounds the shift by the omitted mean after \(N+d\)
modes and gives the log-Laplace error bound
\[
  u^2 \left(\sum_{k\geq N+d}v_k^2\right)
  \frac{(2ua)^{2d}}{\left(\prod_{j=1}^d(N+j)\right)^4}.
\]
At fixed \(N\) and \(u\geq 0\), the log-Laplace error divided by
\(q^d\) tends to zero for every \(q>0\).

### Exact one- and two-gamma special cases

[PoissonSwitchBridgeEnergyGammaQuadratureOne.lean](NHBandPoisson/PoissonSwitchBridgeEnergyGammaQuadratureOne.lean)
and [PoissonSwitchBridgeEnergyGammaQuadratureTwo.lean](NHBandPoisson/PoissonSwitchBridgeEnergyGammaQuadratureTwo.lean)
identify the first two members of the general quadrature family with
the original explicit shifted-gamma and two-gamma laws at every retained
mode count. In the two-node case, positive definiteness makes the
quadratic nodal polynomial unique, and the first two weighted moments
determine its weights.

### Tail crossings at finite gamma orders

[CountNormalizedSwitchBridgeEnergyGammaTailCrossings.lean](NHBandPoisson/CountNormalizedSwitchBridgeEnergyGammaTailCrossings.lean)
proves the existence of positive thresholds of both error signs at
every finite mode count and every positive gamma order. The same
statement holds for any pair of distinct gamma orders. Equal means
give zero integral of the signed tail difference. Strict Laplace
inequality distinguishes the laws.

### Small-energy probabilities

[PoissonSwitchBridgeEnergySmallTail.lean](NHBandPoisson/PoissonSwitchBridgeEnergySmallTail.lean)
proves \(x\log\Pr(E\le x)\to-\sigma^2/8\) as \(x\downarrow0\) for
the raw bridge energy. The corresponding count-normalized constant is
\(-\sigma^2/[8(4/\pi)]\). Both probabilities are positive at every
positive threshold. The hyperbolic Laplace formula and concentration
under the exponential weight give matching upper and lower bounds.
[SwitchEnergyConditionedSmallTail.lean](NHBandPoisson/SwitchEnergyConditionedSmallTail.lean)
transfers the logarithmic limit to finite conditional Poisson
observations and to periodic and open matrices along slow shrinking
thresholds, uniformly over upper-bounded conditioning levels.

### Exact prefactor of the small-energy probability

[PoissonSwitchBridgeEnergySmallTailPrefactor.lean](NHBandPoisson/PoissonSwitchBridgeEnergySmallTailPrefactor.lean)
proves
\[
  \Pr(E\le x)\sim\frac{2\sqrt{2}}{\sqrt{\pi}}\exp\left(-\frac{\sigma^2}{8x}\right)
  \qquad(x\downarrow0).
\]
The proof identifies the distribution function with a positive series
of reciprocal Gaussian and gamma convolutions by Laplace uniqueness.
A change of variables isolates each term's exponential, and dominated
convergence yields the first term's prefactor. Count normalization
changes the exponential coefficient to \(\sigma^2/[8(4/\pi)]\).
[SwitchEnergyConditionedSmallTailPrefactor.lean](NHBandPoisson/SwitchEnergyConditionedSmallTailPrefactor.lean)
transfers the prefactor to finite Poisson, periodic-matrix, and open-matrix
energy probabilities along slow shrinking thresholds, uniformly over
each upper-bounded range of conditioning levels.

### First correction to the small-energy prefactor

[PoissonSwitchBridgeEnergySmallTailFirstCorrection.lean](NHBandPoisson/PoissonSwitchBridgeEnergySmallTailFirstCorrection.lean)
proves that for the raw and count-normalized energies,
\[
  e^{\beta/x}\Pr(E\le x)
  = \frac{2\sqrt{2}}{\sqrt{\pi}}\left(1-\frac{3x}{16\beta}+o(x)\right)
  \qquad(x\downarrow0),
\]
with the respective coefficients \(\beta=\sigma^2/8\) and
\(\beta=\sigma^2/[8(4/\pi)]\). Differentiating the leading gamma
integral gives the coefficient. The remaining series after factoring
the leading exponential is bounded by a constant times
\(e^{-4\beta/x}\) for small positive \(x\).

### Small-energy expansion to every fixed order

[PoissonSwitchBridgeEnergySmallTailTaylor.lean](NHBandPoisson/PoissonSwitchBridgeEnergySmallTailTaylor.lean)
proves, for each \(m\ge0\) and the corresponding raw or normalized
\(\beta\),
\[
  e^{\beta/x}\Pr(E\le x)
  = \frac{2\sqrt{2}}{\sqrt{\pi}}
    \sum_{j=0}^{m}\frac{(-1)^j(1/4)_j(3/4)_j}{j!\,\beta^j}x^j + o(x^m).
\]
Here \((a)_j=\prod_{i=0}^{j-1}(a+i)\). Taylor's theorem gives a
remainder bound on the entire nonnegative axis for the inverse fourth
root in the leading integral. Gamma moments integrate that bound
exactly. Every other series term is exponentially small.

### Small-energy quantiles

[PoissonSwitchBridgeEnergySmallQuantile.lean](NHBandPoisson/PoissonSwitchBridgeEnergySmallQuantile.lean)
inverts the checked small-energy probability to obtain
\[
  Q(u)=\frac{\beta}{L(u)}+\frac{3\beta}{16L(u)^3}
       +o\bigl(L(u)^{-3}\bigr),\qquad
  L(u)=\log\left(\frac{2\sqrt{2}}{u\sqrt{\pi}}\right).
\]
The result holds as \(u\downarrow0\) for both energy normalizations.
Continuity gives the quantile identity \(F(Q(u))=u\), and the
first correction to the probability gives the cubic logarithmic term.

### Minimum across independent bridge energies

[PoissonSwitchBridgeEnergyMinimumGumbel.lean](NHBandPoisson/PoissonSwitchBridgeEnergyMinimumGumbel.lean)
proves that for \(M_W=\min_{1\le j\le W}E_j\) with independent
energies, \(\beta/M_W-\log(CW)\) converges weakly to the standard
Gumbel law, with distribution function \(\exp(-e^{-t})\).
Here \(C=2\sqrt{2}/\sqrt{\pi}\), and \(\beta\) uses the chosen energy
normalization. At the moving threshold \(\beta/[t+\log(CW)]\),
the single-sample lower probability times \(W\) tends to \(e^{-t}\).
Independence gives the exact survival probability for the minimum.

### All-order small-energy expansion for finite observations

[SwitchEnergyConditionedSmallTailTaylor.lean](NHBandPoisson/SwitchEnergyConditionedSmallTailTaylor.lean)
gives one slow shrinking-threshold sequence for each model that
preserves all fixed orders of the count-normalized small-energy
expansion. The finite conditional Poisson, periodic matrix, and
open matrix probabilities have the corresponding rescaled remainder
limits uniformly over each upper-bounded range of endpoint conditions.
The closed matrix theorem is checked in the circular-law companion.

### First correction to the minimum Gumbel limit

For \(r_W=t+\log(CW)\), the centered reciprocal minimum from
[PoissonSwitchBridgeEnergyMinimumGumbel.lean](NHBandPoisson/PoissonSwitchBridgeEnergyMinimumGumbel.lean)
satisfies
\[
 r_W\left[\Pr\left(\beta/M_W-\log(CW)\le t\right)-e^{-e^{-t}}\right]
 \longrightarrow \frac{3}{16}e^{-t}e^{-e^{-t}}
\]
at each fixed \(t\). The correction is shared by the two energy
normalizations. The small-energy expansion determines the correction
to the expected number of samples below \(\beta/r_W\). The error
between independent survival and its exponential is bounded by
\(Wp_W^2\), where \(p_W\) is the single-sample lower probability.

### Minimum across finite conditioned observations

[SwitchEnergyConditionedMinimumGumbel.lean](NHBandPoisson/SwitchEnergyConditionedMinimumGumbel.lean)
gives a slowly increasing number of independent replicates for each
finite model. The probability that their minimum exceeds
\(\beta/[t+\log(CW)]\) has the Gumbel limit and the same first
logarithmic correction at each fixed \(t\), uniformly over each
upper-bounded conditioning range. The result covers finite Poisson
observations and both matrix boundary conditions. The survival event
above the moving threshold is used directly, so the formula also
applies when a finite law has atoms.

### Joint point process of the smallest independent energies

[PoissonSwitchBridgeEnergyExtremeProcess.lean](NHBandPoisson/PoissonSwitchBridgeEnergyExtremeProcess.lean)
proves vague convergence of the centered reciprocal coordinates
\(\beta/E_j-\log(CW)\) to the real Poisson process of intensity
\(e^{-t}\,dt\), for both energy normalizations. The exponential
quantile representation gives the limit of the scaled single-sample
Laplace deficit on every compact test. The product integral for
independent replicates then gives the full Poisson Laplace functional.

### Joint extreme process for finite conditioned observations

[SwitchEnergyConditionedExtremeProcess.lean](NHBandPoisson/SwitchEnergyConditionedExtremeProcess.lean)
gives a slow replicate schedule that transfers the full reciprocal
extreme process to independent finite Poisson observations and both
finite matrix laws. The convergence is uniform over each
upper-bounded conditioning range. At a fixed replicate count the
reciprocal readout is continuous at almost every point of the
product bridge law, which has zero mass at zero. A countable
neighborhood basis then gives one replicate schedule for all vague
tests. The closed periodic and open matrix theorem is audited in
the companion.

### Small-energy density and first correction

[PoissonSwitchBridgeEnergySmallTailDensityAsymptotics.lean](NHBandPoisson/PoissonSwitchBridgeEnergySmallTailDensityAsymptotics.lean)
proves for both normalizations that the corresponding density satisfies
\[
  x^2 e^{\beta/x}f(x)
  = \frac{2\sqrt{2}}{\sqrt{\pi}}\left(\beta-\frac{3x}{16}+o(x)\right)
  \qquad(x\downarrow0).
\]
Differentiation under the gamma integral and summable bounds on the
term derivatives give the pointwise density series on the positive
axis. The derivative agrees with the existing continuous raw
density and rescales exactly for count normalization.

### Small-energy density expansion to every fixed order

[PoissonSwitchBridgeEnergySmallTailDensityTaylor.lean](NHBandPoisson/PoissonSwitchBridgeEnergySmallTailDensityTaylor.lean)
proves that if \(a_j\) are the coefficients of \(e^{\beta/x}F(x)/C\),
then \(x^2e^{\beta/x}f(x)/C\) has coefficients
\(\beta a_j+(j-1)a_{j-1}\). The second term is zero at \(j=0,1\).
The first three coefficients are \(\beta\), \(-3/16\), and
\(9/(512\beta)\). The higher summands remain exponentially small
after differentiation. A common reciprocal-power Taylor bound
supplies the coefficients and remainders of the leading integral
and its derivative. Both normalizations are checked.

### Deficit below a small energy cutoff

[PoissonSwitchBridgeEnergySmallDeficit.lean](NHBandPoisson/PoissonSwitchBridgeEnergySmallDeficit.lean)
proves that the conditional law of \((x-E)/x^2\) given \(E\le x\)
converges weakly to an exponential law of rate \(\beta\).
At each fixed \(t\ge0\), its upper probability minus
\(e^{-\beta t}\), divided by \(x\), tends to
\(-\beta t^2 e^{-\beta t}\). The result holds for both bridge
normalizations. The prefactor ratio contributes zero to this
order.

[SwitchEnergyConditionedSmallDeficit.lean](NHBandPoisson/SwitchEnergyConditionedSmallDeficit.lean)
gives a common slow cutoff for the finite Poisson, periodic, and open
models. Uniformly over upper-bounded endpoint conditions and all
deficit thresholds, the finite conditional tails agree with the
corresponding bridge tails up to \(o(x)\). The same schedule gives
the first exponential correction at each fixed nonnegative
deficit threshold. The companion closes the matrix result.

### Conditional deficit moments and Wasserstein distance

[PoissonSwitchBridgeEnergySmallDeficitMoments.lean](NHBandPoisson/PoissonSwitchBridgeEnergySmallDeficitMoments.lean)
integrates the signed deficit-tail correction against every fixed
integer power of the threshold. For \(D_x=(x-E)/x^2\) conditioned
on \(E\le x\) and any integer \(m\ge1\), the limit of
\[
  \frac{\mathbb E D_x^m-\Gamma(m+1)/\beta^m}{x}
\]
is \(-m\Gamma(m+2)/\beta^{m+1}\). The absolute tail integral gives
\(W_1(\mathcal L(D_x),\operatorname{Exp}(\beta))/x\to 2/\beta^2\).
These formulas hold for both bridge energy normalizations.

[SwitchEnergyConditionedSmallDeficitMoments.lean](NHBandPoisson/SwitchEnergyConditionedSmallDeficitMoments.lean)
uses one cutoff schedule for all moment orders and the transport
limit, simultaneously for finite conditioned Poisson samples and for
each matrix sequence in both the periodic and open settings. The
moment and transport approximations are uniform over upper-bounded
endpoint conditions. The companion closes the matrix result.

### Conditional deficit density and total variation

[PoissonSwitchBridgeEnergySmallDeficitTotalVariation.lean](NHBandPoisson/PoissonSwitchBridgeEnergySmallDeficitTotalVariation.lean)
gives the exact conditional deficit density
\(d_x(t)=x^2 f(x-tx^2)/F(x)\) for \(t\ge0\), extended by zero at
negative thresholds. For either bridge energy normalization the
scaled difference of this density and the exponential density
converges in \(L^1(\mathbb R)\) to the signed correction
\(\beta(2t-\beta t^2)e^{-\beta t}\) on the nonnegative axis.
The total-variation norm of the probability difference, using
Lean's convention with maximum \(2\), is
\(8e^{-2}x/\beta+o(x)\).

### Conditional deficit Kolmogorov distance

[PoissonSwitchBridgeEnergySmallDeficitKolmogorov.lean](NHBandPoisson/PoissonSwitchBridgeEnergySmallDeficitKolmogorov.lean)
shows that the supremum over thresholds of the absolute probability
difference from \(\operatorname{Exp}(\beta)\) is
\(4e^{-2}x/\beta+o(x)\) for both bridge normalizations.
The probability difference at \(t=2/\beta\) gives the limiting lower
bound, and half the total-variation norm gives the upper bound.

[SwitchEnergyConditionedSmallDeficitKolmogorov.lean](NHBandPoisson/SwitchEnergyConditionedSmallDeficitKolmogorov.lean)
checks the same sharp error for the finite Poisson and both matrix
models on the slow cutoff schedules, uniformly over upper-bounded
endpoint conditions. The companion closes the matrix result.

### Uniform conditional deficit profiles and worst thresholds

[ConditionalLowerTailDeficitUniformProfile.lean](NHBandPoisson/ConditionalLowerTailDeficitUniformProfile.lean)
integrates the \(L^1\) density correction over each upper half-line.
The scaled signed probability error converges uniformly over all
thresholds to \(-\beta t^2e^{-\beta t}\) for \(t\ge0\), extended by zero
to negative thresholds, for both bridge normalizations.

[ConditionalLowerTailDeficitWorstThreshold.lean](NHBandPoisson/ConditionalLowerTailDeficitWorstThreshold.lean)
shows that the worst-threshold error is attained at every positive
cutoff and that all maximizers approach \(2/\beta\). For every
neighborhood of this threshold there is a positive tolerance
\(\eta\) such that all thresholds within \(\eta x\) of the
maximum eventually lie in that neighborhood.

[SwitchEnergyConditionedSmallDeficitUniformProfile.lean](NHBandPoisson/SwitchEnergyConditionedSmallDeficitUniformProfile.lean)
transfers the full uniform profile and the near-maximizer localization
to the finite Poisson, periodic, and open models, uniformly over
upper-bounded endpoint conditions. The companion closes the matrix
result.

### Brownian bridge covariance for the quadratic ring model

[QuadraticRingPrefixCovariance.lean](NHBandPoisson/QuadraticRingPrefixCovariance.lean)
formalizes the Gaussian approximation from the log-mass energy in
Section 1.3. Its precision is \(W\) times the flat Hessian, and
subtracting the coordinate mean enforces the ring constraint.
For the log-mass prefixes at sites \(j\) and \(k\), the covariance
differs by at most \(2|b|/(W a(2\delta/9))\) from
\[
  \frac{\min(j,k)-jk/\ell}{W a},
  \qquad a=\frac{2(1-q)}3,\quad b=\frac{2q-1}{9}.
\]
The estimate uses that a centered prefix indicator has at most two
cyclic jumps.

[QuadraticRingBridgeFiniteDimensional.lean](NHBandPoisson/QuadraticRingBridgeFiniteDimensional.lean)
proves that multiplying the prefixes by \(\sqrt{W/\ell}\) gives
finite-dimensional convergence to the centered Gaussian law with
covariance \(3(\min(s,t)-st)/(2(1-q))\), the Brownian bridge
covariance at the variance rate predicted by the quadratic energy.
These results concern the quadratic reference law.

### Continuous Brownian bridge limit for the quadratic ring model

[QuadraticRingBridgePathLimit.lean](NHBandPoisson/QuadraticRingBridgePathLimit.lean)
proves weak convergence of the interpolated, \(\sqrt{W/\ell}\)-scaled
quadratic log-mass profile in the uniform topology on
\(C([0,1],\mathbb R)\). The limiting process has centered Gaussian
finite-dimensional distributions with covariance
\(3(\min(s,t)-st)/(2(1-q))\).
Clipped linear interpolation gives a uniform fourth-moment increment
bound of \(3(2\delta/9)^{-2}|s-t|^2\).
This yields tightness, and the finite-dimensional limits at dyadic
times determine the law of the whole path.

### Cubic ring-energy error and Gaussian endpoint drift

[QuadraticRingEnergyRemainder.lean](NHBandPoisson/QuadraticRingEnergyRemainder.lean)
checks the expansion (1.3) as a uniform bound. When every increment
has absolute value at most \(r\le1\), the error of the quadratic
energy is at most \(C\ell r^3\). For a log-prefactor with
\(\ell^1\) Lipschitz constant \(L\), the difference of the two
log-weights after matching them at the flat profile is bounded
by \(CW\ell r^3+L\ell r\).

[QuadraticOpenEndpointDrift.lean](NHBandPoisson/QuadraticOpenEndpointDrift.lean)
proves that an exponential tilt at parameter \(p\) shifts a Gaussian
mean by \(p\) times its variance. For the open-chain quadratic
endpoint with centered variance
\(v=3(n-1)/(2W(1-q))\), the deletion tilt \(e^{S/2}\)
gives a Gaussian of mean \(v/2\) and variance \(v\).
Its negative exponential moment is \(e^{-p(1-p)v/2}\).
At \(p=3/4\) this is \(e^{-9(n-1)/(64W(1-q))}\), the rate in
the Gaussian calculation of Section 1.3.

### Total variation for the nonlinear ring Gibbs reference

[QuadraticRingIncrementDensity.lean](NHBandPoisson/QuadraticRingIncrementDensity.lean)
identifies the zero-sum projected Gaussian as the normalized
quadratic Gibbs density relative to Haar measure in the pinned
coordinates. Splitting off the constant coordinate separates its
Gaussian energy from the energy of the increments.

[PinnedRingGibbsQuadraticComparison.lean](NHBandPoisson/PinnedRingGibbsQuadraticComparison.lean)
gives an explicit total-variation bound for the nonlinear reference
density with a log-prefactor of Lipschitz constant \(L\).
For the score radius \(r=1000(2L/W+\sqrt{28u/W})/\delta\),
both exterior probabilities are at most \(e=2\ell e^{-u}\).
If \(r\le1\) and \(e<1\), with the score-bound hypotheses, the
total-variation norm is at most
\[
  2\left(\frac{\exp(2d)}{1-e}-1\right)+4e,
  \qquad d=CW\ell r^3+L\ell r.
\]

### Brownian bridge for the nonlinear ring reference

[PinnedRingGibbsBridgePathLimit.lean](NHBandPoisson/PinnedRingGibbsBridgePathLimit.lean)
transfers the quadratic bridge limit through the total-variation
estimate. The common path map reads the interpolated prefix sums
of the zero-sum increments. The comparison requires the cubic,
linear, and exterior errors to vanish.

[PinnedRingGibbsLogWidthLimit.lean](NHBandPoisson/PinnedRingGibbsLogWidthLimit.lean)
verifies these conditions with a cutoff parameter \(u=2\log W\).
As the ring length \(\ell\) tends to infinity, the
\(\sqrt{W/\ell}\)-scaled log-mass path under the normalized
positive Gibbs reference in Theorem 1.1 converges in the uniform
topology to the bridge with covariance
\(3(\min(s,t)-st)/(2(1-|z|^2))\), provided
\(\ell(\log W)^{3/2}/\sqrt W\to0\).
The convergence statement concerns the normalized reference law.

### Log-mass range of the ring reference

[RingLogMassRangeLimit.lean](NHBandPoisson/RingLogMassRangeLimit.lean)
shows that the continuous interpolated range is exactly the maximum
of the pairwise block log-mass differences. Every interpolated
value is a convex combination of adjacent site values, including
across the closing bond. Under the same length condition, the
\(\sqrt{W/\ell}\)-scaled range converges to the Brownian bridge range.

[RingLogMassRangeKuiperLaw.lean](NHBandPoisson/RingLogMassRangeKuiperLaw.lean)
identifies the full limiting tail through the checked Kuiper law.
For \(a=2(1-|z|^2)/3\) and \(x>0\), the tail is
\[
  2\sum_{m=1}^\infty (4am^2x^2-1)e^{-2am^2x^2}.
\]
The limiting law has no atoms, so finite-size tail probabilities
converge at every real threshold.

### Wider window from coordinate moments

[QuadraticRingEnergyLocalCubes.lean](NHBandPoisson/QuadraticRingEnergyLocalCubes.lean)
checks the local remainder in (1.3), bounded by
\(C\sum_j |y_j|^3\) on the unit increment cube.
[PinnedRingGibbsMomentComparison.lean](NHBandPoisson/PinnedRingGibbsMomentComparison.lean)
uses bounded exponential moments of \(\sqrt W|y_j|\) on the
score cube under both probability laws. The mean absolute log
weight difference there is at most \(C\ell/\sqrt W\).

[PinnedRingGibbsRootWidthLimit.lean](NHBandPoisson/PinnedRingGibbsRootWidthLimit.lean)
verifies the same nonlinear reference bridge limit as
\(W,\ell\to\infty\) under the weaker condition \(\ell/\sqrt W\to0\).
[RingReferenceRootWidthRange.lean](NHBandPoisson/RingReferenceRootWidthRange.lean)
gives the range law and Kuiper tail limits under this condition.

### Fluctuations of the normalized block masses

[RingBlockMassFluctuationLimit.lean](NHBandPoisson/RingBlockMassFluctuationLimit.lean)
converts the nonlinear reference log-mass path limit to the
fluctuations of the normalized block masses \(p_j\).
The continuous readout has site values
\(\sqrt{W/\ell}(\ell p_j-1)\). Its uniform-topology limit is the
Brownian bridge with its spatial mean subtracted. The interpolated
log profile has the same spatial mean as its discrete site average.

[RingBlockMassSiteLimit.lean](NHBandPoisson/RingBlockMassSiteLimit.lean)
gives a centered Gaussian limit with variance \(1/[8(1-|z|^2)]\)
along any sequence of block sites. For two times separated by
\(d=|s-t|\), the centered path covariance is
\(3(1/12-d(1-d)/2)/[2(1-|z|^2)]\).

### Window from the centered exponential-moment comparison

[QuadraticRingGaussianInnovation.lean](NHBandPoisson/QuadraticRingGaussianInnovation.lean)
represents the quadratic increment law as a cyclic linear image of
independent real standard Gaussians followed by mean removal.
The factor has an absolute column-sum bound of order \(W^{-1/2}\).

[PinnedRingGibbsClippedComparison.lean](NHBandPoisson/PinnedRingGibbsClippedComparison.lean)
checks a centered exponential-moment bound for the log-weight
correction on the increment cube. The proof extends the correction
by clipping and removing the mean, and compares the two normalized
tilts using their agreement on the cube.
[RingReferenceLogSquaredWidthObservations.lean](NHBandPoisson/RingReferenceLogSquaredWidthObservations.lean)
extends the bridge, Kuiper range, and normalized block-mass limits
to \(\ell(\log W)^2/W\to0\).

### Actual conditional eigenline bridge near the origin

[OriginJacobianSlope.lean](NHBandPoisson/OriginJacobianSlope.lean)
bounds changes of the log of the exact origin Jacobian by 32 times the
sum of the absolute increment changes. The positive Gram representation
controls each row. A feasible assignment of the remaining rows to cycle
edges bounds the number of row contributions per neighborhood and cancels
the product of pinned masses.

[OriginEigenlineBridge.lean](NHBandPoisson/OriginEigenlineBridge.lean)
gives the Brownian bridge limit for the scaled interpolated log-mass
profile of either actual conditional eigenline at zero. The variance
coefficient is \(3/2\) and the length window is
\(\ell(\log W)^2/W\to0\).
[OriginProfileObservations.lean](NHBandPoisson/OriginProfileObservations.lean)
gives the Kuiper range limit at every real threshold, the centered bridge
limit for the normalized block-mass fluctuations, and the centered
Gaussian limit of variance \(1/8\) along any sequence of blocks.

[SmallEnergyEigenlineBridge.lean](NHBandPoisson/SmallEnergyEigenlineBridge.lean)
extends the actual left and right conditional log-mass path limits to any
spectral sequence in the unit disk with bounded \(W|z|^2\). The energy
change from zero is included in the log tilt with a global Lipschitz
constant controlled by the same bound. The limit is the origin bridge
for all such sequences.

### Open quadratic paths and boundary energy

[QuadraticOpenBulkEndpoint.lean](NHBandPoisson/QuadraticOpenBulkEndpoint.lean)
realizes the endpoint variance and the exponential terminal tilt in a
coupled Gaussian increment model. Its precision uses the bulk
coefficients and the differences between consecutive increments in a
path. For \(M\) increments the endpoint variance is
\(3M/[2W(1-q)]\). The terminal tilt adds half this variance to the
endpoint mean and gives the negative \(3/4\)-moment
\(\exp[-9M/(64W(1-q))]\).

[QuadraticOpenBulkCenteredPathCoupling.lean](NHBandPoisson/QuadraticOpenBulkCenteredPathCoupling.lean)
uses the single removed difference to couple the centered open and ring
paths through one Gaussian direction. The probability that their
scaled uniform distance exceeds \(\varepsilon\) is bounded by
\(81/[M(1-q)^3\varepsilon^2]\).
[QuadraticOpenBulkTiltedPath.lean](NHBandPoisson/QuadraticOpenBulkTiltedPath.lean)
gives the exact independence of the centered path and the endpoint
under the terminal tilt.
[QuadraticOpenBulkBrownianScaling.lean](NHBandPoisson/QuadraticOpenBulkBrownianScaling.lean)
gives the drift-removed Brownian limit with variance coefficient
\(3/[2(1-q)]\) for any positive width schedule. When \(M/W\to\alpha\),
[QuadraticOpenBulkFiniteRatioDrift.lean](NHBandPoisson/QuadraticOpenBulkFiniteRatioDrift.lean)
gives the limit with the linear drift
\(t\mapsto 3t\sqrt{\alpha}/[4(1-q)]\) retained.

[OpenPathFlatEnergyHessian.lean](NHBandPoisson/OpenPathFlatEnergyHessian.lean)
computes the derivatives of the exact open path potential at the flat
profile. In a direction \(h\) the first derivative is a boundary term
and includes the adjustment for the terminal coefficient. The second
derivative adds \((4q-1)(h_0^2+h_{M-1}^2)/12\) to the coupled bulk
quadratic form. Each endpoint energy has second derivative
\(h_i^2/4\) for every terminal coefficient.

### Nonlinear compensated Gibbs law at fixed length

[OpenPathCompensatedCoercivity.lean](NHBandPoisson/OpenPathCompensatedCoercivity.lean)
bounds the exact potential after subtraction of its flat tangent by a
positive constant times \(\sum_i\min(y_i^2,|y_i|)\) when
\(0\le q<2/3\) and the terminal coefficient lies in \([0,2/3]\).
The homogeneous potential at \(q=2/5\) has zero flat tangent and a unique
flat minimum.

[OpenPathFlatPrecision.lean](NHBandPoisson/OpenPathFlatPrecision.lean)
proves positivity of the exact flat precision. In the Gaussian model with
the linear boundary term removed, the endpoint variance differs from the
bulk prediction by at most a constant times \(1/W\), uniformly in chain
length. The reweighted endpoint has mean equal to half its corrected
variance. [OpenPathFlatEndpointVariance.lean](NHBandPoisson/OpenPathFlatEndpointVariance.lean)

[OpenPathCompensatedGibbsScaling.lean](NHBandPoisson/OpenPathCompensatedGibbsScaling.lean)
proves total variation convergence at each fixed chain length. Scaling all
increments by \(\sqrt W\) gives the centered Gaussian with the exact flat
precision as \(W\to\infty\). The logarithmic prefactor may depend on width
if its change from the flat profile is bounded by a fixed constant times
\(\sum_i|y_i|\).

### Open path Brownian limits

[OpenPathBoundaryInverseControl.lean](NHBandPoisson/OpenPathBoundaryInverseControl.lean)
writes the changes in the inverse precision as two rank-one updates.
Their coefficients and the sums of absolute coordinates of their directions
have bounds independent of chain length. Gaussian couplings transfer the
Brownian limit to the exact flat Hessian at every positive width schedule.
[OpenPathFlatBrownianLimit.lean](NHBandPoisson/OpenPathFlatBrownianLimit.lean)

[OpenPathCompensatedBrownianLimit.lean](NHBandPoisson/OpenPathCompensatedBrownianLimit.lean)
gives a width-index threshold at each length for the nonlinear compensated
Gibbs law. Along any sequence eventually above those thresholds, the
interpolated cumulative path scaled by \(\sqrt{W/M}\) converges weakly in the
uniform norm to Brownian motion with variance coefficient \(3/[2(1-q)]\).
The threshold is obtained from fixed-length total variation convergence.

[OpenPathCompensatedPolynomialWidth.lean](NHBandPoisson/OpenPathCompensatedPolynomialWidth.lean)
gives an explicit window \(M/W^{1/5}\to0\) for the same nonlinear path
limit when the log prefactor has a length-uniform slope bound. The
comparison controls the log error on the increment box by the uniform
third derivative bound. The compensated energy's coercivity controls the
integral outside that box. Scaling the increments by \(\sqrt W\) gives
vanishing total variation from the Gaussian with the exact flat Hessian.

[OpenPathCompensatedCubeRootWidth.lean](NHBandPoisson/OpenPathCompensatedCubeRootWidth.lean)
extends the window to \(M/W^{1/3}\to0\). The cubic remainder on a radius-\(R\)
increment ball is bounded by a constant times \(R\sum_i y_i^2\). The
coercivity estimate controls the exterior integral for that ball, giving
the same total variation and Brownian path limits throughout the wider
window.

### Conditional eigenline bridge at shrinking spectral points

[ShrinkingEnergyEigenlineBridge.lean](NHBandPoisson/ShrinkingEnergyEigenlineBridge.lean)
allows the degree of the positive Gram expansion and the exact log
prefactor slope to grow with width. For \(\ell\to\infty\) and \(W\to\infty\),
the actual conditional left and right log-mass increment laws converge
in total variation to the origin quadratic law under
\(\ell(\log W+W|z|^2)^2/W\to0\). The scaled paths converge weakly in the
uniform topology to the Brownian bridge with variance coefficient \(3/2\).

[ShrinkingEnergyProfileObservations.lean](NHBandPoisson/ShrinkingEnergyProfileObservations.lean)
gives the separate sufficient conditions \(\ell(\log W)^2/W\to0\) and
\(\ell W|z|^4\to0\). The actual conditional right log-mass range has the
Kuiper limit at all thresholds. Its normalized block-mass path converges
to the centered bridge, with limiting Gaussian variance \(1/8\) at each
sequence of block sites.

[RingAmplitudeSquareRootSlope.lean](NHBandPoisson/RingAmplitudeSquareRootSlope.lean)
sharpens the slope to \(44+24\sqrt{3W}|z|\) using the relative changes in
the centered covariance and in the rank-one mean term.
[LengthEnergyEigenlineBridge.lean](NHBandPoisson/LengthEnergyEigenlineBridge.lean)
applies this bound while retaining the varying spectral parameter in the
quadratic comparison. The total variation and bridge limits hold under
\(\ell(\log W)^2/W\to0\) and \(\ell|z|^2\to0\).
[UniformShrinkingEnergyEigenlineBridge.lean](NHBandPoisson/UniformShrinkingEnergyEigenlineBridge.lean)
makes the limits uniform over disks of radius \(r\) with \(\ell r^2\to0\).
[LengthEnergyProfileObservations.lean](NHBandPoisson/LengthEnergyProfileObservations.lean)
gives the range and mass conclusions in the same spectral window.

### Gaussian shell comparison for the open Gibbs law

[OpenPathCompensatedShellComparison.lean](NHBandPoisson/OpenPathCompensatedShellComparison.lean)
uses the exact open Gaussian to control the inner comparison and the
intermediate shells. The change in the Gaussian partition from decreasing
precision by a factor \(1-b\) is bounded by \(\exp(bM)\). The coordinate
tails yield a summable shell bound, and the global coercivity estimate
controls the exterior of a fixed cube.
[OpenPathCompensatedSqrtLogWidth.lean](NHBandPoisson/OpenPathCompensatedSqrtLogWidth.lean)
gives the Gaussian total variation and Brownian path limits under
\(M\sqrt{\log W/W}\to0\).

[OpenPathTwoFifthsBrownian.lean](NHBandPoisson/OpenPathTwoFifthsBrownian.lean)
identifies the normalized homogeneous Gibbs law at \(q=2/5\) with the
compensated law at zero log tilt. Its scaled path converges to Brownian
motion with variance coefficient \(5/2\) under the same width condition.

### Linear terminal tilt and endpoint comparison

The terminal tilt by half the endpoint sum translates the exact flat
Gaussian by its covariance applied to half the all-ones vector. The
inverse precision responds to this vector with a bulk constant and a
correction whose sum of absolute coordinates stays bounded. When
(M/W\to\alpha), the tilted path converges to Brownian motion with
variance coefficient (3/[2(1-q)]) and mean
(3t\sqrt{\alpha}/[4(1-q)]).
[OpenPathFlatTiltedDrift.lean](NHBandPoisson/OpenPathFlatTiltedDrift.lean)

Reversing the order and changing the sign of the increments preserves
the homogeneous Gibbs law at (q=2/5). With endpoint sum (S), the
expectation of (\exp(-3S/4)) under the terminal tilt is the ratio of
the untilted exponential moments at (1/4) and (1/2).
[OpenPathTwoFifthsEndpointSymmetry.lean](NHBandPoisson/OpenPathTwoFifthsEndpointSymmetry.lean)

The shell comparison bounds the unnormalized outside-cube integral
relative to the Gaussian normalizer by (o(M/W)) for any fixed
log-tilt slope. The central comparison also controls the density
difference weighted by the scaled endpoint square.
[OpenPathCompensatedSqrtLogWidth.lean](NHBandPoisson/OpenPathCompensatedSqrtLogWidth.lean)
[OpenPathCompensatedEndpointSquareLocal.lean](NHBandPoisson/OpenPathCompensatedEndpointSquareLocal.lean)

### Homogeneous Gibbs endpoint moment

Let (M) be the number of open increments and let (S) be their sum.
At (q=2/5), under (M\to\infty), (W\to\infty), and
(M\sqrt{\log W/W}\to0), the homogeneous Gibbs law satisfies
((\mathbb E\exp(tS)-1)/(M/W)\to 5t^2/4) for every fixed real (t).
For the same law tilted by (\exp(S/2)), the corresponding limit for
((1-\mathbb E_{\mathrm{tilt}}\exp(-3S/4))/(M/W)) is (15/64).
The proof uses the exact Gaussian fourth moment to control the weighted
exterior and the two fixed endpoint log tilts to control the nonlinear
exterior at the required scale.
[OpenPathTwoFifthsEndpointMoment.lean](NHBandPoisson/OpenPathTwoFifthsEndpointMoment.lean)

### Brownian limit for the row-deleted open matrix kernel

[OpenKernelLogIncrementLaw.lean](NHBandPoisson/OpenKernelLogIncrementLaw.lean)
identifies the actual consecutive log block-mass increments of the
terminal-row-deleted kernel with the normalized angular mixture.
[KernelThetaDensity.lean](NHBandPoisson/KernelThetaDensity.lean) gives
the squared terminal-angle coordinate its beta density. The angular
integral has a uniform log-slope bound after clipping its rate. At
squared spectral radius (2/5), the clipped density agrees with the
actual density on the unit increment cube. Half of the compensated
energy controls the outside-cube integrals.

If the number (M) of open increments and the width (W) tend to
infinity with (M\sqrt{\log W/W}\to0), the square-root-width scaled
actual increments converge in total variation to the corresponding
flat Gaussian sequence. Their interpolated cumulative log-mass path,
scaled by (sqrt{W/M}), converges weakly in the uniform topology to
Brownian motion with variance coefficient (5/2).
[OpenKernelTwoFifthsBrownian.lean](NHBandPoisson/OpenKernelTwoFifthsBrownian.lean)

At the same radius and width scaling, the actual endpoint
(sqrt{W/M}\log(\mu_{\mathrm{last}}/\mu_{\mathrm{first}})) converges
to a centered Gaussian of variance (5/2). Its second moment converges
to (5/2) as well. The upper maximum of the interpolated path converges
to the absolute value of that Gaussian.
[OpenKernelTwoFifthsPathObservations.lean](NHBandPoisson/OpenKernelTwoFifthsPathObservations.lean)
[OpenKernelTwoFifthsMomentReadout.lean](NHBandPoisson/OpenKernelTwoFifthsMomentReadout.lean)

For every fixed real (t), the actual endpoint logarithm
(S=\log(\mu_{\mathrm{last}}/\mu_{\mathrm{first}})) also satisfies
((\mathbb E\cosh(tS)-1)/(M/W)\to5t^2/4) in this window. The angular
density comparison controls the weighted error at the smaller scale (M/W).
[OpenKernelTwoFifthsEvenMomentReadout.lean](NHBandPoisson/OpenKernelTwoFifthsEvenMomentReadout.lean)

### Square-root width window

For (q\in[1/4,1/2]), three rank-one precision updates transform the
cyclic Gaussian innovation into the exact open Gaussian. Its linear
input factor has absolute column sums bounded uniformly in (M).
Gaussian concentration controls the clipped sum of coordinate cubics
on increments of radius (W^{-3/8}). The remaining shells have
exponentially small mass. This yields Gaussian total variation and the
Brownian path limit for the compensated Gibbs law when
(M/\sqrt W\to0).
[OpenPathCompensatedSqrtWidth.lean](NHBandPoisson/OpenPathCompensatedSqrtWidth.lean)

At (|z|^2=2/5), the actual terminal-row-deleted kernel satisfies the
same Gaussian comparison and variance-(5/2) Brownian path limit
under (M/\sqrt W\to0).
[OpenKernelTwoFifthsSqrtWidth.lean](NHBandPoisson/OpenKernelTwoFifthsSqrtWidth.lean)

[OpenKernelTwoFifthsSqrtWidthMomentReadout.lean](NHBandPoisson/OpenKernelTwoFifthsSqrtWidthMomentReadout.lean)
extends the second moment of the actual row-deleted kernel's scaled endpoint log-mass ratio
to $M/\sqrt W\to0$ at $|z|^2=2/5$. The moment converges to $5/2$ as $M,W\to\infty$.
The proof pairs the clipped cubic comparison with a Gaussian fourth moment
and uses the endpoint-tilted shell bounds to control the exterior at scale $M/W$.

[OpenKernelTwoFifthsSqrtWidthEvenMomentReadout.lean](NHBandPoisson/OpenKernelTwoFifthsSqrtWidthEvenMomentReadout.lean)
proves $(\mathbb E[\cosh(tS)]-1)/(M/W)\to 5t^2/4$ under $M/\sqrt W\to0$
for every fixed real $t$ at $|z|^2=2/5$. Here $S$ is the unscaled endpoint
log-mass ratio of the actual row-deleted kernel. The exact Gaussian second
moment of $\cosh(tS)-1$ gives the weighted comparison at scale $M/W$.

[OpenKernelTwoFifthsThreeFifthsWidth.lean](NHBandPoisson/OpenKernelTwoFifthsThreeFifthsWidth.lean)
extends the actual row-deleted kernel's Gaussian total variation and Brownian log-mass
limits to $M/W^{3/5}\to0$ at $|z|^2=2/5$, with Brownian variance coefficient $5/2$.
The signed Taylor remainder has a Lipschitz coefficient proportional to the square
of the increment cutoff. Centering that error under the exact open Gaussian and
using a cutoff of $W^{-2/5}$ in unscaled coordinates controls its fluctuations and the exterior shells.

[OpenKernelTwoFifthsThreeFifthsPathObservations.lean](NHBandPoisson/OpenKernelTwoFifthsThreeFifthsPathObservations.lean)
gives the actual row-deleted kernel's Gaussian endpoint and folded-Gaussian upper
maximum under $M/W^{3/5}\to0$. The same centered density comparison works for
nonnegative tests with bounded Gaussian second moment and an endpoint exponential envelope.

[OpenKernelTwoFifthsThreeFifthsMomentReadout.lean](NHBandPoisson/OpenKernelTwoFifthsThreeFifthsMomentReadout.lean)
extends both actual endpoint moment limits to $M/W^{3/5}\to0$ at $|z|^2=2/5$.
The scaled endpoint log-mass ratio has second moment tending to $5/2$.
If $S$ is the unscaled log-mass ratio, then $(\mathbb E[\cosh(tS)]-1)/(M/W)\to5t^2/4$
for every fixed real $t$. The centered density comparison transfers these moments
through the angular average and its partition function.

[OpenKernelTwoFifthsSignedEndpointReadout.lean](NHBandPoisson/OpenKernelTwoFifthsSignedEndpointReadout.lean)
proves $(1-\mathbb E e^{-tS})/(M/W)\to(5/4)(t-t^2)$ for the actual row-deleted
Gaussian kernel at $|z|^2=2/5$ when $W^{1/5}/M\to0$ and $M/W^{3/5}\to0$.
Here $S$ is the log of the last-to-first block-mass ratio. At $t=3/4$
the coefficient is $15/64$. [OpenKernelTwoFifthsEndpointMean.lean](NHBandPoisson/OpenKernelTwoFifthsEndpointMean.lean)
gives $\mathbb E[S]/(M/W)\to5/4$ in the same window.
The proof uses the bulk angular log slope of one half and the exact
quadratic shift along the inverse-precision response.

[OpenKernelTwoFifthsEndpointWide.lean](NHBandPoisson/OpenKernelTwoFifthsEndpointWide.lean)
extends the signed exponential and mean expansions to the full
$M/W^{3/5}\to0$ window with $M,W\to\infty$. A clipped fourth-power weight
bounds the translation error at the endpoints. Its average vanishes
under each fixed exponential tilt.

[OpenKernelNearTwoFifthsBrownianLimit.lean](NHBandPoisson/OpenKernelNearTwoFifthsBrownianLimit.lean)
allows the spectral parameter to vary with width. If
$\sqrt W\,|\lvert z\rvert^2-2/5|$ is bounded and $M\log W/\sqrt W\to0$,
the actual scaled increments converge in total variation to the exact open
Gaussian tilted by a linear difference of the first and last increments.
Its inverse-precision shift has bounded sum of absolute coordinates, so the
interpolated log-mass path still converges to Brownian motion with variance
coefficient $5/2$ as $M,W\to\infty$.

[OpenKernelNearTwoFifthsBoundaryPair.lean](NHBandPoisson/OpenKernelNearTwoFifthsBoundaryPair.lean)
gives the joint law of the first and last scaled increments in this window.
If $\sqrt W(\lvert z\rvert^2-2/5)\to\eta$, the pair tends to independent
Gaussians with common variance $v=180/(45+4\sqrt{63})$ and means
$5\eta v/12$ and $-5\eta v/12$. The inverse precision response is
asymptotic to a geometric profile with ratio $\sqrt{63}-8$.
The endpoint sum and the upper maximum also retain their Gaussian and
absolute-Gaussian limits.

The varying-radius path, endpoint, maximum, and boundary-pair limits also
hold under $M/\sqrt W\to0$. The proof integrates the radius perturbation
using Gaussian quadratic exponential moments, with an exterior shell
bound at the same logarithmic cutoff.

[OpenKernelNearTwoFifthsThreeFifthsReadout.lean](NHBandPoisson/OpenKernelNearTwoFifthsThreeFifthsReadout.lean)
extends these varying-radius limits to $M/W^{3/5}\to0$. The compensated
energy at the varying radius is incorporated into the centered
log-density error. A widened Gaussian bounds the remaining shells,
and the normalized exterior vanishes at scale $M/W$.

[OpenKernelNearTwoFifthsJointPath.lean](NHBandPoisson/OpenKernelNearTwoFifthsJointPath.lean)
proves joint convergence of the full log-mass path and the two boundary
increments under the same varying-radius and width assumptions. The
limit is the product of the Brownian path law and the shifted Gaussian
boundary-pair law. The Gaussian regression onto the boundary pair has
uniformly bounded absolute column sums, so removing that regression
changes the scaled path by a quantity that vanishes in probability.

[OpenKernelNearTwoFifthsConditionedPath.lean](NHBandPoisson/OpenKernelNearTwoFifthsConditionedPath.lean)
gives the same Brownian limit when conditioning on a fixed event of the
boundary pair with positive limiting probability and null limiting
frontier. In particular, each boundary increment may be restricted to
an arbitrary nonempty bounded open interval.

[OpenKernelNearTwoFifthsEndpointMoments.lean](NHBandPoisson/OpenKernelNearTwoFifthsEndpointMoments.lean)
extends the actual endpoint second moment and even exponential expansion to
the varying-radius three-fifths window. The scaled second moment tends to
$5/2$, and $(\mathbb E\cosh(tS)-1)/(M/W)\to 5t^2/4$ for each fixed $t$.
The Gaussian reference sum retains its exact centered law under the
antisymmetric tilt. Exponentially weighted exterior bounds justify the
moment comparison with the actual kernel.

[OpenKernelNearTwoFifthsSignedEndpoint.lean](NHBandPoisson/OpenKernelNearTwoFifthsSignedEndpoint.lean)
extends the signed exponential and first-moment expansions to this same
varying-radius window. At each radius the inverse precision response to
constant forcing is invariant under reversal, so the antisymmetric tilt
cancels during the endpoint translation. The limits are
$(1-\mathbb E e^{-tS})/(M/W)\to(5/4)(t-t^2)$ and
$\mathbb E[S]/(M/W)\to 5/4$. At $t=3/4$ the coefficient is $15/64$.

[OpenKernelNearTwoFifthsTwoThirdsReadout.lean](NHBandPoisson/OpenKernelNearTwoFifthsTwoThirdsReadout.lean)
extends the varying-radius Gaussian comparison, Brownian path, Gaussian
endpoint, absolute-Gaussian maximum, and joint and conditional boundary
readouts to $M/W^{2/3}\to0$. The proof centers the clipped log-density
ratio separately on the shells between the twelfth-root and sixth-root
cutoffs. The centered shell bound and the exterior bound overlap at the
sixth-root cutoff.

[OpenKernelNearTwoFifthsTwoThirdsEndpointMoments.lean](NHBandPoisson/OpenKernelNearTwoFifthsTwoThirdsEndpointMoments.lean)
extends the scaled endpoint second moment and even exponential expansion
to the same two-thirds width window. The exterior estimate controls each
fixed signed exponential weight of the endpoint sum at scale $M/W$.

[OpenKernelNearTwoFifthsTwoThirdsSignedEndpoint.lean](NHBandPoisson/OpenKernelNearTwoFifthsTwoThirdsSignedEndpoint.lean)
gives the signed expansion $(1-\mathbb E e^{-tS})/(M/W)\to(5/4)(t-t^2)$
and the mean $\mathbb E S/(M/W)\to5/4$ in the two-thirds width window.
The translation estimate applies at the twelfth-root cutoff, where the
weighted exterior mass is $o(M/W)$. At $t=3/4$ the deficit coefficient
is $15/64$.

[OpenKernelNearTwoFifthsLogSquaredWidthReadout.lean](NHBandPoisson/OpenKernelNearTwoFifthsLogSquaredWidthReadout.lean)
extends the Gaussian comparison, Brownian path, endpoint and maximum laws,
and joint and conditional boundary limits to $M(\log W)^2/W\to0$
with $M,W\to\infty$ and $\sqrt W\,|\lvert z\rvert^2-2/5|$ bounded.
Clipping the actual log-density ratio changes its quadratic tail bound
only at increments exceeding the central cutoff. Contracting those
increments in the Gaussian comparison gives summable bounds over their
possible index sets.

[OpenKernelNearTwoFifthsLogSquaredWidthEndpointMoments.lean](NHBandPoisson/OpenKernelNearTwoFifthsLogSquaredWidthEndpointMoments.lean)
and [OpenKernelNearTwoFifthsLogSquaredWidthSignedEndpoint.lean](NHBandPoisson/OpenKernelNearTwoFifthsLogSquaredWidthSignedEndpoint.lean)
give the same endpoint second moment, even exponential moment, signed
exponential deficit, and first moment throughout this longer path range.

[OpenKernelNearTwoFifthsSublinearWidthReadout.lean](NHBandPoisson/OpenKernelNearTwoFifthsSublinearWidthReadout.lean)
extends the actual Gaussian comparison, Brownian path, endpoint and
maximum laws, and joint and conditional boundary limits to the full
$M/W\to0$ range, with $M,W\to\infty$ and
$\sqrt W\,|\lvert z\rvert^2-2/5|$ bounded. The centered Gaussian
exponential moments are controlled by the squared gradient of the smooth
clipped energy. Its bound is a sum of clipped fourth powers divided by $W$.
Gaussian rotation and scalar exponential estimates give an exponent of
order $M/W$. The sparse exterior estimate transfers the result to the
hard-clipped density ratio.

[OpenKernelNearTwoFifthsSublinearWidthEndpointMoments.lean](NHBandPoisson/OpenKernelNearTwoFifthsSublinearWidthEndpointMoments.lean)
and [OpenKernelNearTwoFifthsSublinearWidthSignedEndpoint.lean](NHBandPoisson/OpenKernelNearTwoFifthsSublinearWidthSignedEndpoint.lean)
give the endpoint second moment, even exponential moment, signed
exponential deficit, and first moment throughout the sublinear range.

[OpenKernelNearTwoFifthsBoundaryWindow.lean](NHBandPoisson/OpenKernelNearTwoFifthsBoundaryWindow.lean)
gives joint convergence of the Brownian path and any fixed number of
increments measured inward from both ends. Each end has the same covariance
$G_{ij}=A r^{|i-j|}+(v-A)r^{i+j}$, where $r=\sqrt{63}-8$,
$A=45/(2\sqrt{63})$, and $v=180/(45+4\sqrt{63})$. The means at distance $i$
from the ends are $\pm(5\eta/12)v r^i$. The two Gaussian end vectors and the
Brownian path are independent. The conditional path has the same Brownian
limit for every fixed boundary event of positive limiting probability
with null limiting frontier, including arbitrary products of nonempty
open intervals.

[OpenKernelNearTwoFifthsBoundarySequences.lean](NHBandPoisson/OpenKernelNearTwoFifthsBoundarySequences.lean)
extends the joint limit to both infinite end sequences in the product
topology. The Brownian path and the two end sequences are independent.
Each end sequence follows the recursion $X_{j+1}=r X_j+\xi_{j+1}$,
with Gaussian $X_0$ of variance $v$ and mean $\pm 5\eta v/12$.
The independent centered Gaussian inputs $\xi_j$ have variance $A(1-r^2)$.

[RingEigenlineSublinearWidth.lean](NHBandPoisson/RingEigenlineSublinearWidth.lean)
gives the periodic Gibbs reference Brownian bridge limit for fixed bulk
energy throughout $M/W\to0$ with $M,W\to\infty$. The clipped energy has
a squared gradient controlled by the sum of clipped fourth powers.
Gaussian rotation then gives centered exponential moments of order
$\exp(O(M/W))$. The same sublinear length condition gives the variance-$3/2$
bridge for the actual left and right eigenlines at the origin and when
$W|z|^2$ stays bounded. At the origin the scaled log-mass range has the
corresponding Kuiper law, and the scaled single-block mass has a centered
Gaussian limit of variance $1/8$.

[RingEigenlineLengthEnergySublinearWidth.lean](NHBandPoisson/RingEigenlineLengthEnergySublinearWidth.lean)
extends the actual ring bridge to $M|z|^2\to0$ when $M/W\to0$.
The log-prefactor slope is allowed to grow with $W$ up to the condition
$M L^2/W\to0$ and the Gaussian energy may vary inside a fixed bulk region.
The left and right bridge convergence is uniform over disks with
$M r^2\to0$. The range and normalized block-mass laws hold along every
spectral sequence in this regime.

[PinnedRingGibbsVaryingEnergyPathLimit.lean](NHBandPoisson/PinnedRingGibbsVaryingEnergyPathLimit.lean)
gives the nonlinear Gibbs bridge for any convergent sequence of bulk
energies with $M/W\to0$ and $M L^2/W\to0$. The limiting Brownian bridge has
variance rate $3/(2(1-q_0))$, where $q_0$ is the limiting energy.
The cyclic Gaussian path and the independent-input bridge use the same
Gaussian vector. Their uniform error is bounded by a constant times the
maximum input divided by $\sqrt M$.

[RingEigenlineBoundedWidthTightness.lean](NHBandPoisson/RingEigenlineBoundedWidthTightness.lean)
proves tightness of the actual left and right scaled ring log-mass paths
when both $M/W$ and $M|z|^2$ stay bounded. The centered clipped tilt has
uniformly bounded exponential moments at both signs. Each law bounds
its event probabilities by a constant times the square root of the
corresponding probability under the other law plus a vanishing cutoff error.

[RingEigenlineBoundedWidthWeakLimits.lean](NHBandPoisson/RingEigenlineBoundedWidthWeakLimits.lean)
shows that every weak subsequential limit of either eigenline path law in
this regime is mutually absolutely continuous with the variance-rate
$3/2$ Brownian bridge. For every Borel event, each law bounds its probability
by a common constant times the square root of the other law's probability. The comparison passes to weak limits by taking closed-set
neighborhoods with null boundaries for both limiting measures.

[RingSmoothClippedEnergyGradientLipschitz.lean](NHBandPoisson/RingSmoothClippedEnergyGradientLipschitz.lean)
gives a dimension-independent Lipschitz bound of order $T/\sqrt W$
for the derivative of the smoothly clipped nonlinear energy in the
standardized increment coordinates. The local score remainder has a
Lipschitz constant of order the radius of the score cube.

[PinnedRingGibbsCriticalBridge.lean](NHBandPoisson/PinnedRingGibbsCriticalBridge.lean)
gives the nonlinear Gibbs Brownian bridge when $M/W$ stays bounded,
the bulk energies converge to $q_0$, and the log-prefactor slopes satisfy
$M L^2/W\to0$. The variance rate is $3/(2(1-q_0))$. In particular this
holds for the full nonlinear energy with a constant prefactor. The
cyclic innovation commutes with rotations and annihilates the constant
direction, so the clipped energy has mean derivative zero in every
Gaussian direction. Removing a unit Gaussian coordinate changes the
energy by a vanishing mean amount. This yields convergence of the
characteristic functions of every continuous linear path observable.

[CriticalRingMassPathLaw.lean](NHBandPoisson/CriticalRingMassPathLaw.lean)
takes a log-mass path limit $X$ at $M/W\to r$ to the normalized
block-mass profile $e^{\sqrt{r}X(t)}/\int_0^1 e^{\sqrt{r}X(s)}\,ds$.
The finite readout at a block site equals $M$ times its block mass.
For the actual left and right eigenlines at bounded $M|z|^2$, every
subsequence has a further mass-profile limit mutually absolutely
continuous with this readout of the variance-rate $3/2$ Brownian bridge.
[CriticalRingMassStatistics.lean](NHBandPoisson/CriticalRingMassStatistics.lean)
gives joint convergence of the relative block participation
$M\sum_j p_j^2$ and entropy deficit $\sum_j p_j\log(Mp_j)$ along
convergent mass-profile laws.

[RingCriticalQuadraticVariation.lean](NHBandPoisson/RingCriticalQuadraticVariation.lean)
identifies the dyadic quadratic variation of limiting log-mass profiles
near the origin as $3/2$ almost surely. For logarithms of normalized
block-mass limits at $M/W\to r$, it is $3r/2$. Mass-profile limits at
distinct ratios are therefore mutually singular. The two-sided event
bounds also give inverse-square tails for the density relative to the
corresponding bridge law and for the reverse density.

[RingEigenlineCriticalDensitySquareMoment.lean](NHBandPoisson/RingEigenlineCriticalDensitySquareMoment.lean)
gives a uniform bound on the second moments of both densities for the
left and right log-mass subsequential limits. The signed exponential
moment estimates yield quadratic bounds on bounded continuous tests,
which pass to the weak limit before recovering the density moments.

[CriticalRingBlockEquidistribution.lean](NHBandPoisson/CriticalRingBlockEquidistribution.lean)
shows that when $M/W\to r>0$ and $M|z|^2$ stays bounded, the probability
that all left or right scaled block masses lie within a vanishing
tolerance of one tends to zero. Dyadic log-quadratic variation excludes
the constant profile in every subsequential limit. Monotonicity of the
exponential on each interpolation cell identifies the shrinking-ball
event with the finite block condition.

[CriticalRingEquidistributionCounts.lean](NHBandPoisson/CriticalRingEquidistributionCounts.lean)
makes the bound uniform over spectral disks with bounded $M|z|^2$.
The expected count of such marks in any Borel subwindow is a vanishing
fraction of its expected eigenvalue count. In windows of bounded
expected count, the probability of even one such left or right
eigenline tends to zero.

[CriticalRingCalibratedOriginDisk.lean](NHBandPoisson/CriticalRingCalibratedOriginDisk.lean)
constructs disks of radius at most $2/\sqrt N$ with a prescribed expected
count $0<\tau\le 3/(4e^{24})$. The critical flatness conclusion applies
in these disks.

[RingBlockMassMaximumLimit.lean](NHBandPoisson/RingBlockMassMaximumLimit.lean)
shows that when $M/W\to0$ and $M|z|^2\to0$, the largest absolute
deviation of the scaled block masses from one, divided by $\sqrt{M/W}$,
converges to the sup norm of the spatially centered Brownian bridge.
Its distribution is atomless, so the distribution functions converge
uniformly and give the moving-tolerance limits.
[SubcriticalRingCalibratedDisk.lean](NHBandPoisson/SubcriticalRingCalibratedDisk.lean)
transfers the uniform limit to expected marked counts in the calibrated
disks, with limit $\tau$ times the bridge distribution function for
both left and right eigenline marks.

[RingCenteredBridgeMaximumSupport.lean](NHBandPoisson/RingCenteredBridgeMaximumSupport.lean)
shows that the centered-bridge maximum distribution function is
strictly increasing on the nonnegative line.
[RingCenteredBridgeMaximumLogTail.lean](NHBandPoisson/RingCenteredBridgeMaximumLogTail.lean)
gives the sharp logarithmic tail $\log(1-F(x))/x^2\to-4(1-q)$, where
$q$ is the bridge energy. A fixed dyadic grid determines the upper
exponent, and a Gaussian bound controls the remaining finer edges.
One Gaussian coordinate gives the matching lower exponent.

[CriticalRingMassStatisticsGap.lean](NHBandPoisson/CriticalRingMassStatisticsGap.lean)
shows that at a positive critical ratio, relative block participation
is strictly above one and entropy deficit is strictly positive
almost surely in every mass-profile limit covered by the bridge
comparison. The probability that either finite statistic falls within
a vanishing tolerance of its uniform value tends to zero for both
left and right eigenline laws.

[CriticalRingMassMoments.lean](NHBandPoisson/CriticalRingMassMoments.lean)
shows that each critical left or right mass-profile weak limit has
every integer power moment of the mass maximum and relative
participation, and finite $\mathbb E[e^{pH}]$ at every integer
$p\ge 0$, where $H$ is the entropy deficit. The centered-bridge
comparison gives a Gaussian bound in the logarithmic mass threshold.

[SubcriticalRingMassSecondOrderLimit.lean](NHBandPoisson/SubcriticalRingMassSecondOrderLimit.lean)
gives joint convergence of the participation and entropy deficits
multiplied by $W/M$ when $M/W\to0$ and $M|z|^2\to0$. If $X$ is the
spatially centered bridge, the limit is
$(\int_0^1 X(t)^2\,dt,\tfrac12\int_0^1 X(t)^2\,dt)$ for either
eigenline orientation.

[CenteredBridgeEnergyMoments.lean](NHBandPoisson/CenteredBridgeEnergyMoments.lean)
gives mean $1/8$ and variance $1/160$ for this limiting energy at the
origin. The proof subtracts the squared spatial mean from the raw
bridge energy and computes their mixed moment from the Gaussian
fourth-moment identity.

[CenteredBridgeEnergyLaplace.lean](NHBandPoisson/CenteredBridgeEnergyLaplace.lean)
evaluates the transform of the centered bridge energy as $x/\sinh x$
at $x=\sqrt{av/2}$ for Laplace parameter $a>0$ and variance rate
$v=3/(2(1-q))$. Parseval identifies the energy as the sum of two
independent squared Gaussian coordinates at each positive Fourier
frequency, with coordinate variance $v/[4\pi^2(n+1)^2]$ after scaling.

[CenteredBridgeEnergySmallTail.lean](NHBandPoisson/CenteredBridgeEnergySmallTail.lean)
gives the exact rate $\lim_{x\downarrow0}x\log\mathbb P(E\le x)=-v/8$,
equal to $-3/16$ at the origin. The centered energy is a sum of two
independent raw bridge energies, each scaled to variance rate $v/4$,
so its distribution has no atoms.
[SubcriticalRingMassSecondOrderCDF.lean](NHBandPoisson/SubcriticalRingMassSecondOrderCDF.lean)
gives uniform convergence of the joint participation and entropy
threshold probabilities to $F_E(\min(u,2h))$ for both orientations.

[CenteredBridgeEnergyUpperTail.lean](NHBandPoisson/CenteredBridgeEnergyUpperTail.lean)
gives $\mathbb P(E>t)\sim 2e^{-\beta t}$ as $t\to\infty$, with
$\beta=2\pi^2/v$. The two lowest Gaussian modes give an independent
exponential summand. The remaining modes have exponential moment
exactly two at rate $\beta$.

[CenteredBridgeEnergyCDFSeries.lean](NHBandPoisson/CenteredBridgeEnergyCDFSeries.lean)
evaluates the CDF at every $x>0$ as
$2d/(\sqrt{\pi x})\sum_{n\ge0}\exp(-(2n+1)^2d^2/(4x))$,
where $d=\sqrt{v/2}$. 
[CenteredBridgeEnergyLowerTailPrefactor.lean](NHBandPoisson/CenteredBridgeEnergyLowerTailPrefactor.lean)
shows that the first term gives the full small-energy asymptotic.
At the origin, $\sqrt{x}e^{3/(16x)}\mathbb P(E\le x)\to\sqrt{3/\pi}$.

[SubcriticalRingCalibratedSecondOrder.lean](NHBandPoisson/SubcriticalRingCalibratedSecondOrder.lean)
transfers the joint threshold law to physical projector marks and
actual eigenpair counts. In calibrated origin disks with expected
count $\tau$, the expected number passing both thresholds converges
uniformly to $\tau F_E(\min(u,2h))$ for both orientations.
The counting comparison also holds uniformly over Borel subwindows.

[SubcriticalRingMassSecondOrderFiniteMoments.lean](NHBandPoisson/SubcriticalRingMassSecondOrderFiniteMoments.lean)
gives convergence of every joint moment of total degree at most two
for the finite conditional eigenline laws in both orientations. The
participation and entropy means tend to $1/8$ and $1/16$, their
variances to $1/160$ and $1/640$, and their covariance to $1/320$.
The proof combines a width-uniform Gaussian path tail with a Gibbs
comparison whose error remains negligible for polynomially bounded
observables.

[CenteredBridgeEnergyExponentialMoment.lean](NHBandPoisson/CenteredBridgeEnergyExponentialMoment.lean)
gives the exact positive moment-generating function $x/\sin x$ at
$x=\sqrt{av/2}$ for $0<a<2\pi^2/v$. The exponential moment is finite
exactly below this critical parameter. Every fixed mixed moment of
the finite participation and entropy deficits converges to
$\mathbb E[E^{a+b}]/2^b$ for participation degree $a$ and entropy
degree $b$, for either eigenline orientation.

[SubcriticalRingCalibratedMixedMoments.lean](NHBandPoisson/SubcriticalRingCalibratedMixedMoments.lean)
transfers every fixed mixed moment to the expected sum over actual
eigenpairs. One family of origin disks calibrated to count $\tau$
works for all fixed degrees. The expected mixed-power sum tends to
$\tau\mathbb E[E^{a+b}]/2^b$ for left and right eigenline projector
marks, with a relative error bound uniform over Borel subwindows.

[CriticalRingGridJointMoments.lean](NHBandPoisson/CriticalRingGridJointMoments.lean)
bounds all fixed norm moments of the finite critical mass profiles
uniformly. Along any profile subsequence with a weak limit, the
finite grid mixed moments of the scaled mass maximum, participation
and exponential entropy converge to the corresponding continuum
moments of that limit. This holds for either eigenline orientation.

[CriticalRingWindowJointMomentBounds.lean](NHBandPoisson/CriticalRingWindowJointMomentBounds.lean)
bounds the expected sum of every fixed mixed power of the critical
grid observables by a constant times the expected spectral count.
The comparison holds for either orientation and uniformly over Borel
subwindows. One calibrated disk family works for all fixed degrees.
[CriticalRingMaximumTail.lean](NHBandPoisson/CriticalRingMaximumTail.lean)
then bounds the probability that any left or right eigenline in the
disk has a scaled block maximum above $t$ by $2C_p \tau/t^p$.
For each integer $p$, the bound holds eventually and uniformly in $t>0$.

[CriticalRingWindowMaximumGaussianTail.lean](NHBandPoisson/CriticalRingWindowMaximumGaussianTail.lean)
gives a Gaussian bound in the logarithmic threshold. If the
length-to-width ratio is at most $A$, the probability that either
orientation exceeds $\exp(2\sqrt A\,x)$ in a calibrated disk is
bounded by $2C_p\tau(W^{-p-1}+e^{-x^2/1152})$. For each fixed $p$
the bound holds eventually and uniformly for sufficiently large
$x$. The conditional bound is uniform over the near-origin window.

[CriticalRingWindowUniformMaximumGaussianTail.lean](NHBandPoisson/CriticalRingWindowUniformMaximumGaussianTail.lean)
sharpens the bound to $2C\tau e^{-x^2/1152}$ uniformly for all
sufficiently large widths and every $x\ge x_0$. A threshold-dependent
Gibbs cutoff and the deterministic finite-grid maximum bound
eliminate the additive width error. The conditional version holds
uniformly in the near-origin window.

[CriticalRingMaximumSquareLogMoment.lean](NHBandPoisson/CriticalRingMaximumSquareLogMoment.lean)
bounds the conditional expectation of $\exp(X^2/2304)$ uniformly,
where $X=\log(\max(1,T))/(2\sqrt A)$ and $T$ is the scaled block
maximum. The expected sum of the same observable over either
eigenpair orientation in a calibrated origin disk is bounded by
a constant times its expected count $\tau$.

[CriticalRingExpectedMassProfileLimit.lean](NHBandPoisson/CriticalRingExpectedMassProfileLimit.lean)
treats the normalized expected distribution of full scaled mass
profiles over actual eigenpairs. In calibrated origin disks, every
subsequence has a further weak limit for each orientation. Every
limit obtained this way is mutually absolutely continuous with the
normalized exponential of the origin Brownian bridge, with two-sided
square-root probability bounds. Expected sums of bounded continuous
profile tests converge along those subsequences to the limiting
profile expectation times the calibrated count.

[CriticalRingExpectedMassStationaryMean.lean](NHBandPoisson/CriticalRingExpectedMassStationaryMean.lean)
shows that joint evaluations of any weak limit of the averaged
profiles are invariant under a common circle translation. The
finite model has the analogous exact cyclic symmetry of its
physical block vector. Critical limits with positive length-to-width
ratio have a pointwise mean profile equal to one.

[CriticalRingExpectedMassCovariance.lean](NHBandPoisson/CriticalRingExpectedMassCovariance.lean)
shows that each positive-ratio critical profile limit has positive
on-site variance, zero spatial average covariance, and strictly
negative covariance at some separation. The expected continuum
participation gap equals the on-site variance.

[CriticalRingExpectedGridMoments.lean](NHBandPoisson/CriticalRingExpectedGridMoments.lean)
extends the averaged profile limits to every fixed mixed moment
of the grid maximum, participation and exponential entropy.
In calibrated disks, the expected mixed-power sum over the
eigenpairs converges on each profile subsequence to the continuum
moment times the calibrated count.

[CriticalRingExpectedFourierEnergy.lean](NHBandPoisson/CriticalRingExpectedFourierEnergy.lean)
makes the full probability law on continuous circle profiles
translation invariant. A product of centered Fourier coordinates
is integrable and has zero expectation whenever its total
frequency is nonzero. Distinct modes are orthogonal in expectation.
The zero mode vanishes, and the sum of the expected mode energies
equals the on-site variance.

[CircleMassCovarianceFourierSeries.lean](NHBandPoisson/CircleMassCovarianceFourierSeries.lean)
identifies the covariance Fourier coefficients as the expected
squared mode amplitudes. The resulting Fourier series converges
absolutely and uniformly to the covariance on the circle.

[CriticalRingFourierPowerPositivity.lean](NHBandPoisson/CriticalRingFourierPowerPositivity.lean)
shows that every nonconstant Fourier mode has strictly positive
expected energy in the critical limits. Exponential midpoint
tents concentrate at the midpoint, and the reference bridge
assigns positive probability to neighborhoods of the corresponding
profiles. Mutual absolute continuity transfers this positivity.

[CriticalRingExpectedGridFourierMoments.lean](NHBandPoisson/CriticalRingExpectedGridFourierMoments.lean)
connects the Fourier coordinates to the physical eigenvector block
masses. The finite Fourier coefficients have modulus at most one.
Every finite family converges jointly along each averaged profile
subsequence. For any continuous test of those coordinates, the
expected sum over the actual window eigenpairs converges to the
continuum expectation times the limiting expected eigenvalue count.
This includes every mixed power of the mode amplitudes.

[CriticalRingExpectedFourierSpectrum.lean](NHBandPoisson/CriticalRingExpectedFourierSpectrum.lean)
proves convergence of the whole expected power spectrum in the
sum of absolute differences over signed integer frequencies.
Finite Parseval identifies the total expected power with the
grid participation gap. Convergence of that gap and of each
fixed mode gives convergence of the entire spectrum.

[RingDiscreteMassAutocovariance.lean](NHBandPoisson/RingDiscreteMassAutocovariance.lean)
recovers the window-averaged block-mass covariance at each finite
grid separation from the signed power spectrum. The trigonometric
interpolant converges uniformly to the critical circle covariance
along the same profile subsequences, including evaluation at
moving grid separations that converge on the circle.

[CriticalRingExpectedPositiveFourierPower.lean](NHBandPoisson/CriticalRingExpectedPositiveFourierPower.lean)
gives an eventually uniform positive lower bound for the expected
sum of squared amplitudes of each fixed nonzero physical mode,
for both orientations in the calibrated origin disks.
[RingDiscreteFourierSelection.lean](NHBandPoisson/RingDiscreteFourierSelection.lean)
gives exact zero expectation for each finite Fourier product
whose total frequency is not divisible by the ring length.

[CriticalRingReflectedFourier.lean](NHBandPoisson/CriticalRingReflectedFourier.lean)
proves reflection invariance of the finite physical mass law
and of its critical circle limits. Reflection conjugates Fourier
coordinates, so the expected Fourier products are real.
[RingWindowOrientationSymmetry.lean](NHBandPoisson/RingWindowOrientationSymmetry.lean)
identifies the left and right expected mass laws in origin disks.

[CriticalRingNegativeGridCovariance.lean](NHBandPoisson/CriticalRingNegativeGridCovariance.lean)
gives, in the same calibrated disks, eventually a negative physical
block-mass covariance bounded away from zero at a separation bounded
away from zero in circle coordinates, for both orientations.

[CriticalRingPhysicalFourierFrequencyEnergy.lean](NHBandPoisson/CriticalRingPhysicalFourierFrequencyEnergy.lean)
shows that the expected power spectrum weighted by absolute
frequency is nonsummable in each critical profile limit. Positive
dyadic mass quadratic variation rules out summability of the
weighted series. Along the full critical sequence in calibrated
origin disks, the corresponding expected sum over physical
eigenpairs diverges for both orientations.

[CriticalRingFourierBelowHalfOrder.lean](NHBandPoisson/CriticalRingFourierBelowHalfOrder.lean)
proves that the expected Fourier powers remain summable with
frequency weight `|j|^p` for every `0 < p < 1`. The same weighted
series is finite almost surely for each such power. The result
uses the linear mean-square increment bound and a dyadic estimate
on the Fourier powers.

[CriticalRingFourierAlmostSureEndpoint.lean](NHBandPoisson/CriticalRingFourierAlmostSureEndpoint.lean)
proves the exact almost-sure threshold simultaneously for every
nonnegative power. With probability one, the Fourier energy weighted
by `|j|^p` is summable precisely when `p < 1`. Translation invariance
and Fubini give positive dyadic variation after averaging the grid
origin, which excludes summability at `p = 1`.

[CriticalRingMassQuadraticVariationExact.lean](NHBandPoisson/CriticalRingMassQuadraticVariationExact.lean)
identifies the samplewise dyadic quadratic variation of a critical
mass profile. At length-to-width ratio `ρ`, it is `3ρ/2` times the
integral of the squared mass profile. The proof verifies weighted
Brownian bridge quadratic variation against every continuous weight
on a single full-measure set and applies the exponential chain rule.

[CriticalRingExpectedQuadraticVariation.lean](NHBandPoisson/CriticalRingExpectedQuadraticVariation.lean)
gives convergence of the expected dyadic quadratic variation to
`(3ρ/2) E[∫ f²]`. The fourth moment of a mass increment is bounded by
a constant times the squared time separation. This gives a uniform second
moment for the variation and allows passage to expectation. For the stationary
covariance `K`, the ratios `(K(0) - K(2^(-m))) / 2^(-m)` tend to
`(3ρ/4) (1 + K(0))`.

[CriticalRingMassHolderThreshold.lean](NHBandPoisson/CriticalRingMassHolderThreshold.lean)
gives the exact almost-sure Hölder threshold of the critical mass path.
On one full-probability set it is Hölder with exponent `β` precisely for
`0 ≤ β < 1/2`. High increment moments control all sub-half exponents.
Independence of the reference Brownian grid increments makes their
square-root-normalized sizes unbounded, and the endpoint drift and
normalized exponential preserve this obstruction.

[CriticalRingWindowMassIncrements.lean](NHBandPoisson/CriticalRingWindowMassIncrements.lean)
bounds every fixed positive integer moment of finite mass increments at two
grid sites by a constant times the time separation to half that power. The
bound holds uniformly over the sites and for both left and right eigenvector
mass profiles under the normalized expected spectral-window measure.

[CriticalRingWeightedFourierConvergence.lean](NHBandPoisson/CriticalRingWeightedFourierConvergence.lean)
gives weighted absolute-sum convergence of the full finite expected spectrum
along each critical profile weak limit. The weight is `|j|^p` for every
`0 ≤ p < 1`. A finite grid lag detects each signed dyadic band, including
frequencies close to half the ring size. The linear mean-square increment
bound controls those bands uniformly as the ring grows.

[CriticalRingCovarianceCusp.lean](NHBandPoisson/CriticalRingCovarianceCusp.lean)
identifies the exact slope of the critical covariance drop as the spacing
tends to zero. For real lag `h`, the quotient `(K(0) - K(h))/|h|` tends
to `(3ρ/4) (1 + K(0))` as `h` approaches zero from either side. Expected
quadratic variation converges through all regular grids. The square
increment estimates control the error between an arbitrary lag and its
nearest reciprocal-integer spacing.

[FourierEndpointLogBound.lean](NHBandPoisson/FourierEndpointLogBound.lean)
bounds the finite critical expected Fourier energy weighted by `|j|` by a
constant times `1 + log L`. In the same calibrated origin disks, the
expected physical weighted sum diverges for both eigenvector orientations
and obeys the logarithmic upper bound.

[CriticalRingExactFourierEndpointGrowth.lean](NHBandPoisson/CriticalRingExactFourierEndpointGrowth.lean)
gives the leading logarithmic coefficient of the truncated continuum
endpoint energy. For a critical profile weak limit with expected Fourier
powers `w_j`, the ratio of `Σ_{|j|≤N} |j| w_j` to `log N` tends to
`3ρ(1 + K(0))/(4π²)`. The inverse-square lag integral of the cosine
kernel is exactly `π² |j|`. Moment and tail estimates bound the error
introduced by cutting the lag integral at `1/N` and `1`.

[CriticalRingPhysicalFourierEndpointOrder.lean](NHBandPoisson/CriticalRingPhysicalFourierEndpointOrder.lean)
gives matching logarithmic bounds for the expected physical endpoint energy
in the calibrated origin disks. Both left and right eigenvector sums lie
between `c log L` and `C(1 + log L)` for positive constants. The lower bound
uses a uniform lower probability for mass increments at each nonzero lag
through half the ring, then sums the resulting covariance drops over
dyadic lags.

[CriticalRingCircleMassTangent.lean](NHBandPoisson/CriticalRingCircleMassTangent.lean)
gives the joint weak limit of the full critical mass profile and its
increment over a real lag `h`, scaled by `sqrt |h|`. At any deterministic
circle point `t`, the limit for a profile `f` is `(f, sqrt(3ρ/2) f(t) Z)`,
where `Z` is a standard real Gaussian independent of the profile. The
statement holds from both sides for every critical subsequential physical
profile limit in the near-origin windows. It applies to both orientations.

[CriticalRingPhysicalMassBrownianZoom.lean](NHBandPoisson/CriticalRingPhysicalMassBrownianZoom.lean)
gives a joint limit for every critical physical subsequential profile and
its whole initial segment. At positive lag `h` tending to zero, the
continuous path `s ↦ (f(hs) - f(0))/sqrt h` converges jointly with `f`
to `s ↦ sqrt ρ f(0) B(s)`. The independent centered Brownian motion
`B` has covariance `(3/2) min(s,t)`. The convergence uses the uniform
topology on both path coordinates.

[CriticalRingCircleBrownianTwoSided.lean](NHBandPoisson/CriticalRingCircleBrownianTwoSided.lean)
gives the joint limit of the full critical circle profile and the two short
segments based at any deterministic site `t`. For a positive radius `h`
tending to zero, the paths `s ↦ (f(t ± hs) - f(t))/sqrt h` converge jointly
with `f` to two independent Brownian noises of variance rate `3/2`,
each multiplied by the same local factor `sqrt ρ f(t)`. Both noises
are independent of the limiting profile.

[CriticalRingPhysicalGridZoom.lean](NHBandPoisson/CriticalRingPhysicalGridZoom.lean)
gives the same joint Brownian limit using actual sampled block masses on a
finite ring. Along every critical weak profile subsequence, one can choose
shrinking arc lengths and an increasingly fine dyadic observation grid
with a diverging number of ring sites per observation cell. Interpolation
of the sampled vectors has the joint forward and backward limit. An
exact finite identity identifies its local marginal with the observation
of the physical block-mass distribution.

[CriticalRingLocalIncrementKurtosis.lean](NHBandPoisson/CriticalRingLocalIncrementKurtosis.lean)
identifies all absolute moments of the local scalar limit, including with
a bounded nonnegative continuous weight on the full profile. The local
variance conditional on the profile is `(3ρ/2) f(t)^2`. The marginal
fourth moment is strictly greater than three times the square of its
second moment for every critical subsequential physical profile law.

[CriticalRingPhysicalGridMixedMomentLimit.lean](NHBandPoisson/CriticalRingPhysicalGridMixedMomentLimit.lean)
gives convergence of every fixed mixed absolute endpoint moment on the
same physical-grid diagonal. The normalizing lag tends to zero while
the number of sites per dyadic cell diverges. The limiting moment
factors into the corresponding moment of the shared local scale and
the two standard Gaussian absolute moments.

[RingWindowFiniteCircleCellMean.lean](NHBandPoisson/RingWindowFiniteCircleCellMean.lean)
identifies the finite profile between adjacent block sites as the geometric
interpolation of their physical block masses. The finite continuous profile
law is exactly invariant under lattice shifts and reflection. Its expected
mass is one at every block site and at most one at every circle point.
In the critical near-origin regime it is eventually strictly below one at
every interior point of each grid cell, in either orientation.

[CriticalRingWindowCellDeficit.lean](NHBandPoisson/CriticalRingWindowCellDeficit.lean)
bounds the finite interpolation deficit (1-mathbb E[f((j+θ)/L)])
between (c θ(1-θ)/L) and (C/L) with positive constants in critical
near-origin windows. The inequalities hold uniformly over all cells
and both eigenline orientations. At every fixed interior fraction (θ)
the order (1/L) is sharp. Reflection makes the deficit symmetric about
the cell midpoint.

[PinnedRingGibbsCoordinateLimit.lean](NHBandPoisson/PinnedRingGibbsCoordinateLimit.lean)
gives total-variation decoupling of a single scaled log-mass increment
from its inverse-Hessian residual in the nonlinear Gibbs law. It
applies at bounded block-to-width ratio with bounded log prefactor
slope. The Gaussian variance is the corresponding diagonal of the
inverse Hessian on the zero-sum subspace.
[QuadraticRingCoordinateVarianceLimit.lean](NHBandPoisson/QuadraticRingCoordinateVarianceLimit.lean)
computes the finite diagonal at zero spectral energy and proves that
the near-origin variance tends to (3sqrt{3}/2) as the ring grows.

[CriticalRingWindowLogEdgeLaw.lean](NHBandPoisson/CriticalRingWindowLogEdgeLaw.lean)
transfers the microscopic log-mass limit to the original matrices. In a
near-origin window, under the eigenpair intensity divided by the expected
count, the physical observable (sqrt W log(x_{j+1}/x_j)) converges in
total variation to a centered Gaussian of variance (3sqrt{3}/2).
The convergence is uniform over all edges and both eigenline orientations.
The conditional kernel result holds uniformly over spectral points in
the shrinking disk. It includes a product approximation after removing
the inverse-Hessian component from the remaining increments.

[CriticalRingWindowMassWeightedLogEdge.lean](NHBandPoisson/CriticalRingWindowMassWeightedLogEdge.lean)
shows that microscopic log-edge tests still have the same Gaussian
limit after weighting by the physical mass at the initial site. The
result applies to every bounded Borel test and both eigenline
orientations. The site's expected mass equals one. Uniform moments
of adjacent square-root mass increments and the bounded-log expansion
of the symmetric geometric interpolation deficit are also verified.

[CriticalRingWindowExactCellDeficit.lean](NHBandPoisson/CriticalRingWindowExactCellDeficit.lean)
computes the leading coefficient of the expected finite interpolation
deficit in critical near-origin windows. The width times the deficit
is `(3 sqrt(3)/4) θ(1-θ) + o(1)`, uniformly over cell fractions,
all edges, and both eigenline orientations. If the number of blocks
divided by the width tends to `ρ > 0`, the number of blocks times the
deficit tends to `(3 sqrt(3)/4) ρ θ(1-θ)` at every fixed cell fraction.

[CriticalRingWindowProfileLogEdge.lean](NHBandPoisson/CriticalRingWindowProfileLogEdge.lean)
gives joint convergence of the full mass profile and its first scaled
log edge whenever the profile itself has a weak limit. The limiting
log edge is Gaussian with variance `3 sqrt(3)/2` and is independent of
the limiting profile. The estimate compares every bounded Lipschitz
joint test with an independent Gaussian replacement and holds for
both orientations.
[CriticalRingWindowMicroscopicMassTangent.lean](NHBandPoisson/CriticalRingWindowMicroscopicMassTangent.lean)
then identifies the joint limit of the full profile and the first
scaled mass increment. Given the limiting profile `f`, the increment
has the law of `f(0) G` for an independent Gaussian `G` with the same
variance.

[CriticalRingWindowLogEdgePair.lean](NHBandPoisson/CriticalRingWindowLogEdgePair.lean)
gives the joint microscopic law of two physical log edges a fixed
number `d` of blocks apart. Each limiting coordinate has variance
`3 sqrt(3)/2` and their correlation is `(sqrt(3)-2)^d`. The theorem
permits arbitrary starting edges and either eigenline orientation.
The off-diagonal covariance follows from the cyclic Green function
and a uniform perturbation estimate for the true inverse Hessian.

[CriticalRingMicroscopicEmpiricalGaussian.lean](NHBandPoisson/CriticalRingMicroscopicEmpiricalGaussian.lean)
proves that the empirical distribution of the scaled log edges in a
sampled eigenline agrees asymptotically with the centered Gaussian
of variance `3 sqrt(3)/2` against every bounded continuous test.
The test error tends to zero in mean square and in probability.
The argument uses independence of the limiting pair when both
cyclic distances between the edges tend to infinity.

[CriticalRingWindowMicroscopicLogMoments.lean](NHBandPoisson/CriticalRingWindowMicroscopicLogMoments.lean)
proves uniform log-edge moments of every fixed order, including the
far tail beyond the small-increment region. These bounds extend the
empirical Gaussian law to every continuous test of polynomial growth
in [CriticalRingMicroscopicEmpiricalMoments.lean](NHBandPoisson/CriticalRingMicroscopicEmpiricalMoments.lean).
In particular, the number `W/L` times the sum of squared differences
of adjacent log masses converges in mean square to `3 sqrt(3)/2`.

[CriticalRingMicroscopicSpatialEnergy.lean](NHBandPoisson/CriticalRingMicroscopicSpatialEnergy.lean)
identifies the spatial distribution of the microscopic log energy.
Weighted by any continuous function `φ` of position, the lattice log
energy converges in mean square to `(3 sqrt(3)/2) ∫₀¹ φ(t) dt`.
The spatial factorization also holds for any continuous log-edge
test of polynomial growth.

[CriticalRingProfileWeightedLogEnergy.lean](NHBandPoisson/CriticalRingProfileWeightedLogEnergy.lean)
allows a random spatial weight given by the square of the sampled
profile times a fixed continuous spatial test. Along every weakly
converging profile subsequence, the energy converges jointly with
the profile to `(3 sqrt(3)/2) ∫₀¹ φ(t) f(t)^2 dt`. The proof uses a
finite family of deterministic tests on compact sets of profiles.

[CriticalRingProfileMassIncrementEnergy.lean](NHBandPoisson/CriticalRingProfileMassIncrementEnergy.lean)
transfers the profile-weighted log energy limit to the actual
quadratic energy of neighboring scaled block masses. For every
continuous spatial test `φ`, the statistic
`(W/L) sum_j φ(j/L) (x_{j+1}-x_j)^2` converges jointly with the
profile to `(3 sqrt(3)/2) ∫₀¹ φ(t) f(t)^2 dt` along any convergent
profile subsequence.

[CriticalRingNormalizedIncrementEnergy.lean](NHBandPoisson/CriticalRingNormalizedIncrementEnergy.lean)
proves that the physical ratio
`W sum_j (x_{j+1}-x_j)^2 / sum_j x_j^2` converges in probability to
`3 sqrt(3)/2` along the full critical sequence when `L/W` tends to a
positive finite limit. This holds for either orientation in shrinking
near-origin eigenvalue windows. The numerator and denominator have the
same profile-dependent factor along each weak profile subsequence.

[CriticalRingWindowLogEdgeVector.lean](NHBandPoisson/CriticalRingWindowLogEdgeVector.lean)
checks joint convergence for an arbitrary finite collection of
microscopic log-mass increments at fixed offsets from any starting
edge. The limiting centered Gaussian covariance at offsets `a,b`
is `(3 sqrt(3)/2) (sqrt(3)-2)^|a-b|`. The theorem includes repeated
offsets and either eigenline orientation. A one-coordinate Gaussian
resampling identity determines the joint characteristic function by
induction on the set of coordinates.

[CriticalRingWindowProfileLogVector.lean](NHBandPoisson/CriticalRingWindowProfileLogVector.lean)
gives joint convergence of the macroscopic block-mass profile and the
finite microscopic log-edge vector along each weak profile subsequence.
The joint limit is the product of the subsequential profile law and
the centered Gaussian vector with the fixed-offset covariance above.
The proof uses Gaussian coordinate refreshes that preserve the
profile asymptotically, followed by uniqueness of the stationary
conditional Gaussian law.

[CriticalRingWindowCircleMassVector.lean](NHBandPoisson/CriticalRingWindowCircleMassVector.lean)
gives the joint limit for the actual scaled mass increments at fixed
offsets from any sequence of starting edges approaching a point `u`
on the circle. Along each convergent profile subsequence, the limit is
`(f, f(u) G)`, where `G` is the independent microscopic Gaussian
vector. The circular evaluation covers windows of edges that wrap
around the endpoint of the interval representation.

[CriticalRingSpatialLogEdgeTests.lean](NHBandPoisson/CriticalRingSpatialLogEdgeTests.lean)
gives the spatial empirical Gaussian law in mean square for bounded
continuous joint tests of position and log increment.
[CriticalRingProfileSpatialMassIncrementTests.lean](NHBandPoisson/CriticalRingProfileSpatialMassIncrementTests.lean)
extends this to the actual scaled mass increments. For any bounded
Lipschitz test `H`, the spatial average differs in probability by a
vanishing amount from `∫₀¹ E[H(t, f(t) G)] dt` evaluated at the same
sampled profile `f`, along every weak profile subsequence.

[CriticalRingSpatialMassEmpiricalLimit.lean](NHBandPoisson/CriticalRingSpatialMassEmpiricalLimit.lean)
gives convergence in probability in the Lévy–Prokhorov metric for the
spatial empirical measure of the scaled mass increments. The comparison
law samples a uniform position `t` and returns `(t, f(t) G)` using the
same finite profile `f` and an independent centered Gaussian `G` of
variance `3 sqrt(3)/2`. The approximation holds along the full sequence
when `L/W` tends to a positive finite limit, for either orientation.

[CriticalRingWindowLogMassChord.lean](NHBandPoisson/CriticalRingWindowLogMassChord.lean)
gives a mesoscopic Gaussian limit in total variation for differences of
log block masses. If the number of traversed bonds `h` diverges and
`h / W` tends to zero, then
`sqrt(W/h) (log x_{j+h}-log x_j)` converges to a centered Gaussian of
variance `3/2` in shrinking near-origin spectral windows. The starting
edge and eigenvector orientation may vary. The proof separates the
normalized prefix sum from its inverse-Hessian residual and compares
the nonlinear density on logarithmic increment cutoffs.

[CriticalRingWindowProfileLogMassChord.lean](NHBandPoisson/CriticalRingWindowProfileLogMassChord.lean)
checks joint convergence of the log-mass chord and the full profile
along each convergent profile subsequence. The limiting Gaussian of
variance `3/2` is independent of the profile. The proof bounds the
change in the profile during resampling by the increment one-norm of
the inverse-Hessian perturbation, then removes the profile cutoff.

[CriticalRingWindowMesoscopicMassTangent.lean](NHBandPoisson/CriticalRingWindowMesoscopicMassTangent.lean)
gives the corresponding limit for the actual block-mass difference
from the origin. With the same `sqrt(W/h)` normalization the joint
limit is `(f, f(0) G)`, where `G` is that independent Gaussian.

[CriticalRingWindowMesoscopicBrownianVector.lean](NHBandPoisson/CriticalRingWindowMesoscopicBrownianVector.lean)
checks the joint physical log-mass fluctuations at finitely many
positive fractions of a growing arc. With the common normalization
`sqrt(W/h)`, the limit is centered Gaussian with covariance
`(3/2) min(s,t)` at fractions `s,t`. The result permits any moving
starting site and either orientation, including arcs that wrap around
the ring. It uses the uniform inverse-Hessian covariance comparison
for two prefix sums and the one-coordinate Gaussian product estimates.

[CriticalRingWindowMesoscopicLogPathLimit.lean](NHBandPoisson/CriticalRingWindowMesoscopicLogPathLimit.lean)
gives weak convergence of the entire continuous log-mass path on the
growing arc from the origin. Under the normalization `sqrt(W/h)`,
the limiting law is Brownian motion of variance rate `3/2` on
`[0,1]`. Tightness follows from fourth-moment bounds on the
rescaled quadratic reference and a uniform comparison of probabilities.
The proof identifies every subsequential limit from the grid evaluations
of the original physical block masses.

[CriticalRingWindowJointMesoscopicLogPathLimit.lean](NHBandPoisson/CriticalRingWindowJointMesoscopicLogPathLimit.lean)
checks that the entire mesoscopic Brownian log path is independent of
the macroscopic mass profile along each convergent profile subsequence.
The Gaussian refresh proof preserves the macroscopic profile in the
limit. Independence on finite dyadic grids then determines the joint
continuous path law.

[CriticalRingWindowJointMesoscopicMassPathLimit.lean](NHBandPoisson/CriticalRingWindowJointMesoscopicMassPathLimit.lean)
gives the corresponding joint convergence for the actual mass path
on a growing arc, under `sqrt(W/h)` scaling. If `f` is the limiting
macroscopic profile and `B` is the independent Brownian log path,
the mass-path limit is `f(0) B`.

[CriticalRingWindowMovingMesoscopicMassPath.lean](NHBandPoisson/CriticalRingWindowMovingMesoscopicMassPath.lean)
extends the physical mass-path limit to arbitrary moving starting
sites on the circle. When the sites tend to `u`, the joint limit is
`(f, f(u) B)` with the same independent Brownian motion. The exact
finite rotation of the sampled mass law also covers arcs crossing the
periodic boundary.

[CriticalRingWindowTwoSidedMesoscopicMassPath.lean](NHBandPoisson/CriticalRingWindowTwoSidedMesoscopicMassPath.lean)
gives the two-sided physical limit at the moving site. The forward
and backward branches are independent Brownian motions of variance
rate `3/2` multiplied by the common amplitude `f(u)`. The proof
splits a rescaled arc of double length at its midpoint.

[CriticalRingWindowArcLogMassChordVector.lean](NHBandPoisson/CriticalRingWindowArcLogMassChordVector.lean)
checks the Gaussian limit for finitely many arcs with independently
moving starting sites. The limiting covariance is given by the
normalized overlaps of their bond sets. The finite-ring comparison
has an explicit bridge centering term and covariance error
`6/sqrt(h₁ h₂)` for arc lengths `h₁,h₂`.

[CriticalRingWindowDisjointLogMassChords.lean](NHBandPoisson/CriticalRingWindowDisjointLogMassChords.lean)
gives independent centered Gaussians of variance `3/2` for two
eventually disjoint growing arcs of the same length, in either
eigenline orientation.

[CriticalRingSpatialLogChordEmpiricalLimit.lean](NHBandPoisson/CriticalRingSpatialLogChordEmpiricalLimit.lean)
checks convergence in probability of the spatial empirical measure
of the mesoscopic log-mass chords in the Lévy–Prokhorov metric.
Its limit is uniform position paired with an independent Gaussian
of variance `3/2`. Bounded continuous tests converge in mean
square. The overlapping chord pairs are a vanishing fraction
of all pairs of starting sites.

[CriticalRingSpatialMesoscopicMassEmpiricalLimit.lean](NHBandPoisson/CriticalRingSpatialMesoscopicMassEmpiricalLimit.lean)
checks the corresponding spatial empirical law for the actual
mass differences. Its Lévy–Prokhorov distance from the Gaussian
mixture based on the same sampled profile tends to zero in
probability. The mixture samples a uniform position `t` and
returns `(t, f(t) G)`, where `G` has variance `3/2`. The approximation
holds along the full critical sequence for either eigenline orientation.

[CriticalRingWindowDisjointMesoscopicLogPaths.lean](NHBandPoisson/CriticalRingWindowDisjointMesoscopicLogPaths.lean)
checks that two disjoint growing arcs at arbitrary moving sites
converge jointly as continuous log-mass paths to independent Brownian
motions of variance rate `3/2`. The finite-ring rotation identity
gives marginal tightness at each site. The overlap covariance
identifies every joint limit on dyadic grids.

[CriticalRingSpatialMesoscopicLogPathEmpiricalLimit.lean](NHBandPoisson/CriticalRingSpatialMesoscopicLogPathEmpiricalLimit.lean)
checks convergence in probability of the spatial empirical measure
of those entire log paths in the Lévy–Prokhorov metric. Its limit is
uniform position paired with an independent Brownian path. Bounded
continuous joint tests converge in mean square.

[CriticalRingSpatialMesoscopicMassPathEmpiricalLimit.lean](NHBandPoisson/CriticalRingSpatialMesoscopicMassPathEmpiricalLimit.lean)
checks the spatial empirical law of the entire normalized mass-difference
paths. Along the full critical-ratio sequence and for either fixed orientation,
its Lévy–Prokhorov distance to the law of `(t, f(t) B)` converges to zero in
probability. Here `f` is the sampled circle mass profile, `t` is uniform on the
unit interval, and `B` is an independent Brownian path of variance rate
`3/2`. The arc length tends to infinity with
`h / W → 0`.

[PinnedRingGibbsWeightedLinearFunctionalLimit.lean](NHBandPoisson/PinnedRingGibbsWeightedLinearFunctionalLimit.lean)
uses Gaussian second-moment bounds to control the coordinatewise score
remainder along each observation direction. The direction's sum norm
divided by the square root of width can tend to zero at any rate.
This gives the scalar, vector, path, and spatial empirical limits above
throughout the full growing-arc range `h → ∞` and `h / W → 0`.

[CriticalRingWindowDisjointMesoscopicLogPathFamilies.lean](NHBandPoisson/CriticalRingWindowDisjointMesoscopicLogPathFamilies.lean)
gives joint weak convergence of the whole log paths on any fixed finite
family of eventually pairwise disjoint arcs of the same growing length.
Their starting sites may move around the ring. The limit is the product
law of Brownian paths of variance rate `3/2` in the full range
`h → ∞` and `h / W → 0`.

[CriticalRingWindowJointDisjointMesoscopicLogPaths.lean](NHBandPoisson/CriticalRingWindowJointDisjointMesoscopicLogPaths.lean)
gives the joint product of any weak limit of the full mass profile and
the independent Brownian law on a finite family of disjoint growing
log paths. [CriticalRingWindowJointDisjointMesoscopicMassPaths.lean](NHBandPoisson/CriticalRingWindowJointDisjointMesoscopicMassPaths.lean)
gives the corresponding joint law of normalized actual mass-difference
paths when the starting sites have limiting circle locations `u_j`.
Conditional on the full profile `f`, those paths have the laws of
`f(u_j) B_j`, with the `B_j` independent Brownian paths of variance
rate `3/2`.

[RingProfileSpectralContinuity.lean](NHBandPoisson/RingProfileSpectralContinuity.lean)
checks total-variation continuity in the spectral parameter of the exact
conditional increment law throughout the closed unit disk for every
width and ring length in the project. The normalizing integral is the
finite spectral density divided by the explicit spectral and chart
factors. Pointwise convergence of the weight and convergence of that
integral give (L^1) convergence of the normalized densities.
[RingWindowOriginProfileTotalVariation.lean](NHBandPoisson/RingWindowOriginProfileTotalVariation.lean)
chooses positive radii with `L * r^2 → 0` so that the profile laws from
either orientation in smaller measurable windows of positive expected
count approach the finite conditional origin law in total variation.
Every open disk of positive radius has positive expected count.

[RingEigenlineKernelSpectralContinuity.lean](NHBandPoisson/RingEigenlineKernelSpectralContinuity.lean)
extends total-variation continuity to the full right eigenline projector
law at every complex spectral parameter.
[RingWindowEigenpairProductApproximation.lean](NHBandPoisson/RingWindowEigenpairProductApproximation.lean)
checks the joint law of the spectral location and eigenline in
sufficiently small windows at arbitrary moving complex centers.
For either orientation it is close in total variation to the product
of the exact conditioned spectral marginal and the pointwise
eigenline law at the window center.

[ShiftedSpectralMatrixTraceTilt.lean](NHBandPoisson/ShiftedSpectralMatrixTraceTilt.lean)
identifies the residual matrix law at a prescribed eigenvalue `z`
with the residual law at the origin tilted by
`-6 W Re (z conj (tr A))`. The moment that normalizes the tilt is
the ratio of exact finite spectral densities multiplied by
`exp (3 W (W L) |z|^2)`. This holds for periodic and open boundary
conditions, and the residual laws are continuous in total variation
throughout the complex plane.

[SpectralTraceDirectionalMoments.lean](NHBandPoisson/SpectralTraceDirectionalMoments.lean)
expresses the conditional mean and variance of the directional trace
`-6 W Re (u conj (tr A))` at `z = t u` through the first and second
directional derivatives of the log finite spectral density and the
explicit Gaussian terms. [SpectralResidualMatrixVariationBound.lean](NHBandPoisson/SpectralResidualMatrixVariationBound.lean)
uses the exact first two exponential moments of the relative trace tilt
to bound the total variation between residual laws at `z` and `w`
through the finite spectral densities at `z`, `w`, and `2 z - w`.

[SpectralEigenlineVariationBound.lean](NHBandPoisson/SpectralEigenlineVariationBound.lean)
transfers that bound to either eigenline orientation for periodic and
open matrices and to the joint product approximation in positive-count
periodic windows. Both projectors are measurable functions of the
residual matrix. The joint law of both projectors and the residual
matrix has exactly the same total-variation distance as the residual
matrix laws alone.

[ResidualSpectrumTranslationVariation.lean](NHBandPoisson/ResidualSpectrumTranslationVariation.lean)
bounds total variation when the uniformly sampled spectral location is
translated and its residual-matrix mark is held fixed. The bound
depends only on the translation and the variance of the independent
Gaussian trace shift. It holds for any measurable function of the
residual matrix, including either or both of its eigenline projectors.

[PoissonTraceCenteredLimit.lean](NHBandPoisson/PoissonTraceCenteredLimit.lean)
proves the unfolded Poisson point-process limit for the trace-centered
periodic and open ensembles across the full bandwidth regime of
Theorem 1.4, including fixed width. The trace shift has unfolded
coordinate variance `ν(W,z)/(6W)`. At diverging width the shift
vanishes in probability. For bounded or varying widths, Gaussian
translation determines the original limiting law by uniqueness of
exponential moments. Tightness transfers through the inverse
translation, so every subsequential law is unit-intensity Poisson.

[PoissonTraceCenteredObservables.lean](NHBandPoisson/PoissonTraceCenteredObservables.lean)
checks joint count convergence in total variation, uniformly over
bulk centers, for finitely many compact windows with area-null
frontiers. The windows may overlap and the reference is their joint
count law under one Poisson process. The same point-process limit
gives a coupling of the entire sequence of actual centered matrices
to one Poisson sample with almost-sure vague convergence.

[PoissonTraceIndependence.lean](NHBandPoisson/PoissonTraceIndependence.lean)
checks the joint weak limit of the standardized actual matrix trace
and the original unfolded spectrum. For both boundary conditions
the limit consists of independent circular Gaussian and planar
Poisson laws, throughout the bandwidth regime of Theorem 1.4.
The Gaussian has unit variance in each real coordinate.

[PoissonTraceCoupledSpectra.lean](NHBandPoisson/PoissonTraceCoupledSpectra.lean)
checks the joint law of the standardized trace and both spectra on
the same matrix sample. Given a Gaussian trace `G` and an independent
Poisson configuration `P`, the centered limit is obtained by
subtracting `r G` from every point of `P`. The scale `r` tends to zero
at diverging width and equals `sqrt (ν(W,z)/(6 W))` in the limit at
fixed width and converging bulk centers. Both limit configurations
are unit Poisson and each is independent of the trace.

[BulkMovingTraceCoupledWindowCounts.lean](NHBandPoisson/BulkMovingTraceCoupledWindowCounts.lean)
checks the joint counts of the original and centered spectra for
finite families of compact windows with area-null frontiers.
The approximation holds uniformly over bulk centers and all events
in the count vectors, using the comparison at each finite matrix's
own unfolded trace scale. Conditional on the comparison Gaussian
trace, the windows divide the plane into membership regions. The
comparison takes independent Poisson counts on the nonempty
membership patterns and adds them to obtain the two count vectors.

[RingOpenTraceCenteredFullSequence.lean](NHBandPoisson/RingOpenTraceCenteredFullSequence.lean)
couples the two trace-centered views of the same matrices to one
Poisson configuration and an independent standard circular Gaussian
trace. The cut commutes with trace centering. The coupling preserves
the original matrix marginals and gives almost-sure convergence of
the standardized traces and both centered spectra. Their compact
window count vectors agree with probability tending to one.

[TraceConditionedMatrixKernel.lean](NHBandPoisson/TraceConditionedMatrixKernel.lean)
disintegrates the joint law of each matrix and its normalized trace.
At every prescribed trace it translates the trace-centered matrix by
that scalar times the identity.
[PoissonPrescribedTraceLimit.lean](NHBandPoisson/PoissonPrescribedTraceLimit.lean)
gives the same unfolded Poisson limit along all sequences of bulk
centers and prescribed traces satisfying the growing-window scale
bound, for both periodic and open boxes.

[PoissonTraceEventConditioning.lean](NHBandPoisson/PoissonTraceEventConditioning.lean)
proves the original spectra still have the same Poisson limit
after conditioning on any fixed positive-probability Borel event
of the standardized trace. The proof uses the exact finite-size
Gaussian trace marginal to approximate the event indicator in
(L^1) for all matrix sizes at once.

[PoissonMovingTraceEventLimit.lean](NHBandPoisson/PoissonMovingTraceEventLimit.lean)
extends the prescribed-trace result to arbitrary probability
mixtures in the same unfolded trace window. It also applies to
conditioning the actual periodic or open matrix on Borel trace
events that vary with size and have positive probability at
each size. The event probabilities may tend to zero.

[PoissonMovingTraceEventObservables.lean](NHBandPoisson/PoissonMovingTraceEventObservables.lean)
gives joint total variation convergence for counts in finitely many
compact windows with null frontiers under the same moving trace
conditions. A full-sequence coupling retains the actual conditioned
matrix marginals and gives almost-sure vague convergence.

[PoissonTraceWeightDecorrelation.lean](NHBandPoisson/PoissonTraceWeightDecorrelation.lean)
shows that the product expectation of a bounded continuous spectral
test and an arbitrary measurable trace weight converges to the product
of their expectations under the trace mixture and Poisson laws.
The error is uniform over the admissible bulk centers, trace mixtures,
and trace weights bounded in absolute value by one.

## Ginibre statistics in the arXiv version

Part III of [Poisson and Ginibre Statistics for Non-Hermitian Gaussian Block Band Matrices](https://arxiv.org/abs/2612.04018)
adds Theorem 1.5 and the wide-band QUE corollary.

- [SchurFlagJacobian.lean](NHBandPoisson/SchurFlagJacobian.lean)
  computes the determinant of the block matrix for the linearized flag
  constraint in Proposition 10.2. Its absolute real determinant has the
  squared Vandermonde and the complementary determinant factors.
- [SchurFlagChartDerivative.lean](NHBandPoisson/SchurFlagChartDerivative.lean)
  identifies this matrix with the derivative of the holomorphic Schur constraint
  at the base of its adapted chart.
  [RegularFiberArea.lean](NHBandPoisson/RegularFiberArea.lean) proves the weighted
  area formula in finite dimensions. [ImplicitPivotArea.lean](NHBandPoisson/ImplicitPivotArea.lean)
  gives the corresponding local chart-to-pivot determinant ratio.
  [SchurFlagRowPivot.lean](NHBandPoisson/SchurFlagRowPivot.lean) computes the real
  pivot determinant and solves the row equations uniquely wherever the frame
  minors are invertible.
- [SchurFlagAnchoredPivot.lean](NHBandPoisson/SchurFlagAnchoredPivot.lean)
  proves that the explicit holomorphic pivot solve has the squared Vandermonde
  and complementary determinant factors divided by the product of the squared
  pivot minors at an adapted flag.
  [SchurFlagVolumeFactor.lean](NHBandPoisson/SchurFlagVolumeFactor.lean) evaluates
  the affine projective density constants and their reciprocal product.
- [SchurFlagGaussianRow.lean](NHBandPoisson/SchurFlagGaussianRow.lean) integrates
  the constrained Gaussian row, giving its covariance determinant and
  regression expectation. [SchurFlagRowEnergy.lean](NHBandPoisson/SchurFlagRowEnergy.lean)
  identifies the row covariance and turns the sum of row energies into the
  trace used in Proposition 10.2.
- [SchurFlagGaussianRows.lean](NHBandPoisson/SchurFlagGaussianRows.lean)
  assembles the normalized fibre measures into the joint Gaussian regression.
  [SchurFlagBlockDensity.lean](NHBandPoisson/SchurFlagBlockDensity.lean)
  computes the resulting block density prefactor and trace exponential.
- [OrderedSchurBasis.lean](NHBandPoisson/OrderedSchurBasis.lean) constructs a
  unitary Schur form in any injective ordering of the characteristic roots.
  [SchurFlagFrameNormalization.lean](NHBandPoisson/SchurFlagFrameNormalization.lean)
  normalizes an ordered basis in each chart and gives invariance under its
  upper-triangular changes of basis.
  [SchurFlagRecenterFrame.lean](NHBandPoisson/SchurFlagRecenterFrame.lean)
  changes the center of the normalized affine frame with Jacobian one.
- [SchurFlagLocalCoarea.lean](NHBandPoisson/SchurFlagLocalCoarea.lean)
  proves the Jacobian at every point of the regular chart and applies the
  weighted area formula on measurable subsets. Simplicity of the completed
  matrix gives disjoint flag and complementary eigenvalues.
  [SchurFlagParameterizedCoarea.lean](NHBandPoisson/SchurFlagParameterizedCoarea.lean)
  includes the free coordinates in the integral and proves joint
  measurability of the fibre sums.
- [SchurFlagSupportedSplit.lean](NHBandPoisson/SchurFlagSupportedSplit.lean)
  splits the law of supported entries into the independent pivot and free
  coordinates. [SchurFlagCyclicWitness.lean](NHBandPoisson/SchurFlagCyclicWitness.lean)
  proves the nonvanishing consecutive minors of the cyclic power frame.
- [SchurFlagRingFullRank.lean](NHBandPoisson/SchurFlagRingFullRank.lean)
  proves the almost-sure rank conditions from Appendix A.1 for every
  ordered subset, simultaneously through the block width. The supported
  cyclic shift supplies a nonvanishing witness and symmetric polynomial
  elimination removes the ordering of the roots.
  [SchurFlagRingChart.lean](NHBandPoisson/SchurFlagRingChart.lean) gives the
  unique normalized affine representative for each such ordered subset.
- [SchurFlagRingCoarea.lean](NHBandPoisson/SchurFlagRingCoarea.lean) proves the
  global affine Schur chart identity for the actual ordered Gaussian band
  factorial intensity. It includes the Gaussian matrix-entry density and
  the exact Vandermonde, complementary determinant, and pivot factors.
  [SchurFlagUpperConjugation.lean](NHBandPoisson/SchurFlagUpperConjugation.lean)
  computes the Jacobian on the strictly upper entries when the basis changes.
  [SchurFlagFrameBaseJacobian.lean](NHBandPoisson/SchurFlagFrameBaseJacobian.lean)
  computes the Gaussian frame assembly Jacobian at the normalized base frame.
- [SchurFlagRingCoareaRank.lean](NHBandPoisson/SchurFlagRingCoareaRank.lean)
  permits every choice of free entries once the frame pivots have full rank.
  [SchurFlagGaussianFibre.lean](NHBandPoisson/SchurFlagGaussianFibre.lean)
  integrates those entries for a measurable test, yielding the product
  of Gaussian constraint densities and the joint regression law.
  [SchurFlagGaussianFrameChart.lean](NHBandPoisson/SchurFlagGaussianFrameChart.lean)
  gives the bijective change of variables for rectangular Gaussian columns
  with invertible leading minors. [SchurFlagGaussianColumnMoment.lean](NHBandPoisson/SchurFlagGaussianColumnMoment.lean)
  evaluates a single triangular column integral, including its determinant
  and factorial factors.
- [SchurFlagRingRegressionCoarea.lean](NHBandPoisson/SchurFlagRingRegressionCoarea.lean)
  proves the band coarea identity after integrating the free matrix entries.
  [SchurFlagHaarChartDensity.lean](NHBandPoisson/SchurFlagHaarChartDensity.lean)
  identifies the normalized affine flag measure as the Haar flag law and
  computes its density through the product of triangular-column integrals.
  [SchurFlagHaarNormalization.lean](NHBandPoisson/SchurFlagHaarNormalization.lean)
  evaluates that product exactly. [SchurFlagHaarJacobianCancellation.lean](NHBandPoisson/SchurFlagHaarJacobianCancellation.lean)
  relates the resulting Gram factors to the strictly upper Jacobian.
- [SchurFlagRingHaarCoarea.lean](NHBandPoisson/SchurFlagRingHaarCoarea.lean)
  proves the exact global Schur flag formula for the Gaussian band factorial
  intensity in orthonormal coordinates. It uses the normalized Haar law,
  the product Gaussian regression on the prescribed action, the complementary
  determinants, the squared Vandermonde, and the exact flag volume constant.
  [SchurFlagSpectralBasisChange.lean](NHBandPoisson/SchurFlagSpectralBasisChange.lean)
  applies the change of variables in the strictly upper entries with the
  eigenvalue diagonal fixed.
- [SchurFlagFiniteFormula.lean](NHBandPoisson/SchurFlagFiniteFormula.lean)
  identifies the actual factorial intensity with the density of Proposition
  10.2, including the block covariance determinants and Schur trace cost.
  It defines the divided integral as an extended nonnegative value at
  colliding arguments.
  [SchurFlagCostLowerBound.lean](NHBandPoisson/SchurFlagCostLowerBound.lean)
  bounds the Schur source cost below by its squared Hilbert–Schmidt norm.
  [SchurFlagTraceLogBound.lean](NHBandPoisson/SchurFlagTraceLogBound.lean)
  gives the logarithmic frame-action bound from Lemma 11.15.
  [SchurFlagFrameAction.lean](NHBandPoisson/SchurFlagFrameAction.lean)
  proves the log determinant Jensen bound and the marked action lower bound.
  [SchurFlagFrameIncrements.lean](NHBandPoisson/SchurFlagFrameIncrements.lean)
  rewrites the marked action exactly in relative increments as in Lemma 11.3.
  [SchurFlagFrameCoercivity.lean](NHBandPoisson/SchurFlagFrameCoercivity.lean)
  bounds the frame action below by a sum of the quadratic-to-linear costs of
  the logarithmic singular values in Lemma 11.9.
  [SchurFlagComplementMomentBound.lean](NHBandPoisson/SchurFlagComplementMomentBound.lean)
  gives the polynomial bound for the complementary determinant moment in
  Proposition 10.2, uniformly over flags with full-rank row pivots.
  [SchurFlagDividedDomination.lean](NHBandPoisson/SchurFlagDividedDomination.lean)
  and [SchurFlagDividedContinuity.lean](NHBandPoisson/SchurFlagDividedContinuity.lean)
  prove finiteness and continuity at every spectral argument from the
  finiteness of one reciprocal covariance-determinant moment under Haar.
  [SchurFlagCoareaRegularity.lean](NHBandPoisson/SchurFlagCoareaRegularity.lean)
  proves that moment is finite for width above a threshold depending
  only on the flag length. It gives the actual factorial intensity with
  a finite continuous real divided density, including collisions.
  [SchurFlagHaarBlockRank.lean](NHBandPoisson/SchurFlagHaarBlockRank.lean)
  constructs positive-diagonal Cholesky factors for the almost surely
  positive definite Haar frame masses.
- [ComplexWishartSchurRecursion.lean](NHBandPoisson/ComplexWishartSchurRecursion.lean)
  gives the exact recursion with a gamma pivot, an independent Gaussian
  row, and an independent Wishart Schur complement.
  [ComplexWishartDeterminantMoments.lean](NHBandPoisson/ComplexWishartDeterminantMoments.lean)
  gives the factorial product for standard square determinant moments.
  [HermitianMatrixCoordinateSplit.lean](NHBandPoisson/HermitianMatrixCoordinateSplit.lean)
  splits Lebesgue measure into the pivot, row, and trailing coordinates.
  [ComplexWishartDensity.lean](NHBandPoisson/ComplexWishartDensity.lean)
  gives the normalized Hermitian-coordinate density for any width
  at least the Gram dimension, using the square density and determinant tilt.
- [SchurFlagUnfoldedDensity.lean](NHBandPoisson/SchurFlagUnfoldedDensity.lean)
  identifies the actual unfolded band factorial intensity with the
  flag integral times the squared Vandermonde, including the power
  $s^{-k(k+1)}$. The formula also supplies a measurable real density.
  [RingGinibreSchurCorrelationData.lean](NHBandPoisson/RingGinibreSchurCorrelationData.lean)
  derives the process limit and uniform bounded-window variation from the
  divided estimate on the actual Schur integral at distinct arguments.
- [HermitianCongruenceJacobian.lean](NHBandPoisson/HermitianCongruenceJacobian.lean)
  evaluates the real Jacobian of positive congruence. The associated
  invariant positive-cone measure and trace bounds provide the integration
  variables for controlling the reciprocal Haar moment.
- [GinibreFeatureOrthonormal.lean](NHBandPoisson/GinibreFeatureOrthonormal.lean)
  proves the Gaussian monomials are orthonormal on the plane.
  [FiniteGinibreDetMarginal.lean](NHBandPoisson/FiniteGinibreDetMarginal.lean)
  integrates out one point of the finite-rank Ginibre kernel determinant.
  [FiniteGinibreLaw.lean](NHBandPoisson/FiniteGinibreLaw.lean)
  normalizes the ordered tuple law, and
  [FiniteGinibreEmbeddingMarginal.lean](NHBandPoisson/FiniteGinibreEmbeddingMarginal.lean)
  gives the marginal law for every embedding of distinct labels.
  [FiniteGinibreWindowLaw.lean](NHBandPoisson/FiniteGinibreWindowLaw.lean)
  obtains the exact factorial densities at every order on Borel windows.
- [GinibreReferenceLaw.lean](NHBandPoisson/GinibreReferenceLaw.lean)
  constructs the unique infinite Ginibre law with these limiting determinant
  factorial densities on every bounded Borel window. Finite process tightness
  gives a vague subsequential limit, and bounded-window total variation and
  uniform count moments transfer its factorial densities. The Gaussian band
  convergence results apply to this law once the band correlation estimate
  is supplied.
- [RingSpectralFactorialIntensity.lean](NHBandPoisson/RingSpectralFactorialIntensity.lean)
  defines the actual ordered factorial intensities. At rank one their
  coordinate projection gives the existing expected spectrum measure.
  [OrderedFactorialSubconfigurations.lean](NHBandPoisson/OrderedFactorialSubconfigurations.lean)
  checks the factorial multiplicity of the ordering of each subset.
- [GinibreKernel.lean](NHBandPoisson/GinibreKernel.lean) and
  [GinibreHadamardBound.lean](NHBandPoisson/GinibreHadamardBound.lean)
  give the positive semidefinite Ginibre kernel, the diagonal intensity
  $\pi^{-1}$, and the order-$m$ density bound $\pi^{-m}$.
  [GinibrePairCorrelation.lean](NHBandPoisson/GinibrePairCorrelation.lean)
  computes the rank-two correlation and its continuous divided extension,
  with value $\pi^{-2}$ at a collision.
- [FactorialWindowVariation.lean](NHBandPoisson/FactorialWindowVariation.lean)
  proves the thinning inequality of Lemma 12.4.
  [GinibreWindowVariationLimit.lean](NHBandPoisson/GinibreWindowVariationLimit.lean)
  derives uniform total variation on a bounded window from fixed-order
  factorial density convergence and the Ginibre factorial moment bound.

- [BandFactorialDensityTransfer.lean](NHBandPoisson/BandFactorialDensityTransfer.lean)
  restricts the ordered band intensity to the window, with the exact
  factorial normalization of the thinning tests.
  [GinibreProcessConvergence.lean](NHBandPoisson/GinibreProcessConvergence.lean)
  checks both process convergence clauses of Theorem 1.5 given the
  fixed-order correlation estimates and a reference Ginibre law.
  Density statements and bounds can start at a different size for every
  order. [GinibreWindowLawUniqueness.lean](NHBandPoisson/GinibreWindowLawUniqueness.lean)
  proves uniqueness of the inner-regular reference law.
- [SchurFlagCovariance.lean](NHBandPoisson/SchurFlagCovariance.lean)
  proves positivity and annihilation of the frame by the residual
  covariance in Section 10.2. The sum of the compressed residual
  covariances is bounded above by the identity.
  [GaussianRankOneDeterminantDuality.lean](NHBandPoisson/GaussianRankOneDeterminantDuality.lean)
  proves the finite rank-one channel transformation using the mixed
  circular Gaussian moments, the exterior determinant readout, and the
  signed quartic contraction.
  [GinibreFiniteGaussianDuality.lean](NHBandPoisson/GinibreFiniteGaussianDuality.lean)
  proves Equation (10.2) for the product of squared characteristic
  determinants with rectangular spatial channels. The dual matrix has
  two flavor blocks and its off-diagonal entries use the two channel
  Gram matrices. [SchurFlagRingDuality.lean](NHBandPoisson/SchurFlagRingDuality.lean)
  identifies the compressed conditional law and proves Equation (10.2)
  for the ring with dual entry variance $1/W$.
  [SchurFlagDualDividedDensity.lean](NHBandPoisson/SchurFlagDualDividedDensity.lean)
  inserts the identity into the density of the actual factorial intensity.
  [GinibreOrdinaryFactors.lean](NHBandPoisson/GinibreOrdinaryFactors.lean)
  gives the exact algebraic factorization with a diagonal ordinary
  covariance and zero ordinary mean, including the repeated block power.
  [SchurFlagBlockFrameRotation.lean](NHBandPoisson/SchurFlagBlockFrameRotation.lean)
  constructs the block rotations with the Gram square root in the selected
  coordinates.
  [GinibreSupportedFlagFactors.lean](NHBandPoisson/GinibreSupportedFlagFactors.lean)
  obtains the ordinary covariance blocks and zero mean from a flag
  supported on the amplitude coordinates. The dual determinant descends
  to the complementary space under a change of orthonormal basis.
- [GinibreScaledWishart.lean](NHBandPoisson/GinibreScaledWishart.lean)
  proves the exact aligned Wishart translation of Lemma 11.16, including
  the determinant-tilt constant, the restricted cone, and the width
  scaling of the Gaussian Gram law.
  [SchurFlagRingPolarFactors.lean](NHBandPoisson/SchurFlagRingPolarFactors.lean)
  constructs the actual ordinary and special factors and integrates them
  against the product of scaled square Wishart laws and unitary Haar laws.
  [GinibreOrdinarySchurComplement.lean](NHBandPoisson/GinibreOrdinarySchurComplement.lean)
  proves Equation (11.7) for the redistributed polar arguments.
  [GinibreUnitaryAverageLoss.lean](NHBandPoisson/GinibreUnitaryAverageLoss.lean)
  bounds the determinant of the three-unitary average with the exact
  $1/18$ loss constant. [GinibreAngularQuadratic.lean](NHBandPoisson/GinibreAngularQuadratic.lean)
  checks uniform negativity of the local angular quadratic form and the
  cyclic identity of Lemma 11.22.
  [SchurFlagRingRedistributedFactors.lean](NHBandPoisson/SchurFlagRingRedistributedFactors.lean)
  applies polynomial Haar redistribution to the actual conditional moment,
  with upper arguments $R_iU_i$ and lower arguments $U_i^*$. The ordinary
  Schur complement and its cyclic lower block are expressed in those
  variables. [GinibreWeightedCovarianceTrace.lean](NHBandPoisson/GinibreWeightedCovarianceTrace.lean)
  bounds the squared Hilbert–Schmidt norm of scalar-weighted positive
  covariance matrices whose sum is bounded by the identity.
- [GinibreWishartMatrixConcentration.lean](NHBandPoisson/GinibreWishartMatrixConcentration.lean)
  bounds the probability that a rescaled rectangular Wishart matrix leaves
  an identity neighborhood. Each unit-direction quadratic form has an
  exact Gamma law, and polarization gives exponential estimates for the
  whole matrix and for the product of independent radii.
- [SchurFlagRingSpecialBound.lean](NHBandPoisson/SchurFlagRingSpecialBound.lean)
  proves the special determinant envelope of Lemma 11.15 for the
  redistributed ring factors. The squared norm of the ambient regression
  mean equals one third of the Schur cost. Orthogonal compression preserves
  that upper bound, including for complex upper radial arguments.
- [GinibreOrdinarySiteBound.lean](NHBandPoisson/GinibreOrdinarySiteBound.lean)
  proves Lemma 11.14 for the redistributed ring determinant. The
  bordered principal terms give the exact aligned scalar shift, and the
  full radial coefficient retains the angular loss. The proof includes
  singular ordinary lower blocks.
  [GinibreRadialAngularSuppression.lean](NHBandPoisson/GinibreRadialAngularSuppression.lean)
  retains an exponential angular penalty through the ordinary powers
  on a fixed positive radial cone. [GinibreWishartPositiveChart.lean](NHBandPoisson/GinibreWishartPositiveChart.lean)
  bounds failure of that cone exponentially in the width.
  [GinibreWishartTraceMoments.lean](NHBandPoisson/GinibreWishartTraceMoments.lean)
  gives the exact trace Gamma law and bounds growing polynomial moments
  of the largest Wishart radius in a product field.
- [GinibreHaarGaussianStep.lean](NHBandPoisson/GinibreHaarGaussianStep.lean)
  proves the dimension-sharp bound for a single Haar Gaussian step.
  A Cayley-coordinate packing bounds the Haar ball probability by a
  constant times the radius to the power $k^2$. The exact law of the free
  increments then bounds the cyclic angular integral, including an extra
  exponential factor outside the angular chart.
  [GinibreRadialFailureProduct.lean](NHBandPoisson/GinibreRadialFailureProduct.lean)
  bounds a union of radial failures with a multiplicative penalty for
  each failed site.
- [GinibreOutsideChartConditional.lean](NHBandPoisson/GinibreOutsideChartConditional.lean)
  bounds the absolute conditional determinant integral outside the radial
  and angular charts. The bound retains the aligned normalization and
  Gaussian angular order, with an exponential loss for either departure.
  [GinibreSchurSourceEnvelope.lean](NHBandPoisson/GinibreSchurSourceEnvelope.lean)
  integrates the strictly upper source entries and leaves the frame-action
  envelope of Lemma 11.15. [GinibreComplexSegmentTranslation.lean](NHBandPoisson/GinibreComplexSegmentTranslation.lean)
  proves the exact endpoint identity for a complex translation along a
  real segment, which supplies a boundary estimate for radial translation.
- [GinibreComplexBoxTranslation.lean](NHBandPoisson/GinibreComplexBoxTranslation.lean)
  extends this contour estimate to all coordinates of a real box.
  [GinibreHermitianRealVolume.lean](NHBandPoisson/GinibreHermitianRealVolume.lean)
  identifies real entries of the box with the Lebesgue normalization of
  Hermitian matrices. [GinibreComplexRadialWeight.lean](NHBandPoisson/GinibreComplexRadialWeight.lean)
  proves holomorphy and bounds the displaced integrand by a positive-cone
  density. [GinibreWishartNormalizationBound.lean](NHBandPoisson/GinibreWishartNormalizationBound.lean)
  uses the scaled Wishart density and a fixed saddle neighborhood to
  bound its normalization.
- [GinibreRadialTranslation.lean](NHBandPoisson/GinibreRadialTranslation.lean)
  proves the one-site radial translation of Lemma 11.18 in the original
  positive-cone coordinates. The error decays exponentially in the width
  uniformly over the bulk parameter and small complex matrix shifts.
  The estimate applies to entire insertions bounded by a fixed polynomial.
  [GinibreRadialMonomial.lean](NHBandPoisson/GinibreRadialMonomial.lean)
  verifies that bounded-degree entry monomials meet these hypotheses,
  and bounds their shifted Wishart moments.
- [GinibreRingRadialReplacement.lean](NHBandPoisson/GinibreRingRadialReplacement.lean)
  proves the radial replacement of Equation (11.14) at fixed frame,
  triangular source and angular field, provided the ordinary lower
  blocks are invertible and their radial shifts lie near the bulk scalar.
  The proof groups the special determinant into monomials with at most
  $k^2$ entry factors per site and bounds the sum of their coefficients.
- [GinibreRadialReplacementAngularIntegral.lean](NHBandPoisson/GinibreRadialReplacementAngularIntegral.lean)
  verifies the angular chart hypotheses and integrates the conditional
  radial error with its Gaussian angular normalization.
  [GinibreAngularTaylorCoefficients.lean](NHBandPoisson/GinibreAngularTaylorCoefficients.lean)
  checks the linear and quadratic coefficients in Equation (11.16)
  and the purity of the imaginary cubic coefficient.
- [GinibreAngularLogExpansion.lean](NHBandPoisson/GinibreAngularLogExpansion.lean)
  proves Lemma 11.21's local matrix exponential and log-determinant
  expansion through the cubic term with a fourth-order remainder.
- [GinibreCyclicAngularTransfer.lean](NHBandPoisson/GinibreCyclicAngularTransfer.lean)
  proves exact preservation of the group closure constraint under the
  cyclic transfer in Lemma 11.22. [GinibreAngularFilterUniform.lean](NHBandPoisson/GinibreAngularFilterUniform.lean)
  gives the inverse of the linearized transfer with a geometric bound
  uniform over the bulk parameter. [GinibreMatrixLogChart.lean](NHBandPoisson/GinibreMatrixLogChart.lean)
  provides the smooth local inverse of the matrix exponential.
- [GinibreCyclicIncrementInverse.lean](NHBandPoisson/GinibreCyclicIncrementInverse.lean)
  solves the nonlinear logarithm recursion on a bulk-uniform Hermitian
  chart. The inverse satisfies the unitary increment equation exactly
  and has a geometric pointwise bound on the influence of earlier
  sites. [GinibreBCHLogarithm.lean](NHBandPoisson/GinibreBCHLogarithm.lean)
  controls the second-order Baker–Campbell–Hausdorff remainder, and
  [GinibreAngularMatrixQuadratic.lean](NHBandPoisson/GinibreAngularMatrixQuadratic.lean)
  proves the cyclic quadratic identity in Hilbert–Schmidt norm.
- [GinibreCyclicIncrementChart.lean](NHBandPoisson/GinibreCyclicIncrementChart.lean)
  proves both geometric bounds in Lemma 11.22(3) and the inclusion of
  a smaller fixed ball in the image. [GinibreAngularFractionalClosure.lean](NHBandPoisson/GinibreAngularFractionalClosure.lean)
  applies the cyclic transfer to the unitary fractional steps and
  preserves their central closure weights.
- [GinibreCyclicAngularErrors.lean](NHBandPoisson/GinibreCyclicAngularErrors.lean)
  gives the quartic error of Lemma 11.22(5).
  [GinibreAngularJacobianCommutator.lean](NHBandPoisson/GinibreAngularJacobianCommutator.lean)
  proves the real coordinate trace cancellation, and
  [GinibreCyclicFilterDeterminant.lean](NHBandPoisson/GinibreCyclicFilterDeterminant.lean)
  computes the determinant of the linear change of coordinates.
- [GinibreAngularBCHDerivative.lean](NHBandPoisson/GinibreAngularBCHDerivative.lean)
  proves the first-order derivative expansion of the logarithmic
  angular transfer with a quadratic operator-norm error.
  [GinibreJacobianLogDet.lean](NHBandPoisson/GinibreJacobianLogDet.lean)
  gives a dimension-independent log-determinant error in terms of the
  squared Frobenius norm. [GinibreAngularFilterOperator.lean](NHBandPoisson/GinibreAngularFilterOperator.lean)
  bounds the inverse filter operator uniformly in the cycle length.
- [GinibreCyclicCoordinateJacobianBound.lean](NHBandPoisson/GinibreCyclicCoordinateJacobianBound.lean)
  proves the Jacobian formula for the actual cyclic transfer in
  Lebesgue coordinates, with leading determinant $(\det\Phi)^{k^2}$
  and a log correction bounded by the sum of squared Hilbert–Schmidt
  norms.
- [GinibreCayleyHaarMeasure.lean](NHBandPoisson/GinibreCayleyHaarMeasure.lean)
  identifies normalized Haar measure with the pushforward of the Cayley
  chart density $|\det(I-iH)|^{-2k}$. The exact left-translation Jacobian
  cancels the density ratio. A Fubini argument shows that each translated
  chart excludes a Lebesgue-null set.
- [GinibreExponentialHaarMeasure.lean](NHBandPoisson/GinibreExponentialHaarMeasure.lean)
  gives the normalized one-site Haar density in exponential coordinates.
  [GinibreCyclicHaarJacobian.lean](NHBandPoisson/GinibreCyclicHaarJacobian.lean)
  multiplies the real-coordinate Jacobian by the product density ratio.
  The leading determinant is unchanged, and the log correction in
  Lemma 11.22(4) is quadratic uniformly in the number of sites.
- [GinibreCyclicHaarChangeOfVariables.lean](NHBandPoisson/GinibreCyclicHaarChangeOfVariables.lean)
  proves the integral change of variables for the actual injective
  cyclic transfer on a fixed chart for product Haar measure.
  The exact formula applies to all measurable nonnegative integrands,
  including a central smoothing of the product-closure constraint.
- [GinibreBridgePrefix.lean](NHBandPoisson/GinibreBridgePrefix.lean)
  gives the exact partition and prefix law for a closed convolution
  bridge. [GinibreBridgeRotation.lean](NHBandPoisson/GinibreBridgeRotation.lean)
  checks cyclic invariance of the weighted Haar measure.
  [GinibreBridgeKernelMaximum.lean](NHBandPoisson/GinibreBridgeKernelMaximum.lean)
  proves the maximum at the identity for symmetric unitary convolution
  semigroups. Applying these formulas to the heat bridge requires
  the short-time unitary heat-kernel estimates.
- [GinibreCentralApproximateIdentity.lean](NHBandPoisson/GinibreCentralApproximateIdentity.lean)
  constructs a central approximate identity and verifies that smoothing
  the ordered product constraint converges to integration on the exact
  closure fiber for bounded continuous integrands.
- [GinibreBridgeWindowDomination.lean](NHBandPoisson/GinibreBridgeWindowDomination.lean)
  obtains the uniform window bound from two-sided diagonal estimates.
  [GinibreQuarticStepMoment.lean](NHBandPoisson/GinibreQuarticStepMoment.lean)
  proves the one-step quartic estimate under a Gaussian upper envelope.
  [GinibreBridgeWindowErrors.lean](NHBandPoisson/GinibreBridgeWindowErrors.lean)
  combines it with domination on two windows. The geometric memory
  bounds transfer quadratic and quartic sums through the nonlinear inverse.
- [GinibreAngularHessianFactor.lean](NHBandPoisson/GinibreAngularHessianFactor.lean)
  proves the exact matrix factorization of the angular Hessian in
  Lemma 11.22(1).
- [GinibreMicroscopicSourceScale.lean](NHBandPoisson/GinibreMicroscopicSourceScale.lean)
  expands the actual radial trace at the microscopic scale. It cancels
  the cyclic term linear in the increments and proves the deterministic
  remainder in Lemma 11.27(2).
- [GinibreSpecialSiteEdge.lean](NHBandPoisson/GinibreSpecialSiteEdge.lean)
  factors the scalar conditional mean through the two adjacent edge
  differences as in Lemma 11.30(1).
- [GinibreSpecialEdgeVariance.lean](NHBandPoisson/GinibreSpecialEdgeVariance.lean)
  rewrites the three-site regression variance in the two edge differences.
  [GinibreSpecialCompressionFactor.lean](NHBandPoisson/GinibreSpecialCompressionFactor.lean)
  gives the exact determinant factor from the compressed edge map.
  [GinibreComplementaryMinor.lean](NHBandPoisson/GinibreComplementaryMinor.lean)
  proves the complementary-minor identity for an invertible augmented matrix.
- [GinibreFlatSpecialCompression.lean](NHBandPoisson/GinibreFlatSpecialCompression.lean)
  computes the compressed flat determinant by unitary Fourier
  diagonalization. The determinant equals $\Delta_q^d$, where $d$ is the
  flavor dimension. [GinibreFlatEdgeInverse.lean](NHBandPoisson/GinibreFlatEdgeInverse.lean)
  proves the uniform flat edge Schur inverse bound.
- [GinibreBandedInverse.lean](NHBandPoisson/GinibreBandedInverse.lean)
  gives a geometric entrywise bound for a banded contractive Neumann series.
  [GinibreL2InversePerturbation.lean](NHBandPoisson/GinibreL2InversePerturbation.lean)
  gives a dimension-independent inverse bound for small operator-norm
  perturbations.
- [GinibreFlatAugmentedInverse.lean](NHBandPoisson/GinibreFlatAugmentedInverse.lean)
  bounds the flat augmented operator and its inverse uniformly in the ring
  length, with an explicit dependence on the bulk margin.
  [GinibreBandedGramInverse.lean](NHBandPoisson/GinibreBandedGramInverse.lean)
  gives exponential entrywise decay from the bandwidth and uniform bounds
  on the operator and its inverse.
- [GinibreCycleEdgeJacobian.lean](NHBandPoisson/GinibreCycleEdgeJacobian.lean)
  evaluates the squared compressed edge determinant in Lemma 11.31.
  It is $L^{2d}$ times the determinant of the site average of the inverse
  frame masses. [GinibreLocalPerturbedInverse.lean](NHBandPoisson/GinibreLocalPerturbedInverse.lean)
  supplies bounds in cyclic site distance for banded perturbations with
  fixed operator and inverse norms at the reference operator.
- [GinibreExtensiveDeterminantBound.lean](NHBandPoisson/GinibreExtensiveDeterminantBound.lean)
  controls the complex relative log determinant by the linear trace term,
  the entry sum of the local remainder, and the squared Hilbert–Schmidt
  norm of the full perturbation, uniformly in the matrix dimension.
  [GinibreRelativeEdgeVariance.lean](NHBandPoisson/GinibreRelativeEdgeVariance.lean)
  expresses the edge coefficients in the two relative frame matrices.
  [GinibreScalarAugmentedGauge.lean](NHBandPoisson/GinibreScalarAugmentedGauge.lean)
  checks the determinant and norm invariance of the site and edge gauge.
  [GinibrePeriodicSparseNorm.lean](NHBandPoisson/GinibrePeriodicSparseNorm.lean)
  bounds the operator norm by the maximum entry size times a constant
  depending only on the bandwidth and internal dimension.
- [GinibreCycleSpecialJacobi.lean](NHBandPoisson/GinibreCycleSpecialJacobi.lean)
  constructs the paired orthonormal frames and checks the scalar special
  determinant factorization in Lemma 11.31 for the cycle difference.
  [GinibreCutVolterra.lean](NHBandPoisson/GinibreCutVolterra.lean) proves
  the cut-cycle recovery identity, and
  [GinibreResidualGrade.lean](NHBandPoisson/GinibreResidualGrade.lean)
  passes the residual through the same compression as in Lemma 11.37.
- [GinibreRangeProjectionDeterminant.lean](NHBandPoisson/GinibreRangeProjectionDeterminant.lean)
  supplies the rank-dependent determinant bound in Lemma 11.38.
  [GinibreFlatNormalizationStirling.lean](NHBandPoisson/GinibreFlatNormalizationStirling.lean)
  bounds the error in the logarithm of the flat factorial ratio by an
  explicit constant times $L/n$.
- [GinibreFlatCompactNormalization.lean](NHBandPoisson/GinibreFlatCompactNormalization.lean)
  evaluates the flat Haar partition by an orthogonal split of the
  independent Gaussian site modes. Its exact factorial ratio and
  [Gaussian prefactor](NHBandPoisson/GinibreFlatCompactAsymptotic.lean)
  give the normalization of Lemma 11.26.
- [GinibreDenseCoareaConstant.lean](NHBandPoisson/GinibreDenseCoareaConstant.lean)
  checks the absolute dense prefactor and the dimension of the strictly
  triangular variables. [GinibreCompactDenseUnits.lean](NHBandPoisson/GinibreCompactDenseUnits.lean)
  checks the product of the ordinary radial and compact factors.
  [GinibreDenseCalibration.lean](NHBandPoisson/GinibreDenseCalibration.lean)
  bounds the difference between the dense moments in Lemma 12.3.
- [GinibreOrbitalStability.lean](NHBandPoisson/GinibreOrbitalStability.lean)
  bounds the microscopic orbital insertion by one, checks invariance
  under centering, and controls the change from replacing the unitary
  angle by a common angle.
- [GinibreRankTwoOrbitalIntegral.lean](NHBandPoisson/GinibreRankTwoOrbitalIntegral.lean)
  evaluates the two-point Haar orbital integral in Lemma 11.28,
  including at repeated arguments.
- [GinibreOrbitalCornerSecular.lean](NHBandPoisson/GinibreOrbitalCornerSecular.lean)
  gives the characteristic polynomial of a principal corner for arbitrary
  unitary eigenvectors. [GinibreOrbitalInterlacingRoots.lean](NHBandPoisson/GinibreOrbitalInterlacingRoots.lean)
  factors the secular polynomial and recovers the positive weights from its
  interlacing roots. [GinibreOrbitalCauchyDeterminant.lean](NHBandPoisson/GinibreOrbitalCauchyDeterminant.lean)
  checks the determinant identity used in the higher-order corner calculation.
- [GinibreOrbitalInterlacingChart.lean](NHBandPoisson/GinibreOrbitalInterlacingChart.lean)
  verifies the residue change of variables with the Vandermonde-ratio
  Jacobian. [GinibreHaarSimplexLaw.lean](NHBandPoisson/GinibreHaarSimplexLaw.lean)
  gives the full constant-density simplex law of the squared entries in
  a Haar unitary column. [GinibreHaarOrbitalCornerLaw.lean](NHBandPoisson/GinibreHaarOrbitalCornerLaw.lean)
  combines the two formulas, and
  [GinibreOrbitalCornerSpectrum.lean](NHBandPoisson/GinibreOrbitalCornerSpectrum.lean)
  identifies the measurable roots with the actual Haar corner spectrum.
- [GinibreOrbitalRealHCIZ.lean](NHBandPoisson/GinibreOrbitalRealHCIZ.lean)
  proves the real HCIZ determinant formula at every finite order for
  strictly ordered spectra. The induction uses normalized Haar averaging
  on the smaller unitary group and integrates the determinant over the
  interlacing intervals.
- [GinibreOrbitalComplexHCIZ.lean](NHBandPoisson/GinibreOrbitalComplexHCIZ.lean)
  continues that formula to arbitrary complex spectra. The resulting
  [orbital determinant](NHBandPoisson/GinibreOrbitalKernelDeterminant.lean)
  has the exact normalization in Lemma 11.28 at each order.
  [GinibreOrbitalDividedDensity.lean](NHBandPoisson/GinibreOrbitalDividedDensity.lean)
  gives the continuous nonnegative divided Ginibre density, including
  collisions.
- [GinibreConeSimplexDisintegration.lean](NHBandPoisson/GinibreConeSimplexDisintegration.lean)
  proves that the fixed-sum simplex and anchored positive-cone
  integrals agree for measurable congruence-invariant weights.
  [GinibrePositiveFrameCone.lean](NHBandPoisson/GinibrePositiveFrameCone.lean)
  applies the formula to the marked action and proves finiteness
  above an explicit width threshold. [GinibreFlatPositiveFrame.lean](NHBandPoisson/GinibreFlatPositiveFrame.lean)
  evaluates the flat reference partition as the exact multivariate
  beta ratio. [GinibreFlatPositiveFrameStirling.lean](NHBandPoisson/GinibreFlatPositiveFrameStirling.lean)
  bounds its relative error against the explicit flat Gaussian volume
  by a rank-dependent constant times $L/W$. [GinibreFrameOrderedClosure.lean](NHBandPoisson/GinibreFrameOrderedClosure.lean)
  checks the last-row closure equations of Lemma 11.4 for arbitrary
  finite products. [GinibreFrameRowMeanShift.lean](NHBandPoisson/GinibreFrameRowMeanShift.lean)
  verifies the constant shift and real Lebesgue Jacobian for each row.
  [GinibreFrameTangentEnergy.lean](NHBandPoisson/GinibreFrameTangentEnergy.lean)
  splits the tangent energy into scalar ring energies.
  [GinibrePositiveFrameLogTraceTaylor.lean](NHBandPoisson/GinibrePositiveFrameLogTraceTaylor.lean)
  bounds the cubic and fourth-order remainders of the log determinant
  and inverse trace of a positive matrix near the identity.
  [GinibrePositiveFrameCyclicExpansion.lean](NHBandPoisson/GinibrePositiveFrameCyclicExpansion.lean)
  gives the cubic error in relative Gram coordinates and checks that
  the linear traces cancel before product closure.
  [GinibreFrameTangentGaussian.lean](NHBandPoisson/GinibreFrameTangentGaussian.lean)
  identifies the tangent density as the product of pinned scalar Gaussian laws.
  [GinibreFrameTangentPathTail.lean](NHBandPoisson/GinibreFrameTangentPathTail.lean)
  bounds all normalized component prefixes by a fixed-rank Gaussian tail.
  [GinibreFramePrefixWeightDiagonal.lean](NHBandPoisson/GinibreFramePrefixWeightDiagonal.lean)
  identifies the actual diagonal weights in the exact closure Jacobian.
  [GinibreFrameJacobianStability.lean](NHBandPoisson/GinibreFrameJacobianStability.lean)
  bounds the log Jacobian and identifies its linear variation up to
  quadratic error. [GinibreFrameShiftEnergy.lean](NHBandPoisson/GinibreFrameShiftEnergy.lean)
  checks the exact energy cost of the constant closure shifts.
  [GinibreFrameSpectralChart.lean](NHBandPoisson/GinibreFrameSpectralChart.lean)
  gives an action gap for a relative Gram increment outside the chart.
  [GinibrePositiveFrameActionTail.lean](NHBandPoisson/GinibrePositiveFrameActionTail.lean)
  integrates the positive weight over action-gap sets with an
  exponential penalty and an open-cone path bound.
  [GinibreConeBetaIntegral.lean](NHBandPoisson/GinibreConeBetaIntegral.lean)
  proves the matrix beta-prime integral on the cone.
  [GinibreConePairMassStirling.lean](NHBandPoisson/GinibreConePairMassStirling.lean)
  bounds the exact pair mass at Gaussian scale.
  [GinibrePositiveFrameGaussianTail.lean](NHBandPoisson/GinibrePositiveFrameGaussianTail.lean)
  retains this scale in each free increment when integrating the action tail.
  [GinibrePositiveFrameOffChart.lean](NHBandPoisson/GinibrePositiveFrameOffChart.lean)
  proves the integrated exponential bound outside a measurable,
  congruence-invariant Gram chart relative to the flat Gaussian volume.
  [GinibreFrameTriangularCoordinates.lean](NHBandPoisson/GinibreFrameTriangularCoordinates.lean)
  verifies the explicit triangular chart and its two inverse identities.
  [GinibreFrameQuadraticComparison.lean](NHBandPoisson/GinibreFrameQuadraticComparison.lean)
  bounds the difference between the original marked action and the
  quadratic tangent action by a sum of local cubes.
  [GinibreGaussianClippedQuartic.lean](NHBandPoisson/GinibreGaussianClippedQuartic.lean)
  proves a uniform exponential bound for the clipped quartic cost under
  a bounded Gaussian covariance. It uses a convex envelope with quadratic
  growth and adds independent Gaussian noise to reach isotropic covariance.
  [GinibreGaussianCubicTilt.lean](NHBandPoisson/GinibreGaussianCubicTilt.lean)
  combines this bound with the Gaussian rotation inequality for a centered
  smooth tilt with the corresponding derivative bound.
  [GinibreFrameLocalRemainder.lean](NHBandPoisson/GinibreFrameLocalRemainder.lean)
  verifies an odd cubic term, a quartic error and a quadratic derivative
  bound near the identity. [GinibreFrameRemainderSum.lean](NHBandPoisson/GinibreFrameRemainderSum.lean)
  identifies the exact cyclic action with the tangent action plus the
  sum of those local remainders.
- [GinibreCycleNormalizingFactors.lean](NHBandPoisson/GinibreCycleNormalizingFactors.lean)
  proves the exact product over the nonconstant cycle values,
  $L^2/3^{L-1}$, and a uniform positive lower bound on the second
  factor appearing in Section 12.1.
- [WideBandOriginDensity.lean](NHBandPoisson/WideBandOriginDensity.lean)
  uses the existing origin comparison to prove convergence of the
  actual wide-band mean density at zero to $1/\pi$.

- [GinibreFrameOrdinaryHaar.lean](NHBandPoisson/GinibreFrameOrdinaryHaar.lean)
  proves the one-site triangular Haar density, with the factor $2^k$ in
  the paper's log-diagonal coordinates.
- [GinibrePositiveFrameClosedIntegral.lean](NHBandPoisson/GinibrePositiveFrameClosedIntegral.lean)
  expresses the marked cone partition exactly in free triangular coordinates.
  The last increment closes the product, and its terminal Haar weight is kept
  explicit in the integral.
- [GinibreFrameRankHaarStep.lean](NHBandPoisson/GinibreFrameRankHaarStep.lean)
  proves cancellation of the terminal factor against the free-row Jacobian,
  leaving the inverse squared determinant of the mean row weight.
- [GinibreFrameTangentLikelihood.lean](NHBandPoisson/GinibreFrameTangentLikelihood.lean)
  gives the quadratic-mean bound for the clipped likelihood under the
  additive tangent bridge.

- [GinibreFrameClosedLikelihood.lean](NHBandPoisson/GinibreFrameClosedLikelihood.lean)
  identifies the marked positive partition as the tangent partition times
  the expectation of the exact closed-action likelihood. This uses the
  successive row shifts and the free-coordinate tangent Gaussian density.
- [GinibreFrameJacobianTangentMoments.lean](NHBandPoisson/GinibreFrameJacobianTangentMoments.lean)
  proves that the full product Jacobian has mean $1+O(L/W)$ and squared
  $L^2$ error $O(L/W)$ under the tangent Gaussian.

- [GinibreFrameSuccessiveShiftEnergy.lean](NHBandPoisson/GinibreFrameSuccessiveShiftEnergy.lean)
  shows that exact closure adds one site-independent shear. Its quadratic
  cost has an exact nonnegative expression for bulk parameters.
- [QuadraticRingWeightedPrefix.lean](NHBandPoisson/QuadraticRingWeightedPrefix.lean)
  bounds the maximum of the weighted prefixes of the scalar tangent bridge.
  The fixed even moments have scale $(A\sqrt{L/W})^{2p}$ for weights bounded
  by $A$, uniformly in the number of sites.

- [GinibreFrameConditionalShear.lean](NHBandPoisson/GinibreFrameConditionalShear.lean)
  controls all prefixes of a row with frozen matrix weights. The Gaussian
  row components have a product law independent of the leading fields.
- [GinibreFrameAdjacentQuartic.lean](NHBandPoisson/GinibreFrameAdjacentQuartic.lean)
  controls the joint exponential of the cubic remainder and the clipped
  quartic penalty at adjacent pairs.
- [GinibreFrameClippedClosedDominance.lean](NHBandPoisson/GinibreFrameClippedClosedDominance.lean)
  bounds the change of the clipped action under exact closure using the
  nonnegative quadratic displacement cost.
- [GinibreFrameSmoothClosedLikelihood.lean](NHBandPoisson/GinibreFrameSmoothClosedLikelihood.lean)
  gives uniform bounds on every fixed positive integer moment of the
  smooth closed likelihood for $L/W$ at most one.

- [GinibreFrameSmoothLikelihoodAgreement.lean](NHBandPoisson/GinibreFrameSmoothLikelihoodAgreement.lean)
  identifies the smooth likelihood with the exact one on the clipping box.
- [GinibreFrameSmoothLikelihoodMean.lean](NHBandPoisson/GinibreFrameSmoothLikelihoodMean.lean)
  bounds the smooth likelihood's mean error by $L/W$ and the quadratic-mean
  logarithmic shift.
- [GinibreFramePrefixShearBounds.lean](NHBandPoisson/GinibreFramePrefixShearBounds.lean)
  bounds the deviations of the bordered prefix and its inverse using the
  preceding block and the corrected row.
- [GinibreFrameShiftMomentDisintegration.lean](NHBandPoisson/GinibreFrameShiftMomentDisintegration.lean)
  integrates the Gaussian row shift under frozen weights, expressing its
  bound in terms of the centered weight and inverse mean weight.

- [GinibreFramePrefixRankAdvance.lean](NHBandPoisson/GinibreFramePrefixRankAdvance.lean)
  proves all fixed moment bounds for the anchored triangular prefixes and
  their inverses at scale $\sqrt{L/W}$, and for the conditional row shifts
  at scale $1/W$.
- [GinibreFrameSmoothClosedLikelihoodMeanBound.lean](NHBandPoisson/GinibreFrameSmoothClosedLikelihoodMeanBound.lean)
  proves that the smooth closed likelihood has mean $1+O(L/W)$ uniformly
  in the bulk mark.
- [GinibreFrameSmoothClippingMass.lean](NHBandPoisson/GinibreFrameSmoothClippingMass.lean)
  bounds the smooth closed likelihood mass outside the clipping box by
  $O((L/W)^m)$ for each fixed $m$.

- [GinibreFrameClippingGramChart.lean](NHBandPoisson/GinibreFrameClippingGramChart.lean)
  puts the complement of the clipping box into the complement of a
  fixed Gram chart after exact closure.
- [GinibreFrameTrueClippingMass.lean](NHBandPoisson/GinibreFrameTrueClippingMass.lean)
  transports the integrated Gram-chart tail to the true likelihood
  under the additive tangent Gaussian.
- [GinibreFramePartitionComparison.lean](NHBandPoisson/GinibreFramePartitionComparison.lean)
  bounds the true partition between the tangent contribution with
  relative error $O(L/W)$ and the same contribution plus the global tail.

- [GinibreFrameTangentNormalization.lean](NHBandPoisson/GinibreFrameTangentNormalization.lean)
  evaluates the marked tangent partition in terms of the nonconstant
  Fourier determinant and the flat Wishart scale.
- [GinibreFrameRelativePartition.lean](NHBandPoisson/GinibreFrameRelativePartition.lean)
  proves that the true positive-frame partition is the tangent
  partition times $1+O(L/W)$ for small $L/W$, uniformly in the bulk mark.

- [GinibreFrameGaussianRowRegression.lean](NHBandPoisson/GinibreFrameGaussianRowRegression.lean)
  identifies the frozen-row constraint density and proves that the
  Gaussian regression residual is independent of the constraint.
- [GinibreFrameCyclicRowBounds.lean](NHBandPoisson/GinibreFrameCyclicRowBounds.lean)
  bounds the conditioned cyclic covariance by $C/W$ and the
  constraint-density ratio by the diagonal Jacobian times a constant.
- [GinibreFrameClosingGaussianGraph.lean](NHBandPoisson/GinibreFrameClosingGaussianGraph.lean)
  identifies the Gaussian constraint graph with the exact triangular row.
- [GinibreFrameQuadraticRemainderTransfer.lean](NHBandPoisson/GinibreFrameQuadraticRemainderTransfer.lean)
  proves the fixed-moment bounds for the exact action relative to the
  normalized quadratic measure on the clipping box.

- [GinibreFrameConditionedRowKernel.lean](NHBandPoisson/GinibreFrameConditionedRowKernel.lean)
  constructs the measurable probability kernel for a shear row
  given the preceding ranks and the current diagonal.
- [GinibreFrameRankTangentPartition.lean](NHBandPoisson/GinibreFrameRankTangentPartition.lean)
  matches the scalar additive normalization to the ratio of successive
  tangent partitions.
- [GinibreFrameHierarchicalCoarea.lean](NHBandPoisson/GinibreFrameHierarchicalCoarea.lean)
  expresses the exact quadratic integral in tangent units as the
  hierarchical Gaussian integral weighted by the product of closing ratios.
- [GinibreFrameHierarchicalDensityBound.lean](NHBandPoisson/GinibreFrameHierarchicalDensityBound.lean)
  bounds this product by a rank-dependent constant times the diagonal
  Jacobian.

- [GinibreFrameNormalizedQuartic.lean](NHBandPoisson/GinibreFrameNormalizedQuartic.lean)
  proves the fixed even moments of the scaled quartic size at scale
  $\sqrt{L/W}$ and bounds its exponential square moment on the clipping
  box under the normalized true positive-frame law.

- [GinibreDyadicMean.lean](NHBandPoisson/GinibreDyadicMean.lean)
  bounds the mean weighted Gaussian supremum over at most $j$ disjoint
  cut intervals by $Cj\sqrt{Lv}$ when the covariance is at most $vI$.
- [GinibreIntervalSupportLipschitz.lean](NHBandPoisson/GinibreIntervalSupportLipschitz.lean)
  gives the $\sqrt L$ Lipschitz constant in the ambient row, uniformly
  in the frozen weights and the interval count.

- [GinibreFrameFrozenIntervalExponential.lean](NHBandPoisson/GinibreFrameFrozenIntervalExponential.lean)
  gives the conditional exponential bound for the whole complex shear
  row, with covariance scale $1/W$ uniformly in the preceding ranks.
- [GinibreComplexIntervalSketch.lean](NHBandPoisson/GinibreComplexIntervalSketch.lean)
  identifies the complex weighted interval readout with the real
  support bound by allowing a unit complex phase in each interval.
- [GinibreDiagonalIntervalExcursion.lean](NHBandPoisson/GinibreDiagonalIntervalExcursion.lean)
  bounds sums of diagonal excursions over disjoint intervals by the
  constant-weight Gaussian support function.
- [GinibreFrameIntervalRowProduct.lean](NHBandPoisson/GinibreFrameIntervalRowProduct.lean)
  gives the exact triangular interval product with the weighted shear
  sum and the inverse weight at the left endpoint.
- [GinibreFrameClosedTransferRecursion.lean](NHBandPoisson/GinibreFrameClosedTransferRecursion.lean)
  controls the transfer and its inverse over any disjoint interval
  family by the lower-rank maximum and the two Gaussian support functions.
- [GinibreFrameHierarchicalTransferMGF.lean](NHBandPoisson/GinibreFrameHierarchicalTransferMGF.lean)
  integrates the recursion under the hierarchical law. The log moment
  generating function is bounded by
  $C_k t j\sqrt{L/W}+D_k t^2 L/W$ for an interval count of at most $j$.
- [GinibreFrameQuadraticLawIdentification.lean](NHBandPoisson/GinibreFrameQuadraticLawIdentification.lean)
  identifies the exact quadratic measure in additive coordinates with
  the hierarchical law weighted by the product of closing ratios.
- [GinibreFrameTransferDensityMoments.lean](NHBandPoisson/GinibreFrameTransferDensityMoments.lean)
  bounds all fixed moments of that product by the diagonal Jacobian
  and the one-interval transfer estimate.
- [GinibreFrameTrueTransferTail.lean](NHBandPoisson/GinibreFrameTrueTransferTail.lean)
  gives transfer moments and the Gaussian upper tail under the true
  normalized frame law on the clipping chart.
- [GinibreFrameGreedyTransferTail.lean](NHBandPoisson/GinibreFrameGreedyTransferTail.lean)
  gives the Gaussian tail and fixed exponential-square moments of the
  greedy interval count in Lemma 11.12.
- [GinibreFrameGreedyLocalTransfer.lean](NHBandPoisson/GinibreFrameGreedyLocalTransfer.lean)
  bounds each subinterval transfer and its inverse within a greedy
  piece, including the single-step overshoot at its endpoint. The
  transfer size uses the entrywise maximum norm at fixed rank.
- [GinibreWishartCenteredTracePowers.lean](NHBandPoisson/GinibreWishartCenteredTracePowers.lean)
  bounds the centered trace sum of independent radial Wisharts at the
  square-root length-to-width scale, with fixed exponential moments.
- [GinibreWishartQuadraticMoments.lean](NHBandPoisson/GinibreWishartQuadraticMoments.lean)
  bounds the sum of clipped squared radial deviations at the
  length-to-width scale, with fixed exponential moments. These are
  the radial estimates used for the scalar determinant in Lemma 11.35.
- [GinibreFlatRadialTrace.lean](NHBandPoisson/GinibreFlatRadialTrace.lean)
  computes the flat radial trace-log coefficient and bounds it
  uniformly in the site count on the bulk range.
- [GinibreInvariantTraceLinear.lean](NHBandPoisson/GinibreInvariantTraceLinear.lean)
  shows that diagonal sign conjugation and permutation symmetry force a
  linear functional on Hermitian perturbations to be a trace multiple.
- [GinibreAngularTracePhase.lean](NHBandPoisson/GinibreAngularTracePhase.lean)
  identifies the trace winding around the unitary cycle and proves
  its vanishing in a common small chart.
- [GinibreAngularMixedCubic.lean](NHBandPoisson/GinibreAngularMixedCubic.lean)
  telescopes the pure angular cubes, leaving a mixed cubic independent
  of the bulk parameter.
- [GinibreAngularCovarianceReplacement.lean](NHBandPoisson/GinibreAngularCovarianceReplacement.lean)
  bounds the window variance from independent replacements with
  geometrically decreasing error.
- [GinibreCausalFilterWindow.lean](NHBandPoisson/GinibreCausalFilterWindow.lean)
  gives the geometric $L^p$ tail of the cut filter, and
  [GinibreIndependentWindow.lean](NHBandPoisson/GinibreIndependentWindow.lean)
  gives independence of disjoint coordinate readouts and odd centering.

- [GinibreCausalAngularMoments.lean](NHBandPoisson/GinibreCausalAngularMoments.lean)
  proves the variance bound for the filtered mixed cubic on an independent
  window, including sums over subsets of the window. The later readout loses
  its shared past with geometrically decaying error in $L^2$.
- [GinibreCyclicFilterLp.lean](NHBandPoisson/GinibreCyclicFilterLp.lean)
  bounds the cyclic truncation tail using only marginal moments.
  [GinibreCyclicAngularWindow.lean](NHBandPoisson/GinibreCyclicAngularWindow.lean)
  identifies the truncated cyclic cubic with the causal readout on a
  window extended backward to contain all of its inputs.

- [GinibreBridgeAngularQuarters.lean](NHBandPoisson/GinibreBridgeAngularQuarters.lean)
  proves the variance bound for the sum of truncated cyclic cubics under
  the closed bridge, given the heat-kernel peak and step-log moment bounds.
  The four extended windows each use at most two thirds of the ring.
  [GinibreCyclicAngularTail.lean](NHBandPoisson/GinibreCyclicAngularTail.lean)
  quantifies the discarded lags.
  [GinibreBridgeOneStep.lean](NHBandPoisson/GinibreBridgeOneStep.lean)
  transfers fixed moments and the probability of a chart exit from the
  one-step heat law to the bridge.

- [GinibreBridgeAngularFull.lean](NHBandPoisson/GinibreBridgeAngularFull.lean)
  combines the truncated variance and the discarded lags for the full
  cyclic filter, with sixth moments supplied by marginal domination.
  [GinibreLinearAngularPhase.lean](NHBandPoisson/GinibreLinearAngularPhase.lean)
  identifies the summed imaginary cubic on the linear inverse chart and
  gives the $L/W$ squared phase scale from the sixth-moment bound.
  [GinibreAngularChartCubicError.lean](NHBandPoisson/GinibreAngularChartCubicError.lean)
  proves the quartic cost of replacing the actual nonlinear chart by its
  linear inverse. Eighth moments control this error in $L^2$.

- [GinibreClippedUnitaryLog.lean](NHBandPoisson/GinibreClippedUnitaryLog.lean)
  constructs a measurable Hermitian logarithm on an inversion-symmetric
  neighborhood and extends it by zero. The logarithm changes sign under
  inversion.
  [GinibreComplexAngularMultiplier.lean](NHBandPoisson/GinibreComplexAngularMultiplier.lean)
  combines real and phase errors and gives a quadratic phase contribution
  to the mean under conjugation symmetry.
- [GinibreCircleHeatDensity.lean](NHBandPoisson/GinibreCircleHeatDensity.lean)
  identifies the circle Gaussian step law with the periodized real
  Gaussian density. The step laws are symmetric probability measures
  and satisfy the exact convolution identity.

- [GinibreCircleHeatBounds.lean](NHBandPoisson/GinibreCircleHeatBounds.lean)
  gives a finite, positive, even kernel with local Gaussian bounds.
  [GinibreCircleHeatKernel.lean](NHBandPoisson/GinibreCircleHeatKernel.lean)
  verifies pointwise convolution in probability Haar units, and
  [GinibreCircleHeatMoments.lean](NHBandPoisson/GinibreCircleHeatMoments.lean)
  gives the Gaussian exit and moment scales on the circle.
- [GinibreAngularDeterminantNormalization.lean](NHBandPoisson/GinibreAngularDeterminantNormalization.lean)
  computes the angular Hessian determinant on the nonconstant Fourier modes.
  [GinibreAngularHeatPrefactor.lean](NHBandPoisson/GinibreAngularHeatPrefactor.lean)
  matches the resulting determinant and heat time with the flat Gaussian
  prefactor.

- [GinibreRingResidualBlock.lean](NHBandPoisson/GinibreRingResidualBlock.lean)
  proves frame invariance, row sparsity, and the squared row-energy estimate
  for the ring residual in Lemma 11.36.
- [GinibreTensorVolterra.lean](NHBandPoisson/GinibreTensorVolterra.lean)
  identifies cut transfers with the actual closed frame prefixes and
  bounds the reset entries and their difference from the full propagator.
  The incoming part factors through one internal vector per interval.
- [GinibreSparseTransferBounds.lean](NHBandPoisson/GinibreSparseTransferBounds.lean)
  bounds the squared Frobenius norm and localized inverse trace of a
  row-sparse residual multiplied by a bounded transfer.
- [GinibreResidualCircleExponent.lean](NHBandPoisson/GinibreResidualCircleExponent.lean)
  derives the quadratic interval-count exponent for a low-rank
  determinant perturbation under the norm and trace bounds of Lemma 11.39.

- [GinibreNormalCompressionCircle.lean](NHBandPoisson/GinibreNormalCompressionCircle.lean)
  identifies the bordered and compressed determinant moduli and proves
  the circle estimate under the ambient inverse and reset norm bounds.
- [GinibreGradeGaussianAbsorption.lean](NHBandPoisson/GinibreGradeGaussianAbsorption.lean)
  bounds the sum of the positive grades by the square-root aspect scale
  at the circle radius and reserves half of the Schur Gaussian.
- [GinibreTriangularGaussianSandwich.lean](NHBandPoisson/GinibreTriangularGaussianSandwich.lean)
  evaluates the flat Gaussian integral over the strict upper variables
  and gives the integral comparison for quadratic cost bounds.
- [GinibreSchurFrameQuadratic.lean](NHBandPoisson/GinibreSchurFrameQuadratic.lean)
  bounds the departure from the flat cost quadratically in the heights.
  The scalar-source cross term has the ordered cyclic
  summation-by-parts identity.
- [GinibreRingInverseSummability.lean](NHBandPoisson/GinibreRingInverseSummability.lean)
  gives geometric decay for banded Neumann inverses on the ring and
  row and column bounds uniform in the ring length.

- [GinibreRingResidualTransfers.lean](NHBandPoisson/GinibreRingResidualTransfers.lean)
  combines the chart transfers with the actual ring residual and
  checks the Frobenius, trace and rank estimates at the microscopic scale.
- [GinibreTriangularGradeZero.lean](NHBandPoisson/GinibreTriangularGradeZero.lean)
  gives the normalized near-flat Gaussian sandwich for the grade-zero
  triangular integral, including the mixed source cost.
- [GinibreSchurFrameMixedGauge.lean](NHBandPoisson/GinibreSchurFrameMixedGauge.lean)
  bounds the ordered scalar cross term by the square root of the
  Schur cost times the square root of the local fourth-power sum
  under the specified gauge and ellipticity hypotheses.
- [GinibreCompressionReindex.lean](NHBandPoisson/GinibreCompressionReindex.lean)
  carries the normal-frame determinant bound to the original
  site-edge indexing, preserving the ambient norms and inverse.
- [GinibreRankOneHeatBridge.lean](NHBandPoisson/GinibreRankOneHeatBridge.lean)
  constructs the normalized bridge on the rank-one unitary group and
  proves the kernel convolution, identity maximum and local Gaussian
  comparison against probability Haar measure.

- [GinibreRingResidualCircle.lean](NHBandPoisson/GinibreRingResidualCircle.lean)
  gives the determinant bound for the actual ring residual under the
  stated localized ambient inverse hypotheses.
- [GinibreCayleyHaarConstant.lean](NHBandPoisson/GinibreCayleyHaarConstant.lean)
  computes the Cayley mass by the last-column Schur complement and the
  real and complex radial integrals. In Frobenius coordinates the Haar
  density at the identity is the flat compact saddle constant.
- [GinibreUnitaryWrapSinc.lean](NHBandPoisson/GinibreUnitaryWrapSinc.lean)
  proves continuity and the quadratic local logarithmic bound for the
  positive-root sinc factor.
- [GinibreRankOneHeatMoments.lean](NHBandPoisson/GinibreRankOneHeatMoments.lean)
  proves the two-sided heat peak and Gaussian-scale angular moments,
  with one-step domination for the actual rank-one bridge.
- [GinibreUnitarySpectralDerivative.lean](NHBandPoisson/GinibreUnitarySpectralDerivative.lean)
  differentiates the eigenangle and conjugation coordinates. The real
  tangent determinant is the squared circular Vandermonde.
- [GinibreWeylAlternantNorm.lean](NHBandPoisson/GinibreWeylAlternantNorm.lean)
  gives the exact factorial norm of the Fourier alternant and the
  normalization of the squared circular Vandermonde against product Haar.
- [GinibreSchurFrameChartCost.lean](NHBandPoisson/GinibreSchurFrameChartCost.lean)
  establishes the scalar-source separation estimate on the actual
  closed Cholesky frame in terms of the fourth powers of its increments.
- [GinibreUnitaryRegularHaar.lean](NHBandPoisson/GinibreUnitaryRegularHaar.lean)
  proves that simple spectra have full unitary Haar measure. On this
  set, changing the ordered eigenbasis permutes the eigenvalues and
  changes the phases of the corresponding columns.
- [GinibreTwistedCircleHeat.lean](NHBandPoisson/GinibreTwistedCircleHeat.lean)
  gives the circle heat composition and Fourier multipliers under a
  real frequency shift. The underlying alternating heat determinant
  composes exactly and diagonalizes on the Fourier alternants.
- [GinibreGaussianWeylMeasure.lean](NHBandPoisson/GinibreGaussianWeylMeasure.lean)
  proves the Gaussian Weyl measure identity. Conjugating the normalized
  squared-Vandermonde Gaussian eigenvalue law by independent Haar gives
  the standard Gaussian in Hermitian Frobenius coordinates. The proof
  combines complex HCIZ with the determinant of the Gaussian Fourier moments.
- [GinibreUnitaryWeylIntegration.lean](NHBandPoisson/GinibreUnitaryWeylIntegration.lean)
  proves the full unitary Haar Weyl integration formula through the
  Cayley transformation of Hermitian Lebesgue measure.
- [GinibreWeylRemainderAlternant.lean](NHBandPoisson/GinibreWeylRemainderAlternant.lean)
  computes the alternant quotient as an integer polynomial in the
  characteristic coefficients, with an exact identity at collisions.
- [GinibreWeylCharacterOrthogonality.lean](NHBandPoisson/GinibreWeylCharacterOrthogonality.lean)
  computes the exact Haar inner products of the alternant characters
  by Fourier orthogonality and the unitary Weyl formula.
- [GinibreExteriorUnitaryRepresentation.lean](NHBandPoisson/GinibreExteriorUnitaryRepresentation.lean)
  constructs the continuous unitary exterior powers and identifies their
  traces with the signed characteristic polynomial coefficients.
- [GinibreVirtualUnitaryCharacter.lean](NHBandPoisson/GinibreVirtualUnitaryCharacter.lean)
  expresses the Weyl characters as differences of continuous finite-dimensional
  unitary characters, using exterior powers and determinant powers.
- [GinibreSchurAveraging.lean](NHBandPoisson/GinibreSchurAveraging.lean)
  proves that Haar averaging projects onto the space of intertwiners.
- [GinibreHaarCharacterConvolution.lean](NHBandPoisson/GinibreHaarCharacterConvolution.lean)
  computes the group convolution when cross-intertwiners vanish or
  self-intertwiners are scalar. The irreducible Schur lemma establishes
  the scalar criterion over the complex numbers.
- [GinibreIrreducibleCharacterDecomposition.lean](NHBandPoisson/GinibreIrreducibleCharacterDecomposition.lean)
  splits continuous unitary representations along invariant subspaces
  and their orthogonal complements, and expands virtual characters
  into a finite sum of irreducible characters with integer coefficients.
- [GinibreUnitaryWeylConvolution.lean](NHBandPoisson/GinibreUnitaryWeylConvolution.lean)
  proves the exact convolution of injective Weyl characters on the full
  matrix group with normalized Haar measure. The proof uses their unit
  Haar norms to identify each with a signed irreducible character.
- [GinibreWeylDimension.lean](NHBandPoisson/GinibreWeylDimension.lean)
  evaluates the character at the identity as the Vandermonde of
  the integer frequencies divided by the product of the factorials.
- [GinibreUnitarySpectralHeat.lean](NHBandPoisson/GinibreUnitarySpectralHeat.lean)
  constructs the uniformly absolutely convergent spectral series
  and proves its convolution semigroup law on the full unitary group
  for every positive pair of times.
- [GinibreUnitaryHeatMomentDeterminant.lean](NHBandPoisson/GinibreUnitaryHeatMomentDeterminant.lean)
  multiplies the spectral heat series by the circular Vandermonde and
  rewrites it as a determinant of shifted one-dimensional Fourier
  moments. The proof uses counting-measure Andréief and the unique
  increasing rearrangement of each injective frequency tuple.
- [GinibreUnitarySpectralHeatWrapping.lean](NHBandPoisson/GinibreUnitarySpectralHeatWrapping.lean)
  proves the wrapped Gaussian lattice formula after multiplication
  by the circular Vandermonde, including repeated eigenangles. It
  uses Poisson summation for the shifted Fourier moments and an
  absolutely convergent expansion of the determinant columns.
- [GinibreUnitaryHeatLocal.lean](NHBandPoisson/GinibreUnitaryHeatLocal.lean)
  proves the local angular Gaussian estimate at every rank, with the
  exact Haar prefactor and sinc factor. A Cauchy integral factors the
  Vandermonde from the determinant of the wrapped columns and bounds
  the discarded lifts exponentially, also at repeated eigenangles.

- `ginibreUnitaryHeatReal_nonneg` proves nonnegativity of the all-rank
  spectral heat kernel. The wrapped formula gives an exponentially small
  excess in total variation at short times. Exact convolution and Haar
  mass one then give nonnegativity at every positive time.
- `isProbabilityMeasure_ginibreSpectralHeatBridge` constructs the normalized
  product-closed heat bridge. The diagonal estimate
  `exists_ginibreUnitarySpectralHeatPeak_short_time` and cyclic invariance
  give `exists_ginibreSpectralHeatBridge_window_bound`. The law of a window
  of at most two thirds of the steps is dominated by a fixed multiple of
  the independent heat-step law for sufficiently small total time.

- `exists_ginibreHeatMatrixLog_relative` gives the `O(t + ‖X‖²)`
  logarithmic error relative to the exact Euclidean heat prefactor in
  Hermitian coordinates. Measurable Weyl integration gives exponential
  exit bounds for one step and the whole bridge, and
  `exists_ginibreSpectralHeatStep_clipped_moment_le` gives the
  `t^(j/2)` scaling for each fixed clipped moment.
- `exists_ginibreSpectralHeatBridge_quartic_le` controls the truncated
  quartic and quadratic exponential error by `C L τ`. Its proof
  splits the full bridge into two complementary cyclic windows.

- `exists_ginibreSpectralHeatLog_moments` constructs one measurable odd
  Hermitian log, clipped inside any prescribed small ball. All its fixed
  positive integer moments have Brownian scaling on the same chart.
  `exists_ginibreSpectralHeatBridge_linear_phase_le` gives the `L/W`
  squared variance of the linearized imaginary cubic for the actual heat
  bridge, uniformly on compact bulk intervals.
- `exists_ginibreClosedAngularChangeOfVariables` descends the product-Haar
  angular change of variables to the exact closure fiber for continuous
  tests supported in the chart. The ordered products before and after
  the transfer are conjugate. A central approximate identity preserves
  the equality on passage to the fiber.
- `exists_ginibreHeatPeak_euclidean_relative` and
  `ginibreFilteredAngularGaussianVolume_eq` give the Euclidean endpoint
  correction and the exact angular normalization in terms of the
  pinned Hessian determinant.

- `exists_ginibreCyclicChartInverseMap` constructs the continuous nonlinear
  inverse in a uniform small chart and preserves both geometric memory
  estimates. The summed angular action has the heat quadratic and the
  linearized imaginary cubic with a quartic and quadratic remainder.
- `exists_ginibreSpectralHeatBridge_nonlinear_phase_le` controls the actual
  imaginary action on the clipped chart by `C L/W` in squared `L²`.
  The fourth and eighth step moments bound the squared contribution of
  the nonlinear remainder by `C (L τ)^2`.
- `exp_div_ginibreAngularHeatJacobian_eq` identifies the exact density
  ratio in the local chart. `exists_ginibreAngularHeatRealError_le`
  bounds its real logarithmic correction by `C (L τ + W ∑ E_i² + ∑ E_i)`,
  where `E_i` is the squared chordal distance of the heat increment.

- `exists_ginibreClosedAngularSpectralComparison` identifies the actual
  cutoff angular integral with the positive normalized heat bridge
  multiplied by the exact endpoint prefactor and a complex weight.
  The weight is within `C (L τ + √(L/W))` of one in complex `L¹`,
  and its real part is within `C (L τ + L/W)` of one in `L¹`.
  The real logarithmic correction has the exponential-moment
  estimate for each fixed power. The comparison uses continuous
  complex tests on the closed Haar fiber, and the cutoff removes at
  most `C L τ` of the heat-bridge probability.

- `exists_ginibreClosedAngularNormalization` proves that the unmarked
  cutoff angular mass is real. It is within relative `C L/W` of the
  pinned Gaussian volume. Its ratio to the exact flat compact partition
  has the factor `Δ_q^(-k²/2)` with the same relative error. The proof
  uses entrywise conjugation and includes the correction from precision
  `W-k` to `W`. These estimates apply to the declared continuous
  angular cutoff.

- `exists_ginibreMicroscopicSource_heat_comparison` controls the
  centered marked trace exponent in the original heights reconstructed
  from the nonlinear heat chart. After subtracting the orbital trace at
  the initial height, its squared integral is at most `C L/W`. Each
  fixed exponential moment of the remainder is uniformly bounded
  on the retained chart. The proof uses the exact heat law of ordered
  products of independent steps, the normalized total-energy bound of
  the closed bridge, and mean-square displacement estimates for
  the original angular prefixes.

- `exists_ginibreMarkedAngularHaar_uniform` transports the
  microscopic angular insertion through the closed Haar change of
  variables and identifies its leading orbital integral. The
  retained-chart integral differs from the spectral endpoint factor
  times the Haar orbital integral by a relative-scale absolute error
  bounded by `C (L τ + √(L/W))`. The constants are uniform over
  bounded centers and microscopic offsets. The proof includes the
  exact separation of the first independent Haar height, joint
  integrability, and exponentiation under the complex angular weight.

- `exists_ginibreRingGaugedAugmented_inverse_sums_on_local_chart`
  constructs the local gauged site-edge operator from the relative
  frame matrices, unitary products and radial variables. Its flat
  value is the scalar augmented operator tensored with the identity
  on the internal space. Small local deviations imply a uniform
  inverse bound, geometric entry decay in cyclic distance, and row
  and column sums bounded independently of the ring length.

- `exists_norm_det_ginibreRingAugmentedResidual_circle_le` obtains the
  residual determinant circle bound from the translated radial variables,
  the original angular increments, and the local frame chart. The exact
  unitary gauge preserves the determinant and transfers the inverse and
  the off-diagonal row and column sums to the ungauged site-edge operator.

- `exists_ginibreHeatChart_angular_winding_tail` bounds the mass of
  nonzero angular trace winding by `C_j (L τ)^j` on the reconstructed
  angular chart for every integer `j ≥ 2`. The proof uses the interval
  heat-bridge moments, a dyadic decomposition of ordered products,
  and a bound on both endpoints of the nonlinear gauge. The resulting
  maximum displacement has `L^{2j}` norm at most `C_j √(L τ)`.

- `trace_ginibreFlatInverse_mul_fixed_offsets` reduces the linear
  determinant trace to weighted sums of traces of the internal blocks
  at each cyclic offset. For actual closed triangular frame increments,
  `norm_sum_trace_ginibreFrameClosedTangentField_minus_one_le` bounds
  both summed forward and inverse traces by the squared diagonal
  log coordinates.

- `ginibreLocalSpecialCoefficients_affine` gives the linear terms of
  both local means and all four covariance blocks and bounds their
  operator-norm remainders quadratically. The two adjacent unitary
  factors have opposite linear terms, with trace equal to the
  signed logarithmic angular increment.

- `ginibreRingGaugedAugmented_eq_shiftedFactors` writes the actual
  gauged matrix as nine local tensor contributions at fixed cyclic
  offsets. The trace of each linear tensor contribution against the
  flat inverse is an explicit combination of two summed local traces.
  `exists_ginibrePeriodicLogDetExpansion` bounds the extensive
  log-determinant remainder by the sum of the local quadratic errors.

- The nine determinant terms use the same layout for the actual
  matrix, its flat value, and its linear perturbation. The flat
  angular trace coefficient is real. The closing frame bounds all six
  summed linear frame traces by the squared diagonal log coordinates.
  The angular part of the translated radial trace telescopes, leaving
  the centered radial trace and an error bounded by the sum of
  squared angular sizes and the ring length times the microscopic offset.

- `exists_ginibreRingScalarDeterminant_phase_error` proves the
  extensive determinant expansion on the translated radial chart
  with a real centered Wishart term, a purely imaginary angular
  term, and a quadratic error uniform in the ring length. The
  determinant moment bound uses the moments of the radial term and
  the error, together with the mass of the nonzero winding event.
  The fixed-rank Jacobi determinant is stable under changes of its
  ambient inverse and its normal columns. Normalizing those
  columns divides the raw Jacobi determinant by their Gram determinant.

- `exists_ginibreRingScalarSpecial_normalized_factorization`
  gives the exact split of the scalar special determinant into its
  Jacobian, extensive, and finite-rank Jacobi factors. Their flat
  product is `Δ_q^(k²)`. The flat Jacobi determinant is independent
  of the constant unitary height. On a height tube, the Jacobian
  and Jacobi ratios have deterministic stability bounds, with
  constants independent of the ring length. A Hölder estimate
  combines moment errors of the three factors.

- The actual anchored positive frame is normalized by the positive
  square root of its mean mass. It preserves the relative increments
  of the closed chart. The spatial-flavor Jacobian differs from one
  by order `sqrt(L/W)` in each fixed moment norm of the retained
  positive-frame law. The physical Jacobi ratio has a uniform bound
  throughout the inverse chart, with its error controlled by the
  frame height, angular height, and ambient operator difference.
  The same local radii as in the determinant expansion control that
  operator difference and the translated radial shift.

- On the actual closed chart, the frame energy bounds the local
  relative increments and all six summed frame traces. The local
  radii are bounded by the frame, angular, and Wishart energies.
  The retained positive-frame energy has fixed moments of order
  `L/W` in norm and bounded exponential moments. A single small
  chart radius gives the inverse, the extensive determinant with
  its remainder, and the three-factor scalar determinant formula.

- The nonlinear angular energy is dominated by the heat-bridge
  energy. The Wishart energy in the operator norm has the same
  fixed-power and exponential bounds as the clipped entrywise
  energy. After reweighting by the absolute angular likelihood,
  the joint energy has fixed moments of order `L/W` in norm.
  The Jacobian, frame height, radial trace, and winding-event
  bounds transfer to that weighted product. A scalar-product
  moment theorem uses these bounds without selecting a measurable
  compression basis.

- The retained product law satisfies the scalar determinant bound in
  every fixed even moment. The angular path, likelihood, and cutoff
  are the same ones in the exact closed-chart transport. The
  normalized positive cone law is the image of the normalized true
  tangent law under the closed frame readout.

- The original conditional determinant splits into the scalar
  regression and the microscopic residual after flavor compression.
  The ring scalar regression factors through cyclic differences.
  Each conditioned covariance factors through its two selected edges,
  and the cut-cycle inverse recovers the field modulo the amplitude
  frame. After triangular integration, a field-dependent circle
  bound controls the positive degrees at order square root of `L/W`.

- The cyclic edge coefficients assemble into the original conditional
  determinant. The cone chart supplies its physical site Grams, and
  sitewise unitary alignment preserves the conditional determinant.
  The scalar grade equals the normalized determinant times the
  Fourier factor. The residual polynomial has the original conditional
  factor at one and the scalar grade at zero. Its exact augmented
  minor representation supplies a circle bound uniform in the ring
  length.

- The geometric squared radius gives the exact Schur source
  determinant and stays within the squared-modulus range of the
  microscopic offsets. Integrating the absolute radial and angular failures
  over the upper Schur entries leaves the explicit frame-action
  weight, the aligned Wishart factor, and the Gaussian angular scale.

`RingGinibreMicroscopicLimit` proves the correlation estimate of Theorem
1.5 for the Gaussian block band ensemble, with the squared Vandermonde
factor and the divided estimate at coincident targets. It also proves
vague convergence to the infinite Ginibre process and uniform total
variation convergence on bounded Borel windows under the wide-band
scaling. `RingGinibreDividedContinuity` proves continuity of the divided
band density at all configurations for sufficiently large width.
The rank-one block-mass mark has its fixed-order moments at the
wide-band scale on the decoded retained reference, with the true scalar
Schur determinant and the absolute angular likelihood. The positive
one-point denominator is controlled uniformly.
`GinibreNearestQUE` and `GinibreQUEVectorReadout` complete Corollary 1.6
for the marked Palm law, nearest fixed eigenlines and polynomial test
families, simultaneously for all unit left and right eigenvectors.

### Critical crossover in Part IV

The v48 manuscript adds Definition 1.7 and Theorem 1.8. The exact finite
Schur flag coarea formula and microscopic density already apply at a
fixed positive width ratio. The new crossover modules check the scalar
radial moment formulas (16.1), the reduction from factorial density
convergence and an exponential count moment to window total variation
in Lemma 17.3, and the pathwise determinant and source exponent. At rank
one the path equation with a scalar source has the identity solution
and the source exponent vanishes. For continuous positive frame paths
the normalized mass is the identity, and the path equation has a unique
solution on the interval. The signed winding series is a half-period
shift of the circle heat kernel. Tilting the Brownian bridge by an
increment translates the continuous path by the covariance difference.
The circular-law companion proves the rank-one Palm profile limit
from the finite ensemble in Theorem 16.1. The exact quadratic positive
frame has a rank-by-rank integral formula with its Gaussian shear
return factor, finite normalizing mass on bounded crossover windows,
and the rank-one Brownian bridge limit. The higher-rank recursion gives
a weighted pinned path law of mass one at every rank. Its heat-bridge
identification gives the finite-dimensional radial laws. The critical
correlation hierarchy and the two endpoint processes remain in progress.

The centered scalar positive frame law converges to the bridge at the
effective crossover time. The rank-two Weyl sum has the parity form
(15.3) with the manuscript's Haar constant. The causal determinant
proof includes finite singular borders, the continuum ODE response
and its two normal factors, and the squared norm estimate for the
strictly causal step approximation. Proposition 19.1's scalar source
cancels away from at most four cuts per site.
[CrossoverSourceJointPathLimit.lean](NHBandPoisson/CrossoverSourceJointPathLimit.lean)
proves joint convergence of the finite microscopic angular and Schur
source weights on regular paths at every fixed rank.
[CrossoverArcResidualDeterminant.lean](NHBandPoisson/CrossoverArcResidualDeterminant.lean)
controls the regularized residual determinant under spatial scalar
source shifts. [CrossoverArcRestrictionSmooth.lean](NHBandPoisson/CrossoverArcRestrictionSmooth.lean)
proves the Cauchy–Pompeiu comparison for smooth compactly supported
traces with logarithmic interior and inverse-radius cutoff costs.
[CrossoverArcRestrictionExpectedTrace.lean](NHBandPoisson/CrossoverArcRestrictionExpectedTrace.lean)
extends the estimate across finitely many singularities for traces
with integrable weighted derivatives, using expectations of the
interior and collar terms.
[CrossoverArcRestrictionExceptionalParameters.lean](NHBandPoisson/CrossoverArcRestrictionExceptionalParameters.lean)
proves the finite exceptional set for the actual Gaussian pencil.
[CrossoverArcRestrictionVelocity.lean](NHBandPoisson/CrossoverArcRestrictionVelocity.lean)
identifies the two root velocities by cofactor ratios.
[CrossoverSourceGaussianArcLimit.lean](NHBandPoisson/CrossoverSourceGaussianArcLimit.lean)
proves the subarc convergence in probability of the centered Gaussian
quadratic terms used in the nonzero-center source expansion.
[CrossoverRankOneCenteredCofactor.lean](NHBandPoisson/CrossoverRankOneCenteredCofactor.lean)
proves the positive omitted-row cofactor formula for the actual
conditional Gaussian matrix with a zero spectral pin.
[CrossoverRankOnePalmDriftLocalization.lean](NHBandPoisson/CrossoverRankOnePalmDriftLocalization.lean)
identifies the exact triangular drift after reanchoring at the first
mark and bounds its decay in circular distance.
[CrossoverArcRestrictionCanonicalTrace.lean](NHBandPoisson/CrossoverArcRestrictionCanonicalTrace.lean)
constructs the weighted trace from the polynomial and proves its local
smoothness at simple full-degree fibers.
The shifted angular and positive source weights now have their
corresponding path limits under the quadratic averaging hypotheses.
[CrossoverConeWeylIdentityEntrance.lean](NHBandPoisson/CrossoverConeWeylIdentityEntrance.lean)
proves the normalized analytic entrance law, and
[CrossoverConeWeylAnalyticGenerator.lean](NHBandPoisson/CrossoverConeWeylAnalyticGenerator.lean)
identifies the analytic chamber generator on smooth symmetric compact
tests.
[CrossoverRankOneCofactorLaw.lean](NHBandPoisson/CrossoverRankOneCofactorLaw.lean)
normalizes the joint Haar-flag and omitted-row law by the ordinary pin
intensity, with the same flag marginal as the ordinary rank-one Palm law.
[CrossoverBrownianBridgeReanchor.lean](NHBandPoisson/CrossoverBrownianBridgeReanchor.lean)
proves continuous bridge rotation invariance after subtracting the value
at the new anchor.
[CrossoverBridgeExcursionTail.lean](NHBandPoisson/CrossoverBridgeExcursionTail.lean)
gives Gaussian tails for short bridge excursions, and
[CrossoverRankOnePalmTailIntegral.lean](NHBandPoisson/CrossoverRankOnePalmTailIntegral.lean)
bounds the normalized profile tail on paths obeying the spatial barrier.
[CrossoverArcRestrictionCompactTrace.lean](NHBandPoisson/CrossoverArcRestrictionCompactTrace.lean)
proves local smoothness through degree drop for compactly supported
tests. [CrossoverArcBranchIntegrability.lean](NHBandPoisson/CrossoverArcBranchIntegrability.lean)
reduces weighted derivative integrability to local power bounds.
[CrossoverConeWeylGeneratorComparison.lean](NHBandPoisson/CrossoverConeWeylGeneratorComparison.lean)
compares the actual and analytic chamber kernels to first order
at the same starting spectrum.
[CrossoverAnchoredPalmTail.lean](NHBandPoisson/CrossoverAnchoredPalmTail.lean)
gives an exponential bound on the expected normalized Palm mass away
from its first mark when the second mark is in the middle half of
the circle.
[CrossoverArcShortArcSeries.lean](NHBandPoisson/CrossoverArcShortArcSeries.lean)
bounds the short-arc second-moment series from the beta simplex
coefficients. [CrossoverArcCircleHeatTail.lean](NHBandPoisson/CrossoverArcCircleHeatTail.lean)
bounds the circle heat kernel away from the peak.
[CrossoverConeWeylIdentityReconstruction.lean](NHBandPoisson/CrossoverConeWeylIdentityReconstruction.lean)
reconstructs the actual identity law given chamber agreement and
unitary invariance, and gives the corresponding bridge normalization.
[CrossoverCirclePalmSeparation.lean](NHBandPoisson/CrossoverCirclePalmSeparation.lean)
integrates the exponential separation estimate over the exact winding
mark law. [CrossoverCirclePalmProfileMass.lean](NHBandPoisson/CrossoverCirclePalmProfileMass.lean)
identifies the tail with mass of the continuum Palm profile.
[CrossoverPalmRelativeMarkLaw.lean](NHBandPoisson/CrossoverPalmRelativeMarkLaw.lean)
proves independence of the uniform first winding mark and the displacement
to the second winding mark.
[CrossoverArcShortArcJensen.lean](NHBandPoisson/CrossoverArcShortArcJensen.lean)
proves the Jensen count bound from the continuum companion's normalized
second moment, and
[CrossoverArcWindowPairCount.lean](NHBandPoisson/CrossoverArcWindowPairCount.lean)
reduces the finite factorial arc count to companion counts.
[CrossoverConeIsotropicGaussianStep.lean](NHBandPoisson/CrossoverConeIsotropicGaussianStep.lean)
constructs an explicit positive Gaussian step with isotropic Gram laws
for all finite triangular products.
[CrossoverContinuumPalmConditionalTail.lean](NHBandPoisson/CrossoverContinuumPalmConditionalTail.lean)
proves the exponential displacement estimate conditional on any
measurable sampled-location set.
[CrossoverContinuumPalmCofactorLocalization.lean](NHBandPoisson/CrossoverContinuumPalmCofactorLocalization.lean)
gives the corresponding bound on the product of conditional cofactor
second moments for separated supports.
[CrossoverRankOneVelocityCofactor.lean](NHBandPoisson/CrossoverRankOneVelocityCofactor.lean)
bounds the finite zero-pinned velocity product by its positive cofactor
law. [CrossoverArcGaussianCampbell.lean](NHBandPoisson/CrossoverArcGaussianCampbell.lean)
gives the Gaussian Campbell integral at a fixed centered matrix.

[CrossoverContinuumPalmRimMass.lean](NHBandPoisson/CrossoverContinuumPalmRimMass.lean)
bounds the continuum Palm mass near the rims of trimmed arcs by their total
rim length plus a constant times the inverse crossover parameter.
[CrossoverRankOneCofactorLocation.lean](NHBandPoisson/CrossoverRankOneCofactorLocation.lean)
includes the finite location mark in the centered cofactor law and bounds
the square-integrated marked velocity.
[CrossoverRankOneMarkedWindingIntegral.lean](NHBandPoisson/CrossoverRankOneMarkedWindingIntegral.lean)
retains both location marks in the continuum tilted winding identity.
[CrossoverRankOneAffineCofactorMoment.lean](NHBandPoisson/CrossoverRankOneAffineCofactorMoment.lean)
gives the exact mixed determinant of the finite regressed pencil at two
scalar spectral shifts, including their row means and shared covariance.
[CrossoverRankOneSpatialRegression.lean](NHBandPoisson/CrossoverRankOneSpatialRegression.lean)
checks the actual regression equations for arbitrary row-dependent pins.
[CrossoverRankOneSpatialCofactorMoment.lean](NHBandPoisson/CrossoverRankOneSpatialCofactorMoment.lean)
computes the finite mixed determinant for row-dependent pins and two spatial
pencils. [SchurFlagRingSpatialConstraintDensity.lean](NHBandPoisson/SchurFlagRingSpatialConstraintDensity.lean)
groups the exact Gaussian pin density by physical block for every fixed rank.
[CrossoverArcWeightedSourceComparison.lean](NHBandPoisson/CrossoverArcWeightedSourceComparison.lean)
combines the regularized determinant and ordinary multiplier errors on the
compact chart. [CrossoverArcOccupationTail.lean](NHBandPoisson/CrossoverArcOccupationTail.lean)
bounds the rank-one ordinary expansion by factorial coefficients and gives
an exponential bound of order $\exp(-c W\log W)$ for high site occupation
at the microscopic source scale.
[CrossoverArcCompactResidualBound.lean](NHBandPoisson/CrossoverArcCompactResidualBound.lean)
derives the spatial perturbation bound directly from the compact norm
bounds. [CrossoverRankOneSpatialShift.lean](NHBandPoisson/CrossoverRankOneSpatialShift.lean)
expresses the finite spatial regression as an exact shift of the independent
row coordinates. [CrossoverRankOneSpatialLikelihood.lean](NHBandPoisson/CrossoverRankOneSpatialLikelihood.lean)
gives their Gaussian likelihood ratio, and
[CircularGaussianProjectedShift.lean](NHBandPoisson/CircularGaussianProjectedShift.lean)
identifies its balance with the Gaussian constraint density on a fibre.
[CrossoverRankOneProjectedSpatialLikelihood.lean](NHBandPoisson/CrossoverRankOneProjectedSpatialLikelihood.lean)
expresses the shifted finite regression directly by reweighting its
centered projected rows.

[CrossoverArcShiftPalmMeasure.lean](NHBandPoisson/CrossoverArcShiftPalmMeasure.lean)
gives the finite Borel Campbell formula by Gaussian diagonal shifts.
[CrossoverArcShiftPalmIntensity.lean](NHBandPoisson/CrossoverArcShiftPalmIntensity.lean)
proves positive finite Palm mass. [CrossoverArcActualJensen.lean](NHBandPoisson/CrossoverArcActualJensen.lean)
uses the actual companion circle moment to bound its disk count, and
[CrossoverArcWindowShortArcBound.lean](NHBandPoisson/CrossoverArcWindowShortArcBound.lean)
assembles the finite factorial bound from a pointwise intensity majorant and a
conditional circle mean-square bound.
[CrossoverArcShortArcSinh.lean](NHBandPoisson/CrossoverArcShortArcSinh.lean)
gives the normalized hyperbolic sine majorant and its linear-radius
logarithmic bound. [CrossoverArcRestrictionRamification.lean](NHBandPoisson/CrossoverArcRestrictionRamification.lean)
constructs a local analytic power coordinate at a ramified root where the
parameter derivative of the pencil determinant is nonzero.
[CrossoverArcCauchyL2Removability.lean](NHBandPoisson/CrossoverArcCauchyL2Removability.lean)
passes the Cauchy–Pompeiu identity across finitely many exceptional parameters
for square-integrable traces with the weighted Wirtinger derivatives integrable.
[CrossoverArcRestrictionTracePalmCriterion.lean](NHBandPoisson/CrossoverArcRestrictionTracePalmCriterion.lean)
reduces the actual finite trace comparison to two integrated root velocity
moments. [CrossoverArcRestrictionDiagonalCofactor.lean](NHBandPoisson/CrossoverArcRestrictionDiagonalCofactor.lean)
identifies the three determinant derivatives by their diagonal cofactors.
[CrossoverArcAlternatingWindingKernel.lean](NHBandPoisson/CrossoverArcAlternatingWindingKernel.lean)
integrates arbitrary balanced continuum bridge words and identifies the
signed winding series with the circle heat kernel. For disjoint increments,
the variance is bounded by a quarter of the bridge time, uniformly in the
word length.
[CrossoverArcRestrictionFiniteMoments.lean](NHBandPoisson/CrossoverArcRestrictionFiniteMoments.lean)
checks the actual finite-matrix Cauchy–Pompeiu comparison for the cutoff trace
using diagonal Gaussian integration. The diagonal charts give uniform
finite velocity moments on the interpolation disk.
[CrossoverRankOneSpatialStaircaseMinor.lean](NHBandPoisson/CrossoverRankOneSpatialStaircaseMinor.lean)
extends the causal minor and polynomial coefficient bounds to spatial
multipliers. [CrossoverRankOneMixedPhysicalBorder.lean](NHBandPoisson/CrossoverRankOneMixedPhysicalBorder.lean)
identifies the exact spatial determinant and its normal-projection
correction. [CrossoverRankOneCenteredStaircaseMinor.lean](NHBandPoisson/CrossoverRankOneCenteredStaircaseMinor.lean)
bounds the corrected staircase minors by expanding the single row
replacement from the normal projection.
[CrossoverRankOneCenteredStaircasePhysical.lean](NHBandPoisson/CrossoverRankOneCenteredStaircasePhysical.lean)
identifies that correction in the physical chart as the normalized
mass average.
[CrossoverRankOnePhysicalSpatialBorder.lean](NHBandPoisson/CrossoverRankOnePhysicalSpatialBorder.lean)
checks the localized output border and its norm factor with the original
input-gradient Jacobian. It identifies the surviving spatial staircase
source. [CrossoverRankOneBorderedSpatialCancellation.lean](NHBandPoisson/CrossoverRankOneBorderedSpatialCancellation.lean)
shows that a matched site normal removes the projection correction in
every polynomial coefficient.
[CrossoverArcCausalTraceFormula.lean](NHBandPoisson/CrossoverArcCausalTraceFormula.lean)
evaluates the rank-one causal response from the transfer trace and
checks that the transfer determinant is one. [CrossoverArcCausalTracePiecewise.lean](NHBandPoisson/CrossoverArcCausalTracePiecewise.lean)
extends the identity across a countable set of coefficient discontinuities.
[CrossoverArcVolterraWord.lean](NHBandPoisson/CrossoverArcVolterraWord.lean)
proves convergence for bounded, locally interval-integrable coefficients
with a factorial remainder. [CrossoverArcAlternatingTraceSeries.lean](NHBandPoisson/CrossoverArcAlternatingTraceSeries.lean)
expresses the causal response as a convergent series of weighted scalar
alternating integrals across the same discontinuities.
[CrossoverArcOrderedAlternatingProduct.lean](NHBandPoisson/CrossoverArcOrderedAlternatingProduct.lean)
identifies each iterated alternating integral with its product on the
chronological simplex. [CrossoverArcCyclicConfigurationCoefficient.lean](NHBandPoisson/CrossoverArcCyclicConfigurationCoefficient.lean)
integrates the free exterior insertion and the two families of interior
gaps, giving the heat-kernel simplex coefficient in every degree.
[CrossoverArcShortArcBridgeCoefficient.lean](NHBandPoisson/CrossoverArcShortArcBridgeCoefficient.lean)
joins the two chronological orders and identifies their signed winding
average with the short-arc coefficient at every degree, including the
constant term.
[CrossoverArcRankOneCausalMoment.lean](NHBandPoisson/CrossoverArcRankOneCausalMoment.lean)
constructs the causal transfer for the discontinuous interval source
and proves that its full gauged bridge average equals the short-arc series
at every complex source. The same equality gives the exponential
short-arc moment bound.
[CrossoverArcSpatialStepKernel.lean](NHBandPoisson/CrossoverArcSpatialStepKernel.lean)
proves squared-error convergence for the strictly causal mesh with a
sharp spatial multiplier.
[CrossoverArcBipartiteMeshReadout.lean](NHBandPoisson/CrossoverArcBipartiteMeshReadout.lean)
proves sampled transfer determinant convergence across the spatial jumps
from the discrete trace balance and Volterra quadrature.
[CrossoverArcCausalGridBorder.lean](NHBandPoisson/CrossoverArcCausalGridBorder.lean)
identifies the ideal finite causal block determinant with the sampled transfer
response. [CrossoverArcBridgeMeshBorderLimit.lean](NHBandPoisson/CrossoverArcBridgeMeshBorderLimit.lean)
proves its pointwise convergence on the actual bridge paths.
[CrossoverArcBridgeMeshTraceL2.lean](NHBandPoisson/CrossoverArcBridgeMeshTraceL2.lean)
proves a uniform second-moment bound on the sampled transfer trace
by evaluating the Gaussian moment of each selected word.
[CrossoverArcBridgeMeshBorderL2.lean](NHBandPoisson/CrossoverArcBridgeMeshBorderL2.lean)
passes that bound to the ideal mesh determinant using the exact
deterministic transfer determinant. The uncoupled determinant also
has pointwise convergence by the left endpoint rule in
[CrossoverArcBridgeMeshBorderZero.lean](NHBandPoisson/CrossoverArcBridgeMeshBorderZero.lean).
[CrossoverArcBridgeMeshMoment.lean](NHBandPoisson/CrossoverArcBridgeMeshMoment.lean)
passes the ideal mesh determinant limit through the bridge expectation
and the signed winding sum for every source, including zero. The result
is the paper's short-arc second moment.
[CrossoverArcBipartiteMovingMesh.lean](NHBandPoisson/CrossoverArcBipartiteMovingMesh.lean)
also permits the mesh coefficients to change while the site spacing
tends to zero.
[CrossoverArcScalarReferenceMeshTests.lean](NHBandPoisson/CrossoverArcScalarReferenceMeshTests.lean)
passes bounded determinant tests through the actual scalar reference
mass and angular path limits and the signed winding sum.
[CrossoverArcReferenceFloorRemoval.lean](NHBandPoisson/CrossoverArcReferenceFloorRemoval.lean)
removes the lower mass floor in the limiting bridge integral. The
normalization of the mass profile cancels exactly by an inverse
rescaling of the two fields.
[CrossoverArcBridgeResponseLp.lean](NHBandPoisson/CrossoverArcBridgeResponseLp.lean)
gives uniform bounds at every positive integer moment for the mesh
and the continuum response under the Gaussian bridge law.
[CrossoverArcSpatialRingMoment.lean](NHBandPoisson/CrossoverArcSpatialRingMoment.lean)
expresses the actual weighted Schur squared moment as the scalar
Wishart and Haar ring integral after a common block rotation.
[CrossoverArcAmplitudeMeanNorm.lean](NHBandPoisson/CrossoverArcAmplitudeMeanNorm.lean)
bounds the squared norm of the remaining compressed base potential by
a constant times the reciprocal block width.
[CrossoverArcPhysicalAmbientBorder.lean](NHBandPoisson/CrossoverArcPhysicalAmbientBorder.lean)
identifies the determinant with the exact weighted spatial border in
the physical coordinates of the gradient.
[CrossoverArcPhysicalCompanionDensity.lean](NHBandPoisson/CrossoverArcPhysicalCompanionDensity.lean)
gives the exact finite tilted companion density in these coordinates.
[CrossoverArcPhysicalRegularGauge.lean](NHBandPoisson/CrossoverArcPhysicalRegularGauge.lean)
puts the determinant into the canonical centered regular chart.
[CrossoverArcIdealPhysicalEuler.lean](NHBandPoisson/CrossoverArcIdealPhysicalEuler.lean)
identifies the forward ideal physical border with the weighted Euler
readout and accounts for the reciprocal gradient Jacobian exactly.
[CrossoverArcCanonicalDeterminantComparison.lean](NHBandPoisson/CrossoverArcCanonicalDeterminantComparison.lean)
bounds the error between the centered physical determinant and this
ideal forward border in terms of the source and normal errors.
[CrossoverArcCenterIdealLimit.lean](NHBandPoisson/CrossoverArcCenterIdealLimit.lean)
proves the bounded-test limit of the ideal physical determinant at
the origin under the exact scalar reference laws. The finite log
profile needs no mass floor because its normalization cancels.
[CrossoverArcPhysicalWidthRate.lean](NHBandPoisson/CrossoverArcPhysicalWidthRate.lean)
bounds the centered physical determinant error by a constant times
the maximum chart increment plus the inverse square root of the width.
[CrossoverArcReferenceChartTightness.lean](NHBandPoisson/CrossoverArcReferenceChartTightness.lean)
gives bounded log-height and small-increment charts with arbitrarily
small complement probabilities under weakly convergent path laws.
[CrossoverArcPhysicalRadialMean.lean](NHBandPoisson/CrossoverArcPhysicalRadialMean.lean)
integrates the actual centered radial determinant exactly by its
sitewise first/zeroth moment ratios.
[CrossoverArcPhysicalWindingIntegral.lean](NHBandPoisson/CrossoverArcPhysicalWindingIntegral.lean)
expresses the actual finite companion density as an exact signed
winding integral after the angular phase and radial integrations.
[CrossoverArcCenterCanonicalWindingLimit.lean](NHBandPoisson/CrossoverArcCenterCanonicalWindingLimit.lean)
passes the centered canonical determinant comparison through the scalar
reference integration and the signed winding sum at fixed clipping.
[CrossoverArcDeterminantClipLimit.lean](NHBandPoisson/CrossoverArcDeterminantClipLimit.lean)
removes determinant clipping from the limiting bridge and winding
expectation and recovers the short-arc series.
[CrossoverSourcePositiveDefectActualAction.lean](NHBandPoisson/CrossoverSourcePositiveDefectActualAction.lean)
proves the deterministic tapered action bound for the translated positive
source, with a strict defect contribution and an explicit volume correction.
[CrossoverSourcePositiveDefectRetainedQuartic.lean](NHBandPoisson/CrossoverSourcePositiveDefectRetainedQuartic.lean)
bounds the retained Gaussian integral with the linear Haar term and
the translated quartic contribution.
[CrossoverSourcePositiveTrueShiftedNormalization.lean](NHBandPoisson/CrossoverSourcePositiveTrueShiftedNormalization.lean)
removes the positive source chart restriction, identifies the positive
normalizer limit, and gives its normalized bounded continuous tests.
[CrossoverSourceCompactShiftedTests.lean](NHBandPoisson/CrossoverSourceCompactShiftedTests.lean)
identifies the orbital source mark against bounded continuous path tests
with the full compact pressure on the regular chart.
[CrossoverSourceJointShiftedBridge.lean](NHBandPoisson/CrossoverSourceJointShiftedBridge.lean)
passes both exact shifted factors to their joint path tests, with
the uncut positive law, the retained compact chart, and both pressure
and orbital source factors.
[CrossoverSourceJointCausalDeterminant.lean](NHBandPoisson/CrossoverSourceJointCausalDeterminant.lean)
passes bounded tests of the varying ideal causal determinant through
that joint shifted source law on the retained compact chart.
[CrossoverSourceRankOneIdealArcTests.lean](NHBandPoisson/CrossoverSourceRankOneIdealArcTests.lean)
specializes the joint theorem to the explicit ideal physical arc
determinant, including the decoded compact angles and grid fields.
[CrossoverArcBridgeAlternatingCoefficient.lean](NHBandPoisson/CrossoverArcBridgeAlternatingCoefficient.lean)
proves the Gaussian and signed winding average of each actual bridge
word equals its marked chronological heat integral.
[CrossoverArcOrderedWindingAbsoluteSeries.lean](NHBandPoisson/CrossoverArcOrderedWindingAbsoluteSeries.lean)
proves joint absolute summability in winding and degree on every compact
source disk.
[CrossoverArcRestrictionTraceComparison.lean](NHBandPoisson/CrossoverArcRestrictionTraceComparison.lean)
turns the sharp velocity and absolute trace expectations into the
quantitative Cauchy–Pompeiu comparison. [CrossoverArcOrdinaryPinRegularity.lean](NHBandPoisson/CrossoverArcOrdinaryPinRegularity.lean)
proves that a root of the interpolated pencil is also an ordinary simple
pin almost surely at fixed interpolation parameters.
[CrossoverArcOrdinarySchurPalm.lean](NHBandPoisson/CrossoverArcOrdinarySchurPalm.lean)
passes ordinary root marks to the rank-one Schur Palm law.
[CrossoverArcOrdinaryPalmMoments.lean](NHBandPoisson/CrossoverArcOrdinaryPalmMoments.lean)
identifies the first absolute velocity moment and bounds the mixed moment
by ordinary pin cofactor integrals.
[CrossoverArcOrdinarySchurFrame.lean](NHBandPoisson/CrossoverArcOrdinarySchurFrame.lean)
identifies the ordinary velocity with the affine bordered determinant
ratio at every regular pin. [CrossoverArcNoncentralRowLikelihood.lean](NHBandPoisson/CrossoverArcNoncentralRowLikelihood.lean)
splits the noncentral row likelihood into the shifted density of the
constraint and the Gaussian likelihood in its kernel.
[CrossoverArcRestrictionSpatialMoments.lean](NHBandPoisson/CrossoverArcRestrictionSpatialMoments.lean)
bounds the actual absolute first and mixed restriction moments by spatial
Schur bordered determinant products with the physical diagonal profiles.
[CrossoverArcCompanionSpatial.lean](NHBandPoisson/CrossoverArcCompanionSpatial.lean)
identifies the finite gauged companion moment with its spatial Schur
squared border integral and gives an upper bound by dropping the derivative guards.
[CrossoverArcDensityJensen.lean](NHBandPoisson/CrossoverArcDensityJensen.lean)
uses a circle envelope for the explicit spatial density to bound the
actual finite root-window factorial count. [CrossoverArcCompanionDualDensity.lean](NHBandPoisson/CrossoverArcCompanionDualDensity.lean)
evaluates that density by spatial mixed Gaussian duality.

[CrossoverConeCholeskyQuadraticExpansion.lean](NHBandPoisson/CrossoverConeCholeskyQuadraticExpansion.lean)
proves the local all-rank expansion through the quadratic term with a cubic
remainder. [CrossoverConeIsotropicGaussianDiagonalDrift.lean](NHBandPoisson/CrossoverConeIsotropicGaussianDiagonalDrift.lean)
computes the Gaussian quadratic diagonal mean and its matching Cholesky
drift. [CrossoverSourceCompactGridTraceZero.lean](NHBandPoisson/CrossoverSourceCompactGridTraceZero.lean)
controls the centered compact angular term with tight random conjugators
invertible on the grid. [CrossoverSourceCompactWeightedEvents.lean](NHBandPoisson/CrossoverSourceCompactWeightedEvents.lean)
transfers convergence of events through the compact chart weight.
[CrossoverSourceCompactFilterTail.lean](NHBandPoisson/CrossoverSourceCompactFilterTail.lean)
bounds the inverse-filter tail of the actual compact angular quadratic by a
geometric rate in the number of retained lags.
[CrossoverSourceCompactFilteredTraceZero.lean](NHBandPoisson/CrossoverSourceCompactFilteredTraceZero.lean)
gives the centered forward-block limit for the truncated filter, including
the terminal conjugation. [CrossoverConeMatrixMeanSquareProduct.lean](NHBandPoisson/CrossoverConeMatrixMeanSquareProduct.lean)
bounds the whole product in squared Frobenius distance from coupled
one-step displacement and error moments.
[CrossoverConeActualEndpointTangentTV.lean](NHBandPoisson/CrossoverConeActualEndpointTangentTV.lean)
identifies the actual normalized Gaussian tangent in total variation at every
rank. [CrossoverConeMaximalMeasureCoupling.lean](NHBandPoisson/CrossoverConeMaximalMeasureCoupling.lean)
constructs a common probability law agreeing outside an event bounded by
the total variation distance. [CrossoverConeActualUnitaryInvariance.lean](NHBandPoisson/CrossoverConeActualUnitaryInvariance.lean)
proves finite-time unitary invariance of the actual cone terminal matrix
at every rank using the product coupling with the isotropic Gaussian mesh.
[CrossoverConeActualChamberSemigroup.lean](NHBandPoisson/CrossoverConeActualChamberSemigroup.lean)
proves the Markov composition law for the actual strict chamber.
[CrossoverConeSphericalDeterminant.lean](NHBandPoisson/CrossoverConeSphericalDeterminant.lean)
gives the positive-power interlacing determinant recursion.
[CrossoverConeActualPrincipalPower.lean](NHBandPoisson/CrossoverConeActualPrincipalPower.lean)
identifies the joint Gaussian law of the actual principal log-diagonal
increments. [CrossoverConeSphericalHCIZ.lean](NHBandPoisson/CrossoverConeSphericalHCIZ.lean)
identifies the Weyl-centered power average with the real HCIZ formula.
[CrossoverSourcePositivePathAverage.lean](NHBandPoisson/CrossoverSourcePositivePathAverage.lean)
proves averaging with the actual positive prefixes and deterministic site
marks under the normalized positive reference.
[CrossoverSourcePositiveAnchoredLimit.lean](NHBandPoisson/CrossoverSourcePositiveAnchoredLimit.lean)
proves convergence in probability of the physical anchored cross quadratic to
its stationary scalar, including the cubic Taylor error.
[CrossoverSourcePositiveMixedExponent.lean](NHBandPoisson/CrossoverSourcePositiveMixedExponent.lean)
proves the microscopic mixed error vanishes in probability under the
exact clipped positive likelihood.
[CrossoverSourcePositiveShiftedTests.lean](NHBandPoisson/CrossoverSourcePositiveShiftedTests.lean)
proves convergence against bounded continuous state tests for the exact
translated microscopic positive insertion under the clipped likelihood.
[CrossoverSourcePositiveDefectTaper.lean](NHBandPoisson/CrossoverSourcePositiveDefectTaper.lean)
constructs a squared distance taper with an arbitrarily small summed
gradient price per defect. [CrossoverSourcePositiveTaperedCrossSum.lean](NHBandPoisson/CrossoverSourcePositiveTaperedCrossSum.lean)
bounds the retained positive cross term by half the strict energy,
regular fourth powers and this gradient price.
[CrossoverSourceCompactDecodedLinear.lean](NHBandPoisson/CrossoverSourceCompactDecodedLinear.lean)
checks cancellation for the actual nonlinearly decoded angular field in the
linear radial insertion on the compact chart.
[CrossoverSourceCompactActualDecodedLinear.lean](NHBandPoisson/CrossoverSourceCompactActualDecodedLinear.lean)
obtains this cancellation on a single regular chart under the physical
clipped likelihood. [CrossoverSourceCompactChartOrbitalLimit.lean](NHBandPoisson/CrossoverSourceCompactChartOrbitalLimit.lean)
verifies the compact orbital Riemann approximation.
[CrossoverConeActualEulerCoupling.lean](NHBandPoisson/CrossoverConeActualEulerCoupling.lean)
couples the actual normalized endpoint increments to the common Gaussian
tangent with squared mean error tending to zero.
[CrossoverConeMeshCouplingCriterion.lean](NHBandPoisson/CrossoverConeMeshCouplingCriterion.lean)
turns an adequately small factor coupling into convergence of the entire
isotropic cone mesh. [CrossoverConeFactorDriftComparison.lean](NHBandPoisson/CrossoverConeFactorDriftComparison.lean)
reduces the factor mean comparison to the Gram drift and the one-step
mean square error. Both the actual clipped and isotropic Gaussian Gram
steps have their drift identified.
[CrossoverConeClippedGramLinearization.lean](NHBandPoisson/CrossoverConeClippedGramLinearization.lean)
and [CrossoverConeIsotropicEulerGramLinearization.lean](NHBandPoisson/CrossoverConeIsotropicEulerGramLinearization.lean)
give the quadratic remainders to the common Gram tangent.
[CrossoverConeGramFactorComparison.lean](NHBandPoisson/CrossoverConeGramFactorComparison.lean)
compares the local Gram and Cholesky errors in Frobenius norm.
[CrossoverSourceCompactRadialExponentLimit.lean](NHBandPoisson/CrossoverSourceCompactRadialExponentLimit.lean)
combines the compact linear cancellation and orbital approximation in
the physical translated radial exponent.
[CrossoverSourceCompactJointChart.lean](NHBandPoisson/CrossoverSourceCompactJointChart.lean)
chooses one chart for the source moment, clipped likelihood and
weak decoded-path limit. The radial source has a uniform exponential
moment on this chart.
[CrossoverSourceCompactActualAngularLimit.lean](NHBandPoisson/CrossoverSourceCompactActualAngularLimit.lean)
proves the full angular radial-source exponential limit on a single
actual regular chart in likelihood-weighted $L^1$.
[CrossoverSourcePositiveGaussianCoordinates.lean](NHBandPoisson/CrossoverSourcePositiveGaussianCoordinates.lean)
identifies the free positive Gaussian marginal in the cyclic filter
coordinates. [CrossoverConeCoupledGramSecondMoment.lean](NHBandPoisson/CrossoverConeCoupledGramSecondMoment.lean)
controls the exact coupled Gram second moment by the shared tangent
error and the quadratic remainders.
[CrossoverConeActualGaussianTangentAgreement.lean](NHBandPoisson/CrossoverConeActualGaussianTangentAgreement.lean)
identifies the same tangent law for the actual and explicit isotropic
cone steps. [CrossoverConeFactorProductClipping.lean](NHBandPoisson/CrossoverConeFactorProductClipping.lean)
proves that clipping the actual increments preserves the finite-time
Gram law in the mesh limit.

For Theorem 1.5, the extensive determinant and physical frame weights
have joint fixed-order moments on the retained chart. The positive-grade
triangular integral on that chart is bounded by a constant times
the square root of the band aspect ratio. The actual grade-zero
Gaussian integral tends uniformly to the flat Gaussian on near-flat
tubes with bounded scaled sources and has a global majorant on the
clipped chart.

For the rank-one critical calculation the weighted scalar radials
are integrated exactly through the multiaffine determinant. The
two Gaussian reference partitions cancel the flat determinant in
the intensity ratio. A locally uniform relative density and the
circular-law bulk tests give the absolute intensity, including
moving spectral arguments. The causal step kernels converge in
squared norm, and the source cancellation applies to the actual ring
weights. The wide-band frame action tail on the normalized simplex
retains the Gaussian volume and absorbs an exponential cost in the
number of sites.

The scalar absolute radial estimate (16.4) follows from the translated
gamma law, its lower tail and bounded fixed moments. The regular
chart uses a uniform relative bound for the truncated exponential.
The Ginibre endpoint follows from the two window limits by diagonal
selection. The Poisson comparison includes the count coupling and
its independent product form, with expected absolute discrepancy
bounded by the sum of squared Bernoulli masses.

On the regular angular chart both radial moment ratios have uniform
exponentially small errors up to the bulk boundary cutoff. The
two-time rank-one winding and Gaussian averages give the mark
density times the shifted bridge expectation. On the wide-band
retained frame law, the grade-zero majorant has fixed-order moments,
and the frame mass outside any fixed near-flat tube is of order L/W.

The retained wide-band Schur integral has a measurable triangular
grade-zero weight with a quantitative mean error and bounded second
moment. This estimate extends to the product reference law with an
angular likelihood and a scalar determinant. The triangular source
comparison bounds the integrated positive-grade error separately.
For the large-ratio crossover endpoint, the choice of arc count and
collar width bounds the deterministic cutting cost by a multiple of
the rate in Theorem 1.8.

Reflection of the finite flat site-edge operator gives the exact
linear angular trace coefficient and the rank-one winding sign.
The rank-one angular action has the quadratic reference and imaginary
cubic from Section 16 with a uniform fourth-order error. Summing
the cubic around the ring makes it invariant under a common shift
and under stationary Wick ordering. For the wide-band source
integral, the triangular integrability bound combines the two
retained-reference errors after the triangular integration.

The scalar quadratic action sums to the Gaussian ring energy, and
shifting it to a winding sector adds the winding action exactly.
The radial product gives the angular exponent in (16.2) with an
error controlled by the ring length times the one-site exponential
error. The centered mean radial trace has only a quadratic angular
contribution and an exponentially small remainder. The actual
normalized special determinant is continuous in the Schur source.
Its retained source error combines the positive-grade and scalar
bounds on the reference measure.

At fixed ratio, grid-normalizing the positive scalar reference frame
gives the integral-one exponential Brownian bridge profile in the
limit. The Gaussian angular reference at fixed winding gives the
bridge with its linear winding path added. The actual gauged
rank-one determinant with regular mean radial variables has the
signed exponential form from Section 16 and a uniform quadratic
bound for the remainder.

The two scalar normal columns give the weighted phase averages
in (16.5), with exact cancellation of the inverse-mass normalizer.
The flat action on those columns has an explicit shift residual,
and a fixed-rank determinant bound controls the compressed inverse
when that residual is small. The summed Wick cubic is orthogonal
to centered Gaussian linear observations. The joint positive and
angular reference laws converge against bounded continuous tests
after summation over the signed winding sectors.

The finite-rank defect determinant is bounded by the product of
its individual row costs, including when the perturbed determinant
vanishes. The defect-set sum tends to zero at bounded aspect ratio
with the polynomial and square-root exponential prefactors. The
independent-arc Laplace comparison bounds the error by squared
one-point weights and two-point factorial integrals. The closed
scalar determinant and its normal ratio are measurable on the
physical Schur reference space.

Positive increments touching a defect retain the uniform
quadratic-to-linear penalty from Section 16. Changes confined to
a finite set of rows cost a factor exponential only in that
set's size when the base operator and inverse are uniformly
bounded. The retained-chart estimate for Theorem 1.5 now applies
to the actual source-dependent special determinant after joining
the positive grades, the scalar determinant and the triangular
Gaussian integral on the same weighted reference space. The
grade-zero integral and the resulting comparison have an error
bounded by a constant times the square root of the aspect ratio.
In the crossover defect calculation, a scalar defect weight with a
fixed linear factor has a Gaussian-scale integral. On increments
above the threshold, a fixed fraction of the penalty supplies an
additional exponential factor.

The completed Gaussian precision for a specified scalar defect set
has uniform upper and lower quadratic bounds. Each defect changes
at most three rows, and the determinant ratios cost at most a
constant to the power of the number of defects. Releasing the
zero-sum constraint gives the exact one-dimensional Gaussian volume
factor relative to the pinned integral.

The Gaussian integration over the removed coordinates has the exact
product of one-dimensional volumes. The reduced Gaussian bound
includes the real-linear determinant weight. A pair in which either
scalar coordinate exceeds the cutoff pays the exponential defect
loss. The clipped cubic tilt estimate applies to every retained set
of edges. The positive scalar action and the compact angular action
have expansions through their explicit cubic terms, with uniform
fourth-order remainders.

The two scalar remainders have uniform exponential moments on the
completed Gaussian with any retained set of edges. The combined
likelihood with the linear weight is bounded in pinned Gaussian
units, including the factor from the released sum. In the wide-band
exclusion estimate, the mismatch between the aligned radial radius
and the geometric source radius is absorbed by the width penalty
at microscopic offsets.

The product of the local scalar defect penalties, normalized at
Gaussian scale, tends to zero after summing over nonempty defect
sets with the allowed determinant and volume prefactors.
The stationary scalar reference has an explicit cyclic innovation
filter whose coefficient tail decays geometrically, uniformly on
compact bulk ranges. Orthogonality of the first four Hermite
polynomials bounds the second moment of each normalized cyclic sum
of innovation Wick triples uniformly in the length and lags.
The cyclic scalar cubic agrees exactly with a difference of two
filtered Wick sums. Its truncation error in mean square decays
geometrically in the lag cutoff. The bound permits a different
common increment shift for the full and truncated fields, as
needed for centering and winding.

The Wick variance bound also applies to sums over a specified
subset of sites, as needed to discard the gaps between independent
blocks. For a prescribed scalar defect set, the retained marked
Gaussian factors and the integrated defect penalties combine in
the original pinned units. The omitted pair retains its exponential
loss if its site was defective. Summing this scalar bound over
nonempty sets gives a vanishing contribution even with polynomial
and square-root exponential prefactors. A product-volume
disintegration transfers a pointwise sector bound to the free
coordinates of the two pinned arrays. The original determinant
and radial integrand still need to be bounded in that form.

The rank-one bordered determinant admits exact integration at the
regular radial sites, even when the remaining radial variables
are unresolved. A cut operator provides a uniformly invertible
comparison, and the resulting bound retains only finitely many
local row factors per defective site. Integrating the unresolved
radials supplies the angular penalties on the pairs touching a
defect. The scalar action comparison retains the quadratic charge
on each regular endpoint and releases an absolute weight on the
defect coordinates.

The mixed angular product and the positive action now give a
pointwise bound in the two pinned scalar arrays. Integrating
a prescribed rank-one defect sector gives its bound in the
original pinned Gaussian units, with the common gamma factor
and the flat determinant canceled. The precision and cutoff
are shared by the positive and angular integrals. The signed
physical site compression agrees with the gauged normal-border
determinant times the exact cycle Jacobian at every radial array,
including arrays with a singular augmented matrix.

The Section 16 scalar chart now has a vanishing normalized
absolute defect mass. The theorem integrates the signed
physical determinant at the regular radial sites before taking
absolute values and sums the remaining defect sectors over the
allowed windings. The transported normal frames are fixed in
the radial integrations. The result applies at arbitrary bounded
aspect ratio and uniformly on compact bulk ranges.

The positive and compact scalar actions have explicit fourth-degree
terms and uniform fifth-order remainders. On the pinned Gaussian
reference the variance of the quartic average is bounded by a
constant times `L/W²`. The two-site covariance formula identifies
its mean-square limit as the limiting aspect ratio times the
stationary two-site quartic mean. The integrated fifth-order errors
vanish on the regular chart at bounded aspect ratio, including for
common shifts of order `W⁻¹/²` or smaller. The centered cubic
polynomial on a fixed Gaussian block has an exact pairing variance
and satisfies the independent-block central limit theorem.

The normalized scalar cubic has a centered Gaussian marginal limit
for the full cyclic filter as the bulk parameter converges. The
proof realizes the retained sites of the lag-truncated cubic as
independent Gaussian blocks and controls the skipped sites in mean
square. A common centering or winding shift cancels exactly in the
cyclic cubic. The fixed winding shift also changes the pinned quartic
average by a quantity tending to zero in mean absolute value.

The joint cubic and linear scores on independent innovation
blocks converge to a Gaussian vector with independent coordinates.
The product weak limit also applies to any finite family of disjoint
block intervals with diverging lengths. On the regular angular
chart, the lower-order logarithm has a deterministic quadratic
limit in mean absolute value at every fixed winding.

The regular rank-one site-edge operator has a length-independent
norm comparison with its flat limit and a uniform inverse bound.
Its normalized physical normal minor differs from the product of
the two spatial overlaps by a bound in terms of the operator
difference and the maximal local increment.

The rank-one regular determinant at the leading radial means has
a second-order log expansion with a remainder bounded by the
maximal local increment times the total squared increment energy.
The coefficients are the actual nine shifted terms of the
site-edge operator. The small-increment cutoff and the error
constant hold uniformly in the ring length on compact bulk sets.
The maximal local increment tends to zero in probability
under the cyclic Gaussian reference at bounded aspect ratio.

The pinned linear determinant trace gives the exact winding sign.
The quadratic trace has an exact lag-sum representation whose
coefficients decay geometrically in cyclic distance. For each
fixed lag, the mean-square limit of the same-field quadratic
average is the limiting aspect ratio times the stationary
autoregressive covariance.

The flat edge Schur inverse equals the scalar autoregressive
covariance times the bulk radial factor. The four augmented
inverse blocks have fixed-lag limits given by finite differences
of that covariance, so the determinant lag coefficients converge
at each fixed lag. Mixed quadratic averages of the two independent
pinned Gaussian fields vanish in mean square, uniformly over
cyclic shifts. The identity for common winding shifts follows
from the exact zero sums of the pinned increments.

The full quadratic determinant trace for the two unshifted
pinned scalar Gaussian fields converges in mean absolute value
to a deterministic constant. The proof expands the actual
Taylor terms into products of the local increments, applies a
uniform variance bound to those products, and passes from the
cyclic covariance sums to the sum over integer lags using a
uniform geometric envelope.

The quadratic trace has the same mean-absolute limit at every
fixed winding. A common increment shift changes its value by
the trace of the constant increments alone. Exact finite-width
radial means change the regular determinant by an exponential
with logarithm bounded by a constant times the ring length
times a geometrically small width factor. The normalized regular
determinant therefore has an expansion with the exact winding
sign, the quadratic trace, and an explicit error. The paired
Gaussian reference has a checked first moment and Markov bound
for its squared increment energy.

For each fixed winding, the actual finite-width regular
determinant divided by the flat determinant converges in
probability to the winding sign times the exponential of the
same deterministic quadratic constant. The proof controls
the regular chart using the maximal increment tail, the
uniform energy bound, and the finite-width radial error.

Reflection of the angular field makes the quadratic constant
real, so the fixed-winding determinant limit has positive
magnitude and the exact winding sign. The finite-width
physical normal factor differs from the discrete spatial
overlap by a constant times the reciprocal mass mean and the
sum of the maximal increment and a geometric width error. The
AR representation identifies the physical reference log mass
with the scaled Gaussian prefix path. Its reciprocal mass mean
has uniformly bounded moments of every fixed order for bounded
aspect ratio. Together these give convergence in probability
of the physical normal-factor error at each fixed winding.

The discrete spatial overlap equals the product of the grid
means of `exp(X - iθ)` and `exp(-X + iθ)`. Its magnitude is
at most the reciprocal mass mean. At each fixed winding,
its law under the paired pinned Gaussian reference converges
to the same product of continuum spatial means for two
independent Brownian bridges, with the linear winding added
to the angular bridge. The proof uses uniform convergence of
the path readouts and convergence of the grid means to the
spatial integrals.

The finite-width normal factor is measurable with the exact
radial integrals and total matrix inverse. Its convergence
in probability to the discrete overlap transfers the weak
limit to the finite-width factor on the original paired
Gaussian innovation space at each fixed winding.

The finite-width regular determinant ratio times the exact
normal factor converges weakly to the continuum overlap
times the winding sign and a positive deterministic
constant. The paired Gaussian energy has a uniform
exponential moment at bounded aspect ratio, with an
explicit quadratic cost for the winding. Combining it
with the reciprocal mass moments controls every fixed
absolute power of the product restricted to the regular
chart. The Gaussian probability of the chart tends to one,
and the first moment of the restricted product converges
to the signed Brownian overlap integral at every fixed
winding.

The Gaussian limit of the cubic score is determined by the
limiting bulk parameter even along varying-parameter
sequences, and its variance is continuous. Mean-square
truncation and the independent block central limit theorem
give a finite family of joint cubic and linear interval
limits. Arbitrary converging interval weights preserve weak
convergence of their cubic and linear readouts, and the
limiting cubic readout is independent of the entire linear
readout vector.

Complete innovation blocks can be grouped exactly along an
ordered finite time grid. For each fixed block size, the
linear readout formed from complete blocks differs from the
interpolated independent Gaussian bridge at each grid time
by a mean-square error bounded by twice the block size
divided by the ring length. These estimates transport the
joint block limit to the retained cyclic Wick statistic and
the exact Gaussian bridge evaluations on the same innovation
space.

The full cyclic cubic and the exact Gaussian bridge converge
jointly on continuous path space. The proof first removes the
block and filter truncations on finite time grids. Tightness and
dyadic evaluations then identify the joint path law. The pinned
physical reference has the same product limit with the winding
path added, and the cubic in the scalar action carries the exact
square-root aspect-ratio factor.

The pinned reference has a covariance bounded by a constant
times inverse width, including when represented on coordinates
with a unit index. The affine clipped tilt estimate gives
exponential moments for these interactions with a cost of order
the ring length divided by the width.

The two scalar likelihoods have a joint logarithmic approximation
by the independent cubic scores and a deterministic real constant.
The opposite scalar quartic terms cancel in the limit, and the
fifth-order errors vanish in mean on the regular chart. For each
fixed winding, Lean checks the joint law of this actual scalar
log likelihood, the finite determinant ratio, the finite normal
factor, and the two pinned physical paths. The scalar likelihood
has fixed-power absolute moment bounds on the regular chart with
explicit quadratic and quartic winding costs.

The determinant factor and scalar likelihood have a common
absolute moment bound on the regular chart. The Gaussian
winding action absorbs the quartic and quadratic costs and gives
a summable bound independent of the lattice size. For every
bounded continuous test of the two paths, the finite winding
sum converges to the signed continuum overlap sum. The real
and imaginary Gaussian cubic scores have reciprocal exponential
expectations, so their combined limiting scalar factor is one.

Absolute integrability lets the signed continuum winding sum
pass through the two-time spatial integration. For a test of the
normalized positive profile, this identifies the continuum limit
with the Palm profile law. The exact ordinary finite-width radial
product can replace its exponential approximation uniformly in the
winding sum. The resulting regular-chart unit mass has a positive
limit, and the ratio for a bounded continuous profile test tends
to its Palm expectation. The pinned innovation law also has the
exact free-increment density, and the scalar likelihood restores
the exact radial product after its Gaussian factor is put back.

The physical site compression equals the canonical two-normal border
for every radial field and winding. This identity holds for any
unitary completion of the positive normal. On the regular chart the
signed radial integral is exactly the ordinary radial product times
the determinant at the finite mean field. In the free coordinates the
Gaussian normalization cancels the tangent Fourier determinant
exactly.

Fubini identifies the full signed radial integral with the iterated
integral that first integrates the regular radials. The absolute
mixed radial density therefore bounds its norm. In the pinned
increment coordinates the principal angular domain partitions into
measurable defect sectors, and the normalized mass of its complement
of the regular chart tends to zero. The full signed pinned winding
integral converges for every bounded continuous profile test. Its
unit mass has a strictly positive limit, and the normalized ratio
converges to the Palm profile law for positive limiting aspect ratio
and moving bulk spectral arguments. The result uses normalization
after interpolating the log masses.

The pinned Palm limit also holds for the piecewise-linear
interpolation of the scaled block masses, with exactly the
physical mass at each lattice site. The interpolation operator is
contractive in the uniform norm. A varying-readout estimate
passes this interpolation through the signed determinant integral,
including its winding sum and defect bound. The circular-law
companion verifies the convergence of the expected empirical
spectrum of the Gaussian ring as its width tends to infinity.

The rank-one conditional Schur determinant moment at a regular Haar
frame equals the signed radial integral summed over windings. The
proof identifies the scalar Wishart radials with independent
exponentials and checks the ordinary and special determinant factors.
The Haar block masses have the law of normalized independent Gamma
variables. In pinned log coordinates, multiplying the Gamma density
by the scalar eigenvalue constraint cancels the reciprocal mass
factors and gives the periodic positive action. The finite Schur
normalization simplifies to `N / π`. Marked spectral coarea identifies
the block masses of the actual right eigenline with the Haar regression
profile, and bounded tests of that profile have a continuous marked
intensity at sufficiently large width.

The circular-law companion proves `NHBandPoisson.theorem16_1`. At a
moving bulk center the intensity divided by `N` converges to `1 / π`.
The normalized Palm law of the piecewise-linear right-eigenline
profile converges against bounded continuous tests at the time
`3 * τ / (2 * (1 - ‖a‖ ^ 2))`. The higher-rank crossover density
comparison and calibration in Section 18 are open.

The Section 18.1 estimates include the trace-zero source recentering,
the exact mixed-source energy and scalar partition comparison, and the
factorial bound for each determinant grade with a finite-rank inverse
correction. The deterministic Jensen estimate bounds the logarithmic
disk count by the logarithm of a circle mean square.

The finite two-source formula keeps the Schur constraint at the pin
and varies the test energy in the complementary determinant. The
ordinary radial polynomial is integrated at the test energy. The
source difference in the special determinant is the weighted causal
staircase between the two normal borders. The tilted Gaussian
exponent is exactly the squared microscopic displacement.

Matrix-marked coarea retains each sampled matrix on the regression
fibre. Its characteristic polynomial factors into the pinned root
and the complementary characteristic polynomial. This identifies the
actual two-eigenvalue count with the reduced Palm count on the
complementary spectrum for tests vanishing on the diagonal. A uniform
two-source bound on the circle implies the finite logarithmic
Palm count inequality and exponential count bounds on the pinned
fibre and for the actual matrix eigenvalue count.

The flat-normalized mixed determinant has a factorial grade bound on
the regular chart. Its positive and angular coordinates use Gaussian
references at their respective energies. The change of coordinates
preserves the exact scalar likelihood and winding factors. The
absolute likelihood and quadratic energy have finite moments in these
coordinates. At damaged sites, the clipped base determinant and the
ordinary radial factors satisfy bounds with the test energy in the
radial moments. The regular-chart Gaussian integral has a bound with a summable
Gaussian factor over windings. On damaged charts the full staircase
determinant still has factorial grade bounds, with an explicit
polynomial cost for each damaged row. The radial and angular estimates
give a two-energy density bound with an exponential damaged-site
penalty. The normalized sum of the exceptional-chart contributions tends to
zero. The signed pinned winding integral is the actual two-source Haar
intensity with the same finite prefactor as the one-point intensity.
The circular-law companion proves `NHBandPoisson.lemma18_3` for the
actual Palm complementary block. The estimate is eventually uniform
over each bounded microscopic disk with constants independent of its
radius.

For Part IV, `proposition17_2_expCount` gives uniform exponential
moments of the finite eigenvalue count on bounded measurable windows
at the spectral center. The radius-dependent bound in Lemma 17.1
keeps the coefficient of the squared radius equal to one.

For Part III, `exists_ginibreSchurOutsideHaarMass_le` integrates the
absolute radial and angular chart exclusion against the frame Haar
law and the upper Schur entries, with the Schur reference-volume
factor included. The estimate leaves a fixed polynomial in the
matrix size and explicit exponential action costs.

After normalization, deleting the radial and angular chart failures from
the signed microscopic Schur integral has absolute error at most
`W⁻¹`. The bound covers polynomially bounded frame marks, including each
fixed power of the scaled rank-one block-mass deviation. The remaining
row-constrained integral admits an exact simplex change of measure for
measurable complex-valued tests of the block Gram field and Schur entries.
The signed retained moment now has an exact expression under the
normalized positive tangent measure with explicit finite partition
factors. Its shifted source weight agrees with the physical Schur
weight after an explicit scalar factor is extracted. Radial replacement
applies to every positive Gram field summing to the identity. This gives
the positive and radial inputs to the retained asymptotic estimate.
The signed radial approximation has a separate error for deleting the
radial exclusion and an exponentially small replacement error on the
retained angular chart. The scalar exponent from the radial prefactor
cancels the bulk and linear source factors from the Schur weight.
The absolute angular chart weight transports to the spectral heat
bridge with an exact likelihood and prefactor. The independent frame
and radial variables can be included in that measure identity, and
the signed integral can test arbitrary measurable functions of the
three variables. The translated radial integral is jointly measurable
and its absolute integrability follows from the radial error bound.

The crossover calibration now includes the area integral of the
logarithmic Palm weight and its limit under locally bounded convergence
of the Palm densities. The fixed-radius factorial moment limits and the
large-disk center estimates imply that every rank multiplier equals one.
Stationarity and the first and mixed Campbell moment identities give
an invariant large-disk limit. The finite Jensen bound forces this limit
to equal one in the units of the paper, provided the center Palm densities
converge locally with a uniform local bound. The disk variance and second
factorial limit follow in these units. A local moment bound controls all
disk count moments at the same rank. The bulk first and second factorial
comparisons give the variance inequality needed for the pair
calibration. Combined with the Palm Jensen bound this fixes the pair
multiplier and then every rank, conditional on the bulk comparisons.

The additive Gaussian triangular drivers converge jointly at each fixed
rank and moving bulk energy. The centered path and endpoint of the free
cyclic Gaussian law are independent, with the endpoint variance equal to
three times the aspect ratio divided by twice the bulk gap. The free
path converges to Brownian motion at that effective time. A fixed mesh
of shear weights gives an exact continuous readout of the interpolated
driver. The maximal moment bound controls independent random changes of
weights, and the terminal regression readout is continuous in the path
and its coefficient field. The scalar endpoint covariance converges
uniformly in time under a fourth-moment bound. The scalar Gaussian
terminal disintegration gives an independent residual path and endpoint.
The compact heat bridge has the exact prefix-product marginal obtained
by heat-kernel convolution, and its spectral heat kernel is continuous
in positive time in the uniform norm. The convergence of the actual
nonlinear positive and compact laws remains open.

The compact heat bridge's interior prefix product has an explicit
normalized density and converges in total variation when both durations
converge to positive times. Two adjacent increment blocks also have an
exact joint integral formula with a common terminal return density.
For the free Gaussian drivers, deterministic mesh weights give exactly
the lattice weighted prefix whenever the knots are on the lattice.
Along moving aspect parameters these laws converge to the corresponding
Brownian mesh laws, including the scalar endpoint projection when its
limiting endpoint variance is positive.

The retained Ginibre determinant estimate applies to the canonical Gram
amplitudes using their verified alignment with the positive-frame chart.
The nearest-neighbor Gram cutoff is measurable and invariant under
simultaneous congruence. Its preimage under frame normalization is the
anchored increment chart, so the existing positive-frame likelihood
tail bound applies directly to it.

The two-block compact heat law is a normalized density on the product
Haar measure. It converges in total variation as all three durations
approach positive limits. A frozen weighted Brownian shear has a
Gaussian path law. Its endpoint second moment is bounded below by
the effective time times the square of the weighted sum of the mesh
lengths, which is positive for a nontrivial mesh with positive weights.

The Ginibre determinant estimate and signed angular transport now
apply using the same decoded compact path. The radial and local
matrix radius can be chosen before the angular moment constants.

When the total compact bridge time stays in a positive compact
interval, its short cyclic windows satisfy uniform increment moment
bounds. The probability that any lattice step leaves a fixed local
angular chart tends to zero as the time mesh shrinks.

The decoded Ginibre estimate includes the angular normalization
error and an exact signed transport identity for integrable measurable
tests of the frame and radial variables together with the angular
path.

The compact lattice path has a quantitative modulus bound at
dyadic distances. It uses only blocks no longer than the distance
being tested. The frozen proper complex shear converges after both
real components undergo terminal Gaussian conditioning.

Signed chart transport deduces integrability of the original angular
integrand from the transported one. The canonical shifted Schur
integral is jointly measurable in the frame, radial and angular
variables. The determinant error under the absolute angular law and
the separate angular normalization error bound the signed integral.

The spectral compact lattice bridge has its exact joint density at
any finite schedule of interior lattice knots. The duration-dependent
density converges in total variation at every positive schedule.
The corresponding general lattice interpolation agrees with the
grid values and is linear inside each cell.

The canonical shifted Schur determinant satisfies the signed
integral estimate under the joint frame, radial and decoded angular
reference law. The error includes the determinant bound under the
absolute angular weight and the angular normalization error.

Moving finite schedules of compact lattice increments now converge
in total variation, including after measurable readouts. The grid
distances in the Hilbert–Schmidt interpolation equal the chordal
lengths of the associated increment products. The short-grid modulus
controls all interpolated oscillations at the corresponding time
scale.

The retained Ginibre angular chart has an integrable signed
determinant and the quantitative error obtained from its decoded
heat representation. The normalized positive cutoff and the
operator-norm Wishart tube each have mass tending to one in the
wide-band regime.

The polygonal compact spectral heat bridges are tight in the uniform
topology when their total times remain in a positive compact interval
and the lattice step tends to zero. Their values at block boundaries
are the ordered products of the completed blocks.

The signed retained Ginibre chart error is controlled after division
by its positive angular prefactor. The prefactor differs from the
Gaussian angular volume by a relative error of order total heat
time. The product of the normalized frame and Wishart restrictions
has mass tending to one.

The interpolated compact spectral bridge converges weakly in the
uniform topology at every positive limiting total time. Finite
heat-kernel schedules characterize the unique limit, whose paths
stay in the unitary group and start and end at the identity.

The Ginibre determinant chart now supports the microscopic source
on the same decoded increments as the determinant. The angular
likelihood after inclusion of the source has a uniform second
moment on the retained chart.

The reconstructed compact angular path has the same limit under
the heat reference. The cyclic gauge bounds the uniform path
difference by a constant times the largest reference step.
The positive bridge's matrix terminal projection is continuous
under weak convergence with controlled fourth moments and an
invertible limiting terminal covariance.

The retained Ginibre determinant estimate includes the microscopic
insertion under the original signed angular law. The uniform
absolute fiber bound justifies integration over the common Haar
angle and gives the orbital integral. The original triangular and
radial weights cancel their scalar and linear sources pointwise.
The positive-frame, angular and special Fourier determinant factors
also cancel, with a relative prefactor error of order L/W.

The retained Ginibre estimate now uses the actual microscopic spectral
points and original ordinary angular factor. The smooth angular cutoff
equals one on a fixed inner physical neighborhood. Replacing the
sharp angular restriction by this cutoff is bounded by the original
absolute integral on the complementary neighborhood.

For each frozen triangular shear row, the proper complex path
projection agrees with the finite Gaussian regression in the closing
constraint. The projected path is pinned and independent of the
endpoint. The endpoint covariance is the contraction against the
actual closing weight matrices.

The retained physical Ginibre orbital estimate in dense units has a
uniform error of order sqrt(L/W). The remaining orbital term is
multiplied by the retained reference mass, which is at most one and
tends to one. The change in the order of radial and triangular
integration gives the same exact prefactors under product integrability.

Matrix-weighted Gaussian prefixes have fourth-moment maximum estimates
with constants independent of the number of sites. This bounds the
path error from freezing the cyclic proper complex shear weights
uniformly in the width and length.

The free cyclic proper complex driver converges jointly in the uniform
path topology. Finite matrix-weight meshes preserve the convergence
after terminal Gaussian projection when the limiting covariance is
invertible. A nonsingular average matrix weight gives that condition,
and the finite return-density factor is the square root of the ratio
of the additive and weighted real endpoint determinants.

The retained Ginibre estimate now uses the original product Haar
height measure. Its cutoff is one inside a fixed small angular
neighborhood and supported inside any prescribed larger neighborhood.
Gaussian decay in the triangular variables gives product integrability
when the translated radial field is in a bounded tube.

The compact cyclic trace cubic has a finite Wick expansion with
exact cancellation of its linear contraction. The next Gaussian
shear row uses a continuous weight readout from diagonal and inverse
leading-block paths. The fixed mesh converges jointly with the
preceding layer, and the freezing error is small on compact sets
with large probability.

The retained Ginibre density estimate applies to the original
positive Gram chart. The smooth radial and angular cuts have an
exact normalized tangent integral, and their absolute errors add
to the error from excluding the Gram chart.

Pairs of uniform shear meshes converge with the same driver, which
gives a measurable limit in probability for the Brownian mesh sums.
The full free shear row with continuous weights converges to this
limit jointly with the preceding paths. The same convergence applies
to the actual frozen weight once the preceding path law converges.

The original Gram and radial exclusions have an absolute bound of
twice the inverse width on the microscopic window. The positive
tangent law and translated Wishart reference restricted to the
retained charts have combined mass within order L/W of one.

Terminal conditioning is continuous under fiberwise free-shear
convergence and uniform fourth moments on compact sets of weights.
The positive triangular uniform mesh has nonsingular terminal
covariance, and the fourth-moment bound applies to the full cyclic
complex driver.

The original Haar and triangular Schur integrals preserve the radial
contour estimate, with absolute error at most (1/W) on a fixed
microscopic window. The original finite divided density can be
compared with a signed replacement through its conditional
determinant error.

The original finite divided density is compared with the normalized
retained tangent integral. Polynomial weights of degree proportional
to the number of sites preserve the exponential Wishart tube tail.

The Brownian shear fiber has positive terminal covariance when
the triangular weights have a uniform positive diagonal bound
and the mesh has bounded fourth moments. The first variation
of the compact mixed cubic has zero mean under transpose symmetry
when its variation is a commutator correction.

For the actual frozen row, convergence of the preceding path law
gives joint convergence of the terminally conditioned path and
its return-density factor. The realified matrix prefix has the
same finite law as the proper complex Schur row, and its additive
terminal covariance gives the exact numerator in the density ratio.

The original microscopic divided density is within (3/W) of
the translated Haar expression. That expression has the exact
normalized tangent representation. The translated radial tube
tail is controlled at a fixed Haar flag and after angular integration.

The finite divided density is within 4/W of the translated Haar
expression with the bounded Wishart tube. The angular neighborhood
can be chosen before the tube radius. The bounded expression has
the exact normalized positive tangent measure.

Joint weak convergence of the conditioned path and its return
factor gives convergence against bounded continuous path tests
under a uniform second moment bound on the factor. Division by
the limiting total weight gives the normalized test limit.

The frozen additive Gaussian diagonal paths bound the exact return
factor of the next shear row. The factor has a uniform second moment
on every bounded crossover window. The dense microscopic divided
scale is the product of the flat cone and radial calibration with
an error of order L/W, and it agrees with the affine unfolding
normalization used by the factorial intensity.

The bounded translated Haar divided density is exactly the retained
orbital integral with its finite constants. The rank-one block-flatness
mark is a Gram readout, with all fixed powers at the wide-band scale
under the retained tangent measure. The cyclic monomial variance bound
allows several independent Gaussian coordinates at every site.

The quadratic crossover reference has an exact rank recursion. An
independent additive log diagonal and a terminal-projected Gaussian row
extend the preceding triangular path. The new row carries its Schur
return-density factor. The joint proposal converges given convergence
at the preceding rank, and the limiting factor is strictly positive.

The retained rank-one Haar integral obeys the fixed-power block-mass
estimate in dense units. The Gram mark survives radial translation
and signed angular transport. Fixed powers of the scaled mark also
preserve the chart and radial tail bounds. With the block masses fixed,
the block-unitary orbit of the eigenline projector is represented by
independent Haar directions, including its off-diagonal blocks.

The finite right one-point Palm block masses satisfy the
wide-band moment estimate in every finite (L^p) space. The
same block-mass estimate controls the right and left expected
counting measures on bulk windows. The Gaussian comparison vector
is reconstructed by independent gamma masses and block directions.

At every fixed rank, the finite positive quadratic path measures
converge weakly to a nonzero finite measure. Their normalized
probability laws converge to the normalization of that limit.
The proof uses the exact return-weighted rank recursion and a uniform
second moment of the return factor. The cone Brownian bridge
identification and the nonlinear likelihood limits remain open.

The physical right and left block-mass bounds apply on fixed
microscopic disks. Independent Haar block directions and the original
block masses recover the full right eigenline projector law. The
Gaussian comparison has fixed moments and exponential tails for every
deterministic Hermitian contraction, with a separate moment bound for
the distance from the equal-mass vector.

The quadratic frame limit is the same along all sequences with the
same limiting bulk center and aspect ratio. Its positive definite
Gram readout agrees with the exact finite Gram at the mesh points.
On each fixed microscopic disk, the block-mass tail bound holds
simultaneously for the original right and left eigenlines.

The inverse-square-root Gram normalization preserves positivity, has
identity time average, and is continuous on the quadratic path state.
The normalized quadratic Gram law therefore has a common weak limit.

The exact right Haar Palm law disintegrates the original eigenpair
counting measure. The right and left original one-point laws satisfy
both bounds in (1.3) for every finite moment exponent. On a fixed
microscopic disk, the Hermitian quadratic-form bound applies
simultaneously to all original right and left eigenlines. The first
two Ginibre factorial moments control the lower tail of the disk count,
giving the same estimate for any fixed number of closest eigenvalues.
[GinibreQUEVectorReadout.lean](NHBandPoisson/GinibreQUEVectorReadout.lean)
proves the polynomial-family conclusion of Corollary 1.6. For any
polynomially bounded family of deterministic Hermitian contractions,
both QUE errors have the stated scale simultaneously for every unit
left and right bulk eigenvector, with polynomially small failure
probability of arbitrary order.

A balanced cubic with three off-diagonal factors forms a directed
triangle. When one factor is alone in its shear row, the other two
belong to the same strictly higher row.

[CrossoverBrownianShearGramCovariance.lean](NHBandPoisson/CrossoverBrownianShearGramCovariance.lean)
identifies the continuous free shear endpoint covariance as the
Brownian variance per real coordinate times the integrated Gram of
the triangular weight. In the Gaussian return-density ratio that
variance scale cancels.

[CrossoverCholeskyWeylDrift.lean](NHBandPoisson/CrossoverCholeskyWeylDrift.lean)
computes the cone metric in Cholesky coordinates, the triangular
root sum, and the ratio of drifted to centered diagonal Gaussian
return densities. The squared Weyl drift gives the scalar factor
`exp(-τ k(k²-1)/16)` at time `3τ/2`.

[CrossoverCyclicShearRegressionBound.lean](NHBandPoisson/CrossoverCyclicShearRegressionBound.lean)
gives the inverse-square-root bound for the standardized regression
coefficients under a lower Gram bound.
[CrossoverCubicRegressionRandomWeight.lean](NHBandPoisson/CrossoverCubicRegressionRandomWeight.lean)
controls the second moment of a bounded, lower-row-dependent sum of
products of two independent filtered coordinates.

[CrossoverRankTwoShearReturn.lean](NHBandPoisson/CrossoverRankTwoShearReturn.lean)
identifies the first nontrivial Cholesky shear return as the inverse
exponential average of the difference of the two log diagonal
bridges. The Brownian bridge grid law is invariant under cyclic
reanchoring, and the resulting continuous return factor has mean one.
[CrossoverRankTwoQuadraticMass.lean](NHBandPoisson/CrossoverRankTwoQuadraticMass.lean)
passes this mean through the finite rank recursion and uniform second
moments. The unnormalized rank-two positive quadratic path measures
converge weakly to a measure of mass one.

[CrossoverQuarticRowRegression.lean](NHBandPoisson/CrossoverQuarticRowRegression.lean)
bounds the quartic error of a row regression under a uniform fourth
moment bound on the coordinates. The bound is linear in the shift
scale and in the sum of the absolute quartic coefficients.

[CrossoverConeSpectralMetric.lean](NHBandPoisson/CrossoverConeSpectralMetric.lean)
computes the cone metric on logarithmic eigenvalue and angular tangent
vectors. The radial part has Euclidean coefficients and the angular
part has squared hyperbolic sine coefficients.
[CrossoverConeWeylRadialComposition.lean](NHBandPoisson/CrossoverConeWeylRadialComposition.lean)
checks the time composition of the candidate radial heat density,
whose nonnegativity and total mass are checked in its dependencies.
[CrossoverConeRadialHeatFactor.lean](NHBandPoisson/CrossoverConeRadialHeatFactor.lean)
divides out the squared Weyl denominator and gives the continuous
heat factor at coincident eigenvalues. At the identity collision its
value is the exponential of minus one half the time times the squared
Weyl norm.

[CrossoverConeRadialVolume.lean](NHBandPoisson/CrossoverConeRadialVolume.lean)
computes the angular metric determinant and identifies its square
root with the squared hyperbolic Weyl denominator.
[CrossoverConeRadialHeatEquation.lean](NHBandPoisson/CrossoverConeRadialHeatEquation.lean)
checks the radial heat equation on the strict chamber for the
candidate kernel relative to this volume. Its proof conjugates the
radial differential operator to the flat Laplacian shifted by the
squared Weyl norm and differentiates the Gaussian determinant.
[CrossoverConeRadialGaussianExpansion.lean](NHBandPoisson/CrossoverConeRadialGaussianExpansion.lean)
expresses the candidate transition density as a signed sum of shifted
product Gaussians with time-independent coefficients.

[CrossoverConeRadialInitialLaw.lean](NHBandPoisson/CrossoverConeRadialInitialLaw.lean)
checks the weak initial condition of the candidate density. Its
symmetrized coordinates start from the uniform permutation law of
the input logarithms. Symmetric tests recover the input value.
[CrossoverConeRadialHeatExtension.lean](NHBandPoisson/CrossoverConeRadialHeatExtension.lean)
gives the continuous radial kernel at coincident logarithmic
eigenvalues, together with the Gaussian tangent factor and exponential
Weyl penalty at the identity in the Frobenius normalization.

[CrossoverCholeskyRightVolume.lean](NHBandPoisson/CrossoverCholeskyRightVolume.lean)
computes the volume in log Cholesky coordinates and its change under
right multiplication by a positive diagonal. The factor is the
inverse adjoint determinant, with the Weyl frequencies as its
logarithmic derivatives.
[CrossoverConeReturnComparison.lean](NHBandPoisson/CrossoverConeReturnComparison.lean)
matches the candidate cone kernel's return relative to its Gaussian
tangent return with the exact drifted diagonal Gaussian ratio.

[GinibreLogDetTaylor.lean](NHBandPoisson/GinibreLogDetTaylor.lean)
bounds the fifth-order remainder of the matrix log determinant and
inverse trace uniformly on a small deviation ball.
[CrossoverPositiveLocalCoefficients.lean](NHBandPoisson/CrossoverPositiveLocalCoefficients.lean)
computes the cubic and quartic trace coefficients of the positive
local action in the adjacent increments, including the log determinant
correction in the diagonal coordinates.

[CrossoverFrameChartRealActionRemainder.lean](NHBandPoisson/CrossoverFrameChartRealActionRemainder.lean)
proves the degree-four Taylor expansion of the actual positive
frame-pair action along logarithmic diagonal and shear directions.
The proof controls the exponential diagonal and inverse shear
factors. The determinant correction cancels under cyclic summation,
giving a fifth-order remainder for every fixed finite cycle.

[CrossoverFrameChartUniformTaylor.lean](NHBandPoisson/CrossoverFrameChartUniformTaylor.lean)
identifies the computed coefficients with the Fréchet Taylor
coefficients. A single fifth-order remainder bound holds uniformly
for the local bulk parameter in the unit interval and for every
cycle length on the same small frame-coordinate ball.

[CrossoverFrameChartFifthProbability.lean](NHBandPoisson/CrossoverFrameChartFifthProbability.lean)
passes the uniform remainder bound to a vanishing scaled error in
probability for growing cycles. The transfer uses a bound on the
standardized adjacent-pair fifth moments.

[CrossoverQuadraticClosedFrameMoments.lean](NHBandPoisson/CrossoverQuadraticClosedFrameMoments.lean)
bounds standardized fifth moments at any pair of sites under the
actual positive quadratic frame measure. The proof passes the
conditioned Gaussian coordinate bounds through the rank recursion
and the return-density weights, including at the closing site.
[CrossoverQuadraticFrameTaylorLimit.lean](NHBandPoisson/CrossoverQuadraticFrameTaylorLimit.lean)
uses the nonzero finite-measure limit to control normalization and
proves that the fifth-order action error vanishes in probability
at critical scaling for each fixed rank.

[CrossoverFrameCubicQuarticReduction.lean](NHBandPoisson/CrossoverFrameCubicQuarticReduction.lean)
identifies the quadratic Taylor sum with the exact quadratic reference
energy. The constant and linear sums vanish. At critical width the
remaining action is the scaled cubic and quartic sums, up to an error
vanishing in probability under the normalized positive quadratic law.
[CrossoverFrameFilteredTaylorVariance.lean](NHBandPoisson/CrossoverFrameFilteredTaylorVariance.lean)
expands the actual Taylor coefficients in adjacent orthonormal
real coordinates and bounds the variance of the centered sums by a
constant times cycle length for the unconditioned Gaussian filter.

[CrossoverConditionedShearCoupling.lean](NHBandPoisson/CrossoverConditionedShearCoupling.lean)
constructs the exact conditioned shear row from an unrestricted
cyclic Gaussian. Its total expected squared standardized error is
bounded uniformly over the frozen lower frame.
[CrossoverConditionedDiagonalCoupling.lean](NHBandPoisson/CrossoverConditionedDiagonalCoupling.lean)
gives the corresponding exact diagonal bridge and squared error.
[CrossoverQuarticCouplingBound.lean](NHBandPoisson/CrossoverQuarticCouplingBound.lean)
bounds the change in a scaled quartic sum using total squared
coupling error and uniform sixth moments. The local frame quartic is
a uniformly bounded multilinear form on adjacent coordinates.

[CrossoverHierarchicalFrameCoupling.lean](NHBandPoisson/CrossoverHierarchicalFrameCoupling.lean)
assembles the coupled frames and identifies the conditioned marginal.
[CrossoverHierarchicalCouplingLoss.lean](NHBandPoisson/CrossoverHierarchicalCouplingLoss.lean)
bounds the full squared error at any fixed rank uniformly in cycle
length and bulk parameters.
[CrossoverUnrestrictedFrameFilterLaw.lean](NHBandPoisson/CrossoverUnrestrictedFrameFilterLaw.lean)
identifies the standardized unrestricted marginal with the exact
cyclic filter of independent standard Gaussian coordinates.
[CrossoverQuadraticReadoutProbabilityTransfer.lean](NHBandPoisson/CrossoverQuadraticReadoutProbabilityTransfer.lean)
transfers vanishing event probabilities through the squared-integrable
return weights to the normalized quadratic reference.

[CrossoverQuarticFrameCouplingLimit.lean](NHBandPoisson/CrossoverQuarticFrameCouplingLimit.lean)
uses the squared coupling error and uniform sixth moments to show that
replacing the closed frame with the unrestricted frame changes the
scaled quartic action by a term vanishing in mean.
[CrossoverQuarticQuadraticConcentration.lean](NHBandPoisson/CrossoverQuarticQuadraticConcentration.lean)
proves concentration about the finite cyclic Gaussian mean under the
exact normalized positive quadratic frame law at every fixed rank.

[CrossoverStationaryQuarticLimit.lean](NHBandPoisson/CrossoverStationaryQuarticLimit.lean)
identifies the deterministic quartic limit at critical width using
the two-site stationary cyclic Gaussian covariance. The exact
normalized positive quadratic law has the same quartic limit in
probability for every fixed rank.

[CrossoverFrameTaylorPhaseInvariant.lean](NHBandPoisson/CrossoverFrameTaylorPhaseInvariant.lean)
proves diagonal unitary invariance for every actual positive-frame
Taylor coefficient. [CrossoverFrameCubicPhaseBalance.lean](NHBandPoisson/CrossoverFrameCubicPhaseBalance.lean)
expands the cubic coefficient into complex shear and diagonal monomials
and uses fourth-root averaging to retain only balanced directed indices.
[CrossoverFrameCubicShearRows.lean](NHBandPoisson/CrossoverFrameCubicShearRows.lean)
proves that at most two factors lie in the same shear row and that a unique
factor from a row forces the other two coordinates to be distinct in a
common higher row.

[CrossoverCoupledShearRegression.lean](NHBandPoisson/CrossoverCoupledShearRegression.lean)
factors each standardized site correction in the actual coupling
through a fixed-dimensional terminal Gaussian vector.
[CrossoverCoupledShearEndpointMoments.lean](NHBandPoisson/CrossoverCoupledShearEndpointMoments.lean)
bounds its second moment on bounded tubes.
[CrossoverFrameClosingTubeBounds.lean](NHBandPoisson/CrossoverFrameClosingTubeBounds.lean)
bounds the closing weights and inverse mean in operator norm from
the triangular entry and diagonal path bounds.
[CrossoverCubicRegressionLinearWeight.lean](NHBandPoisson/CrossoverCubicRegressionLinearWeight.lean)
gives the conditional variance bound for a linear regression term
with square-integrable weights on the other rows.
[CrossoverCoupledShearDoubleCorrection.lean](NHBandPoisson/CrossoverCoupledShearDoubleCorrection.lean)
bounds the first moment of the summed two-correction term with the
actual finite cyclic row and a frozen third coordinate.

[CrossoverFreeShearLinearVariance.lean](NHBandPoisson/CrossoverFreeShearLinearVariance.lean)
gives the linear variance estimate for the actual finite free row.
[CrossoverFreeShearProductVariance.lean](NHBandPoisson/CrossoverFreeShearProductVariance.lean)
proves that distinct real coordinates of a free row have a product
law and establishes the corresponding cyclic product variance bound.
[CrossoverCoupledShearSingleCorrection.lean](NHBandPoisson/CrossoverCoupledShearSingleCorrection.lean)
and [CrossoverCoupledShearHigherRow.lean](NHBandPoisson/CrossoverCoupledShearHigherRow.lean)
bound the scaled one-correction terms by the inverse square-root
width on frozen tubes, using the same-row linear and higher-row
product estimates, respectively.

[CrossoverFrameCubicRowClassification.lean](NHBandPoisson/CrossoverFrameCubicRowClassification.lean)
identifies the distinct higher columns in the coordinates of the
recursive sampler. [CrossoverFrameCubicShearHybrid.lean](NHBandPoisson/CrossoverFrameCubicShearHybrid.lean)
gives the monomial differences when a shear row is switched from
conditioned to free. [CrossoverCubicRealRegressionExpansion.lean](NHBandPoisson/CrossoverCubicRealRegressionExpansion.lean)
bounds a complex cubic sum by its eight real sums while retaining
the cancellation over sites.

[CrossoverFrameFrozenDriverLaw.lean](NHBandPoisson/CrossoverFrameFrozenDriverLaw.lean)
realizes the coupling with a product law for the frozen lower frame,
the current diagonal, and the current free shear. The frozen path
heights have exponential moments and a Gaussian upper tail in
[CrossoverFrozenShearTransferMoments.lean](NHBandPoisson/CrossoverFrozenShearTransferMoments.lean).
[CrossoverTubeProbability.lean](NHBandPoisson/CrossoverTubeProbability.lean)
passes fixed-tube integral estimates to convergence in probability
when the tube heights are tight.

[CrossoverHigherRowDriverLimit.lean](NHBandPoisson/CrossoverHigherRowDriverLimit.lean)
proves that the scaled one-correction term involving distinct
coordinates in a higher row vanishes in probability on the same
recursive driver law that generates the coupled frame. The argument
integrates the conditional bound and removes the frozen tube using
uniform transfer-height tails.
[CrossoverTwoIncidenceCorrectionLimits.lean](NHBandPoisson/CrossoverTwoIncidenceCorrectionLimits.lean)
proves convergence in probability for the remaining one-correction
and two-correction terms when the third factor is a square-integrable
coordinate outside the row being switched.

[CrossoverFrameCurrentShearSplit.lean](NHBandPoisson/CrossoverFrameCurrentShearSplit.lean)
splits the current shear driver from all other drivers while
preserving the recursive product law.
[CrossoverFrameHybridRankReadout.lean](NHBandPoisson/CrossoverFrameHybridRankReadout.lean)
proves that the mixed frame with the current shear row suppressed
depends only on the other drivers.
[CrossoverOutsideShearCoordinateMoments.lean](NHBandPoisson/CrossoverOutsideShearCoordinateMoments.lean)
reuses coupled-frame moments for this actual outside coordinate.
[CrossoverFrameDriverShearReadout.lean](NHBandPoisson/CrossoverFrameDriverShearReadout.lean)
identifies current-row readouts with the closure and free drivers
of the regression estimates.
[CrossoverTwoIncidenceDriverLimits.lean](NHBandPoisson/CrossoverTwoIncidenceDriverLimits.lean)
uses the actual outside coordinate as the third factor and proves
the one- and two-correction limits on the shared driver law.

[CrossoverTwoIncidenceMonomialSwitch.lean](NHBandPoisson/CrossoverTwoIncidenceMonomialSwitch.lean)
proves convergence in probability for the full complex monomial
difference with two factors in the current row.
[CrossoverHigherTopMonomialSwitch.lean](NHBandPoisson/CrossoverHigherTopMonomialSwitch.lean)
proves the corresponding one-incidence switch at the rank where
the two distinct higher coordinates are added.
[CrossoverDriverCubicMonomial.lean](NHBandPoisson/CrossoverDriverCubicMonomial.lean)
gives the cyclic monomial readout and carries the estimates through
permutation of factors and extension of the frame.

[CrossoverDriverCubicShearReplacement.lean](NHBandPoisson/CrossoverDriverCubicShearReplacement.lean)
proves that replacing all shear closures changes the actual scaled
cubic Taylor sum by a term vanishing in probability on the unweighted
recursive driver law. The proof sums the finite set of balanced
monomials in each row and telescopes the row replacements. The
diagonal coordinates remain closed in this comparison.

[CrossoverNormalizedCubicShearReplacement.lean](NHBandPoisson/CrossoverNormalizedCubicShearReplacement.lean)
transfers the replacement to the normalized positive quadratic law at
every fixed rank using the return-density weights.
[CrossoverDriverDiagonalMean.lean](NHBandPoisson/CrossoverDriverDiagonalMean.lean)
identifies the resulting cubic input as the unrestricted cyclic frame
with each diagonal coordinate centered by its sample mean.

[CrossoverCubicDiagonalWickProjection.lean](NHBandPoisson/CrossoverCubicDiagonalWickProjection.lean)
expresses each balanced diagonal-centered cubic monomial as a Wick
monomial plus an exact remainder. Every nonzero pairing contracts to
a diagonal coordinate. The centered pair and entry sums have second
moments bounded by a constant times the cycle length.
[CrossoverNormalizedCubicWickReplacement.lean](NHBandPoisson/CrossoverNormalizedCubicWickReplacement.lean)
combines shear replacement and diagonal centering to show that the
actual positive scaled cubic differs from the unrestricted Wick cubic
by a term vanishing in probability under the normalized quadratic law.

[CrossoverFrameWickGaussianLimit.lean](NHBandPoisson/CrossoverFrameWickGaussianLimit.lean)
proves a centered Gaussian limit for the unrestricted positive Wick
statistic at every fixed rank. The proof expands it into real
innovations, controls truncation in mean square, and applies the
independent-block central limit theorem. The limit transfers to the
unweighted recursive driver law.
[CrossoverWickBlockJointVectorCLT.lean](NHBandPoisson/CrossoverWickBlockJointVectorCLT.lean)
proves joint convergence for the independent blocks with a finite
family of orthogonal Gaussian linear scores.
[CrossoverFrameWickOpenGridProduct.lean](NHBandPoisson/CrossoverFrameWickOpenGridProduct.lean)
proves the product weak limit of the full positive Wick statistic and
all independent innovation paths at any fixed ordered time grid. It
uses the same grid marginal for all block cutoffs and takes the cutoff
to infinity using the mean-square bounds.
[CrossoverDriverWickActionFreeGridLimit.lean](NHBandPoisson/CrossoverDriverWickActionFreeGridLimit.lean)
identifies the grid marginal as independent Brownian open paths,
incorporates the cyclic filter and the critical width scaling, and
transfers the joint limit to the unweighted recursive driver law.

[CrossoverDriverWickActionFreePathLimit.lean](NHBandPoisson/CrossoverDriverWickActionFreePathLimit.lean)
extends the independence result to the full free paths in the uniform
topology. Its proof combines tightness, dyadic interpolation and a
uniform cyclic filter approximation.
[CrossoverDriverReturnWeightedReadout.lean](NHBandPoisson/CrossoverDriverReturnWeightedReadout.lean)
identifies the exact finite return-weighted readout with the normalized
quadratic driver law and proves the uniform second moment bound for
the weights. If the joint unweighted law of the Wick action, closed
path and return weight has the independent product limit, normalization
preserves that independence.

[CrossoverRankOneDriverJointCubic.lean](NHBandPoisson/CrossoverRankOneDriverJointCubic.lean)
proves the joint product limit of the actual scaled cubic and the
closed state under the normalized rank-one quadratic law.
[CrossoverClosedDriverRankStep.lean](NHBandPoisson/CrossoverClosedDriverRankStep.lean)
identifies the finite recursive step with its path-space rank map and
the product of the accumulated return density and the current row
density. [CrossoverFreeDriverPathSplit.lean](NHBandPoisson/CrossoverFreeDriverPathSplit.lean)
identifies the earlier free paths, the new diagonal, and the real
components of the new shear row on the same driver sample.

[CrossoverMarkedDriverStateLimit.lean](NHBandPoisson/CrossoverMarkedDriverStateLimit.lean)
proves convergence of the marked closed state and accumulated return
weight at every fixed rank. Its induction retains the future free
paths while closing the lower frame. The shear mesh, covariance and
terminal regression transfer the joint limit to the new frame.
[CrossoverNormalizedDriverCubicJointLimit.lean](NHBandPoisson/CrossoverNormalizedDriverCubicJointLimit.lean)
then proves that the Gaussian limit of the actual positive cubic
action is independent of the limiting closed state under the exact
normalized quadratic law. The proof uses the uniform second moments
of the return weights and the vanishing cubic replacement error.

[CrossoverPositiveLogLikelihoodLimit.lean](NHBandPoisson/CrossoverPositiveLogLikelihoodLimit.lean)
combines the centered Gaussian cubic limit, the deterministic quartic
limit and the fifth-order remainder bound. The limiting log likelihood
and closed path are independent.
[CrossoverPositiveClippedPressure.lean](NHBandPoisson/CrossoverPositiveClippedPressure.lean)
integrates the exact positive likelihood inside a sufficiently small
fixed box against each bounded continuous path test. At every finite
positive critical ratio, the limit is the Gaussian exponential moment
times the expectation of the test under the quadratic path limit.

[CrossoverPositiveDefectRelativeMass.lean](NHBandPoisson/CrossoverPositiveDefectRelativeMass.lean)
bounds the true positive mass of each prescribed defect set in additive
tangent units. The local Jensen gap pays a fixed exponential penalty
at every defect. The cone beta integral gives the one-site mass, and
the determinant comparison bounds the retained Gaussian cost per
deleted site. [CrossoverPositiveLikelihoodTail.lean](NHBandPoisson/CrossoverPositiveLikelihoodTail.lean)
sums the defect bounds and proves that the exact likelihood mass
outside each fixed positive clipping box vanishes throughout a
bounded critical-ratio window.
[CrossoverPositiveTruePressure.lean](NHBandPoisson/CrossoverPositiveTruePressure.lean)
gives the resulting unclipped pressure factor against every bounded
continuous closed-path test at positive finite critical ratios.
[CrossoverPositiveTruePathTests.lean](NHBandPoisson/CrossoverPositiveTruePathTests.lean)
deduces convergence of the positive normalizer and of the normalized
positive path tests. [CrossoverFrameWickCommonLimit.lean](NHBandPoisson/CrossoverFrameWickCommonLimit.lean)
proves that the free Wick variance depends only on rank and the limiting
bulk center.

[CrossoverCompactHeatCorrection.lean](NHBandPoisson/CrossoverCompactHeatCorrection.lean)
isolates the compact heat-kernel correction in a fixed angle chart.
The logarithmic density relative to the leading Gaussian has the
exact Weyl-energy time term and the quadratic root term. The error
is exponentially small in inverse time plus fourth order in the
angle gaps, including when eigenangles coincide.
[CrossoverCompactHeatLogLikelihood.lean](NHBandPoisson/CrossoverCompactHeatLogLikelihood.lean)
expresses the angle correction as the matrix trace quadratic and bounds
its total error over the cyclic heat chart.
[CrossoverCompactBCHQuartic.lean](NHBandPoisson/CrossoverCompactBCHQuartic.lean)
computes the squared-logarithm trace coefficient from the cubic BCH
polynomial. [CrossoverCompactBridgeProperWindow.lean](NHBandPoisson/CrossoverCompactBridgeProperWindow.lean)
extends the independent heat-step domination of proper windows to
arbitrary compact ranges of positive total time.
[CrossoverCompactLikelihoodMoments.lean](NHBandPoisson/CrossoverCompactLikelihoodMoments.lean)
bounds every fixed absolute moment of a clipped real likelihood
correction controlled by the heat-chart quadratic and quartic terms.
[CrossoverCompactGaussianFilter.lean](NHBandPoisson/CrossoverCompactGaussianFilter.lean)
identifies the scalar periodized coefficients of the compact inverse
filter. [CrossoverCompactWickInnovations.lean](NHBandPoisson/CrossoverCompactWickInnovations.lean)
uses the filter contractions to express the full cyclic cubic as
a sum of Wick triples of independent real innovations.
[CrossoverCompactWickGaussianLimit.lean](NHBandPoisson/CrossoverCompactWickGaussianLimit.lean)
proves the centered Gaussian limit for this cubic under the unrestricted
Gaussian reference. The proof bounds the removed filter lags in mean
square. [CrossoverCompactHeatGaussianDensity.lean](NHBandPoisson/CrossoverCompactHeatGaussianDensity.lean)
compares the local heat times Haar density with the flat Gaussian in
standardized Frobenius coordinates and proves pointwise convergence
of their density ratio on the shrinking step scale.
[CrossoverCompactWickBrownianPathProduct.lean](NHBandPoisson/CrossoverCompactWickBrownianPathProduct.lean)
gives the joint Gaussian-reference limit with the Brownian driver paths
in the uniform topology and proves independence. The exact Frobenius
chart rescaling and heat and Haar prefactors agree with the standard
Gaussian normalization in [CrossoverCompactHeatChartWeight.lean](NHBandPoisson/CrossoverCompactHeatChartWeight.lean).
[CrossoverCompactHeatChartLaw.lean](NHBandPoisson/CrossoverCompactHeatChartLaw.lean)
transports the exact heat-step law on the local chart to the standard
Gaussian times its density ratio. The standardized logarithm of the
actual step converges in total variation in
[CrossoverCompactHeatLogStandardLaw.lean](NHBandPoisson/CrossoverCompactHeatLogStandardLaw.lean).
[CrossoverCompactHeatChartOverlapRate.lean](NHBandPoisson/CrossoverCompactHeatChartOverlapRate.lean)
bounds the common-mass deficit by a constant times the step time.
[CrossoverCompactHeatGaussianCoupling.lean](NHBandPoisson/CrossoverCompactHeatGaussianCoupling.lean)
couples the actual compact heat step to the Gaussian exponential with
mismatch probability bounded by a constant times the step time.
[CrossoverCompactProductCouplingBound.lean](NHBandPoisson/CrossoverCompactProductCouplingBound.lean)
bounds the discrepancy of every finite product by its step discrepancies.
The product coupling in [CrossoverCompactCoupledPrefixLimit.lean](NHBandPoisson/CrossoverCompactCoupledPrefixLimit.lean)
controls the discrepancy uniformly over all prefixes when the total time
stays bounded. [CrossoverCompactCubicCouplingBound.lean](NHBandPoisson/CrossoverCompactCubicCouplingBound.lean)
bounds the effect of replacing inputs to the compact linear filter
on the cyclic cubic.
[CrossoverCompactCubicSparseReplacement.lean](NHBandPoisson/CrossoverCompactCubicSparseReplacement.lean)
gives a bound proportional to the number of replaced increments,
uniform across the ring length on each fixed bulk interval.
[CrossoverCompactFreeHeatCubicCoupling.lean](NHBandPoisson/CrossoverCompactFreeHeatCubicCoupling.lean)
uses the same coupling for the scaled linear-filter cubic and for all
free unitary prefixes. The cubic discrepancy tends to zero in probability.
[CrossoverCompactCubicNormalization.lean](NHBandPoisson/CrossoverCompactCubicNormalization.lean)
identifies the Gaussian cubic exactly with the normalized Wick score
times the square root of the length-to-width ratio.
[CrossoverCompactFreeHeatCubicLimit.lean](NHBandPoisson/CrossoverCompactFreeHeatCubicLimit.lean)
proves the Gaussian cubic limit under the actual free compact heat steps.
[CrossoverCharacteristicLinearCancellation.lean](NHBandPoisson/CrossoverCharacteristicLinearCancellation.lean)
bounds the characteristic covariance of a centered mark and a
smooth observation when the mark is orthogonal to its linear term.

[CrossoverUnitaryBlockLinearization.lean](NHBandPoisson/CrossoverUnitaryBlockLinearization.lean)
bounds the quadratic remainder of an ordered block of Gaussian
unitary steps. [CrossoverCompactWickUnitaryBlock.lean](NHBandPoisson/CrossoverCompactWickUnitaryBlock.lean)
uses Wick orthogonality to bound the characteristic covariance with
unitary representations. The bound sums over independent blocks in
[CrossoverCompactWickUnitaryProduct.lean](NHBandPoisson/CrossoverCompactWickUnitaryProduct.lean).
Stone-Weierstrass extends the resulting vanishing covariance to
every continuous function of the product over complete independent
blocks in [CrossoverCompactWickUnitaryTests.lean](NHBandPoisson/CrossoverCompactWickUnitaryTests.lean).

The cyclic score and ordered product have exact readouts in the
same complete blocks in [CrossoverGaussianUnitaryCompleteBlocks.lean](NHBandPoisson/CrossoverGaussianUnitaryCompleteBlocks.lean).
The incomplete final block has vanishing mean displacement and the
omitted cyclic Wick terms have vanishing mean-square error as the
retained ranges grow. [CrossoverCompactWickGaussianEndpoint.lean](NHBandPoisson/CrossoverCompactWickGaussianEndpoint.lean)
checks vanishing covariance for the untruncated Wick phase and
every continuous endpoint test. The actual free compact heat step
law has the same endpoint factorization by
[CrossoverCompactFreeHeatCubicEndpoint.lean](NHBandPoisson/CrossoverCompactFreeHeatCubicEndpoint.lean).
[CrossoverCompactFreeHeatEndpointLaw.lean](NHBandPoisson/CrossoverCompactFreeHeatEndpointLaw.lean)
identifies the endpoint marginal and proves total variation
continuity of the heat laws at positive times.
[CrossoverCompactFreeHeatCubicJointEndpoint.lean](NHBandPoisson/CrossoverCompactFreeHeatCubicJointEndpoint.lean)
gives joint weak convergence of the actual free heat endpoint and
the full scaled cyclic linear-filter cubic to the product of their
heat and Gaussian laws at the positive critical ratio.

[CrossoverRetainedWickGaussianBlockGrid.lean](NHBandPoisson/CrossoverRetainedWickGaussianBlockGrid.lean)
checks factorization of the truncated cubic against continuous
tests of a finite grid of unitary products on block boundaries.
[CrossoverCompactWickGaussianGrid.lean](NHBandPoisson/CrossoverCompactWickGaussianGrid.lean)
removes the truncation and moves each observation to its original
lattice time. The common coupling of all prefixes and the cubic
carries the result to the actual free compact heat walk in
[CrossoverCompactFreeHeatCubicGrid.lean](NHBandPoisson/CrossoverCompactFreeHeatCubicGrid.lean).
[CrossoverCompactFreeHeatCubicJointGrid.lean](NHBandPoisson/CrossoverCompactFreeHeatCubicJointGrid.lean)
proves joint weak convergence to the Gaussian cubic limit and an
independent free compact heat walk sampled at that same grid. The
grid law uses the limiting heat durations, with a point mass at
the identity for a repeated observation time.

[CrossoverCompactBridgePrefixIntegral.lean](NHBandPoisson/CrossoverCompactBridgePrefixIntegral.lean)
gives the exact change of measure from free heat steps to a proper
bridge prefix. The density is the return kernel at the inverse of the
prefix endpoint divided by the full-time return kernel at the identity.
[CrossoverCompactBridgePrefixCubicGrid.lean](NHBandPoisson/CrossoverCompactBridgePrefixCubicGrid.lean)
shows that this return weight preserves asymptotic factorization
of the prefix cubic against continuous tests on any fixed grid
in the prefix. Its characteristic function agrees asymptotically
under the bridge and free prefix laws.
[CrossoverCompactBridgePhasePrefixError.lean](NHBandPoisson/CrossoverCompactBridgePhasePrefixError.lean)
bounds the expected change in the cubic phase after a proper arc is
discarded. The estimate includes the short-window cubic variance,
the initial boundary of the shorter ring, and the geometric lag tails.
[CrossoverCompactBridgePhasePrefixLimit.lean](NHBandPoisson/CrossoverCompactBridgePhasePrefixLimit.lean)
shows that the limiting error is bounded by a constant times the
square root of the discarded diffusion time. The rounding difference
between the original grid and the grid on the retained prefix vanishes
in continuous tests by
[CrossoverCompactBridgePrefixGridDisplacement.lean](NHBandPoisson/CrossoverCompactBridgePrefixGridDisplacement.lean).
[CrossoverCompactBridgeLogCutoff.lean](NHBandPoisson/CrossoverCompactBridgeLogCutoff.lean)
checks that any two fixed clipped logs agree on the entire bridge
with probability tending to one.
[CrossoverCompactBridgeCubicGrid.lean](NHBandPoisson/CrossoverCompactBridgeCubicGrid.lean)
restores the full cyclic cubic and proves asymptotic factorization
against any continuous test of a fixed interior grid on the actual
compact heat bridge.
[CrossoverCompactBridgeCubicCharacteristic.lean](NHBandPoisson/CrossoverCompactBridgeCubicCharacteristic.lean)
identifies the full bridge cubic characteristic function with
the free heat characteristic function in the limit.
[CrossoverCompactBridgeCubicLimit.lean](NHBandPoisson/CrossoverCompactBridgeCubicLimit.lean)
proves convergence to the same Gaussian cubic law under the
compact heat bridge for any fixed cutoff agreeing with the local
Hermitian logarithm.
[CrossoverCompactBridgeCubicJointPath.lean](NHBandPoisson/CrossoverCompactBridgeCubicJointPath.lean)
gives joint weak convergence of the full cubic and the whole
interpolated compact bridge path. The limiting cubic and bridge
are independent.
[CrossoverCompactBridgeCenteredSum.lean](NHBandPoisson/CrossoverCompactBridgeCenteredSum.lean)
bounds the second moment of a sum of one-step observables centered
under the free law by a constant times the ring length times the
one-step variance. The constant is uniform for total bridge times
in a compact subinterval of positive times.
[CrossoverCompactBridgeAdditiveConcentration.lean](NHBandPoisson/CrossoverCompactBridgeAdditiveConcentration.lean)
gives concentration in square mean for these sums when the one-step
second moment is of order $t^2$.
[CrossoverCompactHeatQuadraticGaussian.lean](NHBandPoisson/CrossoverCompactHeatQuadraticGaussian.lean)
computes the quadratic correction in standardized Frobenius
coordinates and its exact mean under the standard Gaussian law.
[CrossoverCompactBridgeHeatQuadraticLimit.lean](NHBandPoisson/CrossoverCompactBridgeHeatQuadraticLimit.lean)
shows that the sum of the quadratic terms converges in probability
to the Gaussian mean times the total diffusion time.
[CrossoverCompactBridgeHeatLogLimit.lean](NHBandPoisson/CrossoverCompactBridgeHeatLogLimit.lean)
adds the time contribution and controls the heat expansion
remainder. The full heat log ratio converges in probability to
twice the total diffusion time times the coefficient.
[CrossoverCompactBridgeMaxLog.lean](NHBandPoisson/CrossoverCompactBridgeMaxLog.lean)
gives a shrinking logarithm cutoff that contains the whole ring
with probability tending to one and makes all summed fifth-order
errors vanish at the critical scale.
[CrossoverCompactQuadraticEnergy.lean](NHBandPoisson/CrossoverCompactQuadraticEnergy.lean)
identifies the commutator quartic from the nonlinear change of
variables in the quadratic action.
[CrossoverCompactCubicTaylorRemainder.lean](NHBandPoisson/CrossoverCompactCubicTaylorRemainder.lean)
gives the corresponding quartic variation of the cubic term after
inverting the filter to second order.
[CrossoverCompactAngularQuartic.lean](NHBandPoisson/CrossoverCompactAngularQuartic.lean)
expands the local determinant and inverse-trace action to fourth
order with a uniform fifth-order remainder.
[CrossoverCompactQuarticLipschitz.lean](NHBandPoisson/CrossoverCompactQuarticLipschitz.lean)
controls changes to the fourth-order coefficient under perturbations
of the local logarithms.
[CrossoverCompactLogDetQuadratic.lean](NHBandPoisson/CrossoverCompactLogDetQuadratic.lean)
extracts the lower-order determinant quadratic with a cubic error.
[CrossoverCompactBridgeLocalSums.lean](NHBandPoisson/CrossoverCompactBridgeLocalSums.lean)
transfers the finite-memory variance bound from independent heat
steps to proper arcs of the genuine bridge.
[CrossoverCompactBridgeBlockConcentration.lean](NHBandPoisson/CrossoverCompactBridgeBlockConcentration.lean)
combines two extended arcs to show that scaled fixed-memory
scores concentrate on the full bridge around their free block means.
[CrossoverCompactActionTaylor.lean](NHBandPoisson/CrossoverCompactActionTaylor.lean)
assembles the compact cyclic action through fourth order in
the nonlinear heat chart, including the separate determinant quadratic.
[CrossoverCompactHaarCyclicFactor.lean](NHBandPoisson/CrossoverCompactHaarCyclicFactor.lean)
factors the exact product Haar Jacobian into local exponential density
ratios, linear scaling, and the determinant of one circuit through
the cyclic derivative blocks.
[CrossoverCompactHaarFeedbackLimit.lean](NHBandPoisson/CrossoverCompactHaarFeedbackLimit.lean)
shows that the log of the cyclic feedback determinant is exponentially
small in the number of sites.
[CrossoverCompactHeatChartNormalization.lean](NHBandPoisson/CrossoverCompactHeatChartNormalization.lean)
computes the Gaussian mean of the Haar log-density quadratic using
the mass-one heat kernel.
[CrossoverCompactBridgeGaussianBlockLimit.lean](NHBandPoisson/CrossoverCompactBridgeGaussianBlockLimit.lean)
gives the Gaussian mean limit for finite-memory polynomial-growth
scores on the actual heat bridge.
[CrossoverCompactBridgeHaarBlockLimit.lean](NHBandPoisson/CrossoverCompactBridgeHaarBlockLimit.lean)
evaluates that limit for the Haar quadratic and arbitrary fixed
filter weights.
[CrossoverCompactBridgeMarginalLp.lean](NHBandPoisson/CrossoverCompactBridgeMarginalLp.lean)
transfers free heat step moment bounds to every actual bridge increment.
[CrossoverCompactBridgeHaarFilterLimit.lean](NHBandPoisson/CrossoverCompactBridgeHaarFilterLimit.lean)
passes from fixed-length blocks to the full cyclic inverse filter
with fixed coefficients and gives the stationary-variance Haar limit.
[CrossoverCompactStandardFilterCoordinates.lean](NHBandPoisson/CrossoverCompactStandardFilterCoordinates.lean)
identifies the scaled standardized quadratic with the quadratic
of the physical exponential coordinates.
[CrossoverCompactBridgeHaarJacobianLimit.lean](NHBandPoisson/CrossoverCompactBridgeHaarJacobianLimit.lean)
gives the explicit limit in probability of the nonlinear cyclic
Haar Jacobian divided by the exact cyclic linear determinant.
The proof admits varying bulk parameters and uses the same clipped
logarithm for the linear approximation and the nonlinear inverse.
[CrossoverCompactBridgeAdjacentVarying.lean](NHBandPoisson/CrossoverCompactBridgeAdjacentVarying.lean)
gives the stationary Gaussian mean limit for polynomial scores
of adjacent cyclically filtered heat increments with varying coefficients.
[CrossoverCompactStandardizedQuartic.lean](NHBandPoisson/CrossoverCompactStandardizedQuartic.lean)
checks the growth, continuity, and scaling of the ordinary action
quartic in Frobenius coordinates. Its value on Hermitian increments
is real by [CrossoverCompactQuarticReality.lean](NHBandPoisson/CrossoverCompactQuarticReality.lean).
The ordinary action quartic, heat commutator correction, and fixed-rank
determinant quadratic each have a stationary Gaussian mean limit on
the actual compact bridge. Their nonlinear-to-linear replacement errors
are controlled by
[CrossoverCompactLinearCorrectionReplacement.lean](NHBandPoisson/CrossoverCompactLinearCorrectionReplacement.lean).
[CrossoverCompactWeightedTestLimit.lean](NHBandPoisson/CrossoverCompactWeightedTestLimit.lean)
transfers a deterministic log-amplitude limit and a pinned joint
phase-path limit to weighted tests using the square-moment bound.
[CrossoverCompactBridgeTruncatedVariation.lean](NHBandPoisson/CrossoverCompactBridgeTruncatedVariation.lean)
proves that the quartic inverse correction vanishes in probability
when both cyclic filters have fixed memory. Simultaneous Gaussian
transposition makes the expected score zero.
[CrossoverCompactBridgePhysicalVariation.lean](NHBandPoisson/CrossoverCompactBridgePhysicalVariation.lean)
extends the cancellation to the full nonlinear inverse correction at
critical width with varying bulk parameters. The two geometric filter
tails are controlled in first moment, and the physical scaling
restores the BCH coefficients and the square of the heat step time.
[CrossoverCompactBridgeLogLikelihoodLimit.lean](NHBandPoisson/CrossoverCompactBridgeLogLikelihoodLimit.lean)
combines the three stationary real action corrections, the nonlinear
Haar Jacobian, and the heat density correction on one compact bridge
chart. It proves the real log-amplitude limit and the convergence of
the difference between the actual phase and the linear-filter phase.
[CrossoverCompactBridgePressure.lean](NHBandPoisson/CrossoverCompactBridgePressure.lean)
proves the weighted compact bridge path-test limit for the clipped
nonlinear likelihood on the actual pinned heat bridge. The prefactor
is the exponential of the real log-amplitude limit minus half the
limiting phase variance. A chart envelope supplies the uniform second
moment of the amplitude.
[CrossoverCompactBridgeNormalizedPressure.lean](NHBandPoisson/CrossoverCompactBridgeNormalizedPressure.lean)
checks the same limit on the reconstructed angular paths and divides
by the convergent, nonzero partition integral.
[CrossoverCompactAngularBridgeIntegral.lean](NHBandPoisson/CrossoverCompactAngularBridgeIntegral.lean)
checks the exact heat-return and cyclic Jacobian prefactor for a
transported closed angular integral at positive total time.
[CrossoverCompactClosedAngularPressure.lean](NHBandPoisson/CrossoverCompactClosedAngularPressure.lean)
proves convergence of the original product-Haar integral on the
closed angular chart with a smooth cutoff. It uses the same bounded
angular reconstruction for the likelihood, Jacobian, and path tests.
[CrossoverCompactTangentReturn.lean](NHBandPoisson/CrossoverCompactTangentReturn.lean)
expresses the closed angular limit in additive tangent units. The
return factor is the Haar density times the Euclidean Gaussian scale
and the compact heat kernel at the identity.
[CrossoverPositiveUnnormalizedPressure.lean](NHBandPoisson/CrossoverPositiveUnnormalizedPressure.lean)
keeps the mass of the limiting finite quadratic reference in the
unclipped positive likelihood limit at every fixed rank.
[CrossoverCholeskyCoordinateFlows.lean](NHBandPoisson/CrossoverCholeskyCoordinateFlows.lean)
checks the normalized row shear translation and the diagonal Weyl
drift from the Cholesky volume.
[CrossoverCompactPressureTransfer.lean](NHBandPoisson/CrossoverCompactPressureTransfer.lean)
evaluates the phase expectation and gives the exponential multiplier
for weighted compact path tests.

[CrossoverGaussianPathTerminalRegression.lean](NHBandPoisson/CrossoverGaussianPathTerminalRegression.lean)
proves that the residual Gaussian path after terminal regression is
independent of its endpoint.
[CrossoverBrownianShearEndpointDensity.lean](NHBandPoisson/CrossoverBrownianShearEndpointDensity.lean)
identifies the absolute Gaussian endpoint density of a continuum shear
row and computes the return-density ratio against the flat row.
[CrossoverBrownianShearBridge.lean](NHBandPoisson/CrossoverBrownianShearBridge.lean)
disintegrates the joint path and endpoint law using a continuous
family of translated residual paths. The kernel at every given endpoint
is supported on the paths attaining that endpoint.
[CrossoverBrownianShearJointBridge.lean](NHBandPoisson/CrossoverBrownianShearJointBridge.lean)
extends the disintegration to random preceding paths and identifies the
fiber law in a joint continuum mesh limit.

[CrossoverBrownianShearReturnWeight.lean](NHBandPoisson/CrossoverBrownianShearReturnWeight.lean)
identifies the weighting in the quadratic rank step with the zero-endpoint
shear bridge multiplied by its Gaussian return density relative to
the flat row.
[CrossoverPathTerminalPinning.lean](NHBandPoisson/CrossoverPathTerminalPinning.lean)
shows that ordinary conditioning on shrinking endpoint balls converges
to the pinned shear path at their center.
[CrossoverCholeskyEulerStep.lean](NHBandPoisson/CrossoverCholeskyEulerStep.lean)
checks that the left-endpoint normalized shear updates and diagonal
updates are exactly right multiplication by the triangular increments.

[CrossoverCholeskyDiagonalDriver.lean](NHBandPoisson/CrossoverCholeskyDiagonalDriver.lean)
identifies the free diagonal path with an independent centered bridge and
Gaussian endpoint. It uses the signed Weyl drift and tracks the drift
change as the rank increases.
[CrossoverBrownianMatrixMeshInterval.lean](NHBandPoisson/CrossoverBrownianMatrixMeshInterval.lean)
computes the Gaussian law of every weighted-mesh increment.
[CrossoverClippedMeshIntegral.lean](NHBandPoisson/CrossoverClippedMeshIntegral.lean)
passes the covariance sums to interval integrals, including partial cells.
[CrossoverBrownianShearIntervalLaw.lean](NHBandPoisson/CrossoverBrownianShearIntervalLaw.lean)
identifies the Gaussian covariance of continuum shear increments on every
subinterval.
[CrossoverBrownianMatrixMeshIndependence.lean](NHBandPoisson/CrossoverBrownianMatrixMeshIndependence.lean)
proves independence of the weighted-mesh increments on disjoint intervals.
[CrossoverBrownianShearIndependentIncrements.lean](NHBandPoisson/CrossoverBrownianShearIndependentIncrements.lean)
passes that independence to the continuum shear law.

[CrossoverBrownianShearJointLimit.lean](NHBandPoisson/CrossoverBrownianShearJointLimit.lean)
keeps the canonical continuum fiber law in the joint lattice limit.
[CrossoverShearJointReadoutLaw.lean](NHBandPoisson/CrossoverShearJointReadoutLaw.lean)
identifies the resulting readout as the preceding path paired with its
shear output.
[CrossoverBrownianShearConstruction.lean](NHBandPoisson/CrossoverBrownianShearConstruction.lean)
constructs the free shear laws for continuous weights at any positive time.
[CrossoverFreeCholeskyState.lean](NHBandPoisson/CrossoverFreeCholeskyState.lean)
constructs the unpinned triangular law rank by rank with the Weyl drift.
The diagonal component has variance T/4 and each real shear driver has
variance T/2.
[CrossoverFreeCholeskyConeReadout.lean](NHBandPoisson/CrossoverFreeCholeskyConeReadout.lean)
decodes each triangular path to a positive definite path and checks its
determinant in log coordinates.
[CrossoverCyclicShearPinnedDensityLimit.lean](NHBandPoisson/CrossoverCyclicShearPinnedDensityLimit.lean)
identifies the lattice shear's weighted limit with the pinned continuum
fiber times its relative return density.
[CrossoverQuadraticProposalPinnedLimit.lean](NHBandPoisson/CrossoverQuadraticProposalPinnedLimit.lean)
passes this formula to the enlarged quadratic state used in the rank
recursion.

[CrossoverQuadraticFramePinnedKernelLimit.lean](NHBandPoisson/CrossoverQuadraticFramePinnedKernelLimit.lean)
gives the exact recursion for the finite quadratic path limit. It
multiplies the preceding rank's mass by the Gaussian return-weighted
bridge row and passes this update to the limiting finite measure.

[CrossoverQuadraticEffectiveTime.lean](NHBandPoisson/CrossoverQuadraticEffectiveTime.lean)
shows that any family of critical-width sequences with the same effective
Brownian time has a common unnormalized positive quadratic limit.
[CrossoverCholeskyDriverStart.lean](NHBandPoisson/CrossoverCholeskyDriverStart.lean)
checks the starting value of the row and diagonal drivers.
[CrossoverFreeCholeskyAnchor.lean](NHBandPoisson/CrossoverFreeCholeskyAnchor.lean)
checks that the cone path constructed from the unpinned state starts
at the identity.
[CrossoverQuadraticFrameTerminalSupport.lean](NHBandPoisson/CrossoverQuadraticFrameTerminalSupport.lean)
passes the terminal identity constraint from the finite closed tangent
paths to their continuum limit.
[CrossoverGaussianEulerJet.lean](NHBandPoisson/CrossoverGaussianEulerJet.lean)
computes the exact first- and second-order expectations of a Gaussian
Euler step with drift.
[CrossoverGaussianEulerTaylorError.lean](NHBandPoisson/CrossoverGaussianEulerTaylorError.lean)
controls the integrated cubic remainder and gives the corresponding
one-step generator limit.

[CrossoverPathTerminalBridgeFamily.lean](NHBandPoisson/CrossoverPathTerminalBridgeFamily.lean)
checks continuity of the Gaussian bridge in the weight family and the
pinned endpoint where the terminal covariance is nonsingular.
[CrossoverCholeskyTangentIsometry.lean](NHBandPoisson/CrossoverCholeskyTangentIsometry.lean)
identifies the orthonormal Frobenius coordinates for the cone metric
under the triangular tangent map.
[CrossoverCompactFrobeniusConjugation.lean](NHBandPoisson/CrossoverCompactFrobeniusConjugation.lean)
and [CrossoverCompactGaussianConjugation.lean](NHBandPoisson/CrossoverCompactGaussianConjugation.lean)
check that unitary conjugation acts orthogonally on the real Hermitian
coordinates and preserves the scalar-variance Gaussian law.
[CrossoverCompactDiagonalCommutatorMoment.lean](NHBandPoisson/CrossoverCompactDiagonalCommutatorMoment.lean)
and [CrossoverCompactGaussianCommutatorMoment.lean](NHBandPoisson/CrossoverCompactGaussianCommutatorMoment.lean)
evaluate the compact Gaussian commutator with a fixed Hermitian matrix
using the diagonal calculation and unitary invariance.
[CrossoverCompactGaussianPairCommutator.lean](NHBandPoisson/CrossoverCompactGaussianPairCommutator.lean)
evaluates the adjacent filtered pair's commutator mean at every rank.
[CrossoverCompactGaussianDetQuadraticMoment.lean](NHBandPoisson/CrossoverCompactGaussianDetQuadraticMoment.lean)
computes the determinant quadratic mean from the filtered pair covariance.
[CrossoverCompactLinearGeometryConstants.lean](NHBandPoisson/CrossoverCompactLinearGeometryConstants.lean)
substitutes both exact means into the compact real action limit.
[CrossoverCompactGaussianFourthTrace.lean](NHBandPoisson/CrossoverCompactGaussianFourthTrace.lean)
computes the fourth Hermitian Gaussian trace moment by polarizing
the independent mixed moments and the Gaussian law of the sum.
[CrossoverCompactAngularQuarticTraceExpansion.lean](NHBandPoisson/CrossoverCompactAngularQuarticTraceExpansion.lean)
expresses the adjacent ordinary quartic in terms of fourth powers and
the commutator. [CrossoverCompactGaussianQuarticMoment.lean](NHBandPoisson/CrossoverCompactGaussianQuarticMoment.lean)
evaluates its Gaussian mean for every filter and every rank.
[CrossoverCompactQuarticPressure.lean](NHBandPoisson/CrossoverCompactQuarticPressure.lean)
recovers the paper's critical ordinary quartic coefficient and
eliminates the remaining expectation in the compact real-action limit.
[CrossoverCompactCubicTensorMoment.lean](NHBandPoisson/CrossoverCompactCubicTensorMoment.lean)
computes the squared norm of the symmetric cubic trace tensor.
[CrossoverCompactCubicTemporalSum.lean](NHBandPoisson/CrossoverCompactCubicTemporalSum.lean)
sums the scalar time contractions and evaluates the critical filter factor.

[CrossoverWickCrossingPairing.lean](NHBandPoisson/CrossoverWickCrossingPairing.lean)
identifies the Wick pairing with the sum over matching permutations.
[CrossoverWickFilteredCovariance.lean](NHBandPoisson/CrossoverWickFilteredCovariance.lean)
evaluates the covariance for arbitrary finite Gaussian readouts.
[CrossoverCompactWickLocalCovariance.lean](NHBandPoisson/CrossoverCompactWickLocalCovariance.lean)
gives the exact local covariance of the signed compact cubic words.
[CrossoverCompactPeriodizedCubic.lean](NHBandPoisson/CrossoverCompactPeriodizedCubic.lean)
reduces the finite-ring scalar contraction sum to geometric sums.
[CrossoverGaussianApproximationSecondMoment.lean](NHBandPoisson/CrossoverGaussianApproximationSecondMoment.lean)
carries second moments through the independent-block approximation
used by the compact cubic central limit theorem.
[CrossoverCompactCriticalPressureConstants.lean](NHBandPoisson/CrossoverCompactCriticalPressureConstants.lean)
evaluates the paper's compact pressure combination from the explicit
Wick coefficient and the geometric terms.

[CrossoverCompactCyclicARWickVariance.lean](NHBandPoisson/CrossoverCompactCyclicARWickVariance.lean)
evaluates the limiting variance of the actual cyclic Wick score at the
critical filter. [CrossoverCompactTangentReturn.lean](NHBandPoisson/CrossoverCompactTangentReturn.lean)
carries the explicit pressure through the pinned compact path tests, with
the heat-return factor, on the smooth closed angular chart.
[CrossoverStationaryQuarticContraction.lean](NHBandPoisson/CrossoverStationaryQuarticContraction.lean)
reduces the positive-sector quartic mean to a finite sum of three Gaussian
covariance pairings with explicit critical covariances.
[CrossoverFreeCholeskyLogDet.lean](NHBandPoisson/CrossoverFreeCholeskyLogDet.lean)
computes the centered Gaussian log-determinant marginal of the unpinned
Weyl-drift cone candidate at each time.

[CrossoverPositiveFrameWickVariance.lean](NHBandPoisson/CrossoverPositiveFrameWickVariance.lean)
gives the limiting variance of the actual positive Wick score as a finite
covariance contraction. [CrossoverPositivePressureContraction.lean](NHBandPoisson/CrossoverPositivePressureContraction.lean)
carries the cubic and quartic contractions into the limit of the exact
positive likelihood against bounded closed-path tests.
[CrossoverWickTraceSupport.lean](NHBandPoisson/CrossoverWickTraceSupport.lean)
proves the three-vertex support bound for paired trace walks and the
associated binomial count. [CrossoverRankThreePressure.lean](NHBandPoisson/CrossoverRankThreePressure.lean)
derives the rank polynomial from the three finite-rank evaluations.
[CrossoverCholeskyRightShearVolume.lean](NHBandPoisson/CrossoverCholeskyRightShearVolume.lean)
computes the real Jacobian of right shear translation in log Cholesky coordinates.

[CrossoverPositiveTraceWalkReadout.lean](NHBandPoisson/CrossoverPositiveTraceWalkReadout.lean)
expands the actual positive chart coefficients into closed trace walks.
[CrossoverPositiveQuarticRankPattern.lean](NHBandPoisson/CrossoverPositiveQuarticRankPattern.lean)
proves the binomial rank formula for the critical quartic contraction.
[CrossoverPositiveQuarticArithmeticSound.lean](NHBandPoisson/CrossoverPositiveQuarticArithmeticSound.lean)
identifies that contraction with exact arithmetic in the quadratic algebra
generated by the critical square root.

[CrossoverPositiveCubicWalkVariance.lean](NHBandPoisson/CrossoverPositiveCubicWalkVariance.lean)
identifies the actual critical cubic Wick variance with the paired trace
walks. [CrossoverPositiveCubicRankPattern.lean](NHBandPoisson/CrossoverPositiveCubicRankPattern.lean)
proves its binomial rank formula.
[CrossoverPositivePressureRankReduction.lean](NHBandPoisson/CrossoverPositivePressureRankReduction.lean)
reduces the explicit critical positive pressure to three finite-rank
pressure evaluations.

[CrossoverCholeskyEulerAxes.lean](NHBandPoisson/CrossoverCholeskyEulerAxes.lean)
identifies the single-coordinate increments with the diagonal and shear
flows. [CrossoverCholeskyEulerGenerator.lean](NHBandPoisson/CrossoverCholeskyEulerGenerator.lean)
computes their volume derivatives and proves the Gaussian Euler generator
limit on tests with a globally bounded cubic Taylor remainder.

[CrossoverPositiveRankOneQuartic.lean](NHBandPoisson/CrossoverPositiveRankOneQuartic.lean)
verifies the rank-one quartic mean in Lean's kernel.
[CrossoverPositiveQuarticSparseArithmetic.lean](NHBandPoisson/CrossoverPositiveQuarticSparseArithmetic.lean)
certifies the reduction that collects repeated words and keeps the
words compatible with each closed walk before evaluating its Wick pairs.

[CrossoverPositiveDirectWordCoefficient.lean](NHBandPoisson/CrossoverPositiveDirectWordCoefficient.lean)
computes each critical coefficient by prefix and suffix convolution.
[CrossoverPositiveQuarticDirectArithmetic.lean](NHBandPoisson/CrossoverPositiveQuarticDirectArithmetic.lean)
uses sixteen possible words for each quartic walk.
[CrossoverPositiveCubicArithmetic.lean](NHBandPoisson/CrossoverPositiveCubicArithmetic.lean)
evaluates the cubic Wick crossing contractions in the same quadratic
rational algebra. [CrossoverPositivePressureArithmetic.lean](NHBandPoisson/CrossoverPositivePressureArithmetic.lean)
combines both evaluations and isolates the three arithmetic identities
needed to recover the closed positive pressure.

[CrossoverCholeskyCommonScale.lean](NHBandPoisson/CrossoverCholeskyCommonScale.lean)
shows that common diagonal path shifts preserve the shear integrands,
commute with row extension, and leave the marked cone conjugation
unchanged.

[CrossoverCholeskyIndependentDiagPaths.lean](NHBandPoisson/CrossoverCholeskyIndependentDiagPaths.lean)
gives the exact product law of the log diagonal histories in the free
cone candidate. [CrossoverCholeskyScaleFiber.lean](NHBandPoisson/CrossoverCholeskyScaleFiber.lean)
shows that the same scalar shift leaves the Gaussian shear law and its
endpoint density factor unchanged.
[CrossoverCholeskyUnitDeterminant.lean](NHBandPoisson/CrossoverCholeskyUnitDeterminant.lean)
identifies the determinant-one path obtained by subtracting the mean log
diagonal. [CrossoverCholeskyAxisJet.lean](NHBandPoisson/CrossoverCholeskyAxisJet.lean)
reads the local Gaussian Euler generator from symmetric coordinate differences.
[CrossoverConeRadialCenter.lean](NHBandPoisson/CrossoverConeRadialCenter.lean)
separates the mean log eigenvalue in the continuous radial heat expression.

[CrossoverPositiveNonemptyWordProduct.lean](NHBandPoisson/CrossoverPositiveNonemptyWordProduct.lean)
removes empty word factors from the evaluation of Gram perturbation powers.
[CrossoverPositiveCubicCrossingCache.lean](NHBandPoisson/CrossoverPositiveCubicCrossingCache.lean)
separates the rational component matches from the site-dependent time
lags. The executable calculation returns the exact first three pressure
values. [CrossoverPositiveRankOnePressure.lean](NHBandPoisson/CrossoverPositiveRankOnePressure.lean)
and [CrossoverPositiveRankTwoPressure.lean](NHBandPoisson/CrossoverPositiveRankTwoPressure.lean)
verify the first two values in Lean's kernel.
[CrossoverPositiveRankThreePressure.lean](NHBandPoisson/CrossoverPositiveRankThreePressure.lean)
verifies the third value by grouping the trace walks into small blocks
and proves the closed critical positive pressure at every fixed rank.

[CrossoverFrameCommonScale.lean](NHBandPoisson/CrossoverFrameCommonScale.lean)
shows that a constant positive rescaling cancels in the mean-normalized
frame and that the source exponent is invariant under scalar rescaling
of the normalized frame.
[CrossoverFreeCholeskyLogDetPath.lean](NHBandPoisson/CrossoverFreeCholeskyLogDetPath.lean)
identifies the full log-determinant path law of the free Weyl-drift
Cholesky state as Brownian motion with variance parameter equal to
the rank times the cone time.

[CrossoverCholeskyDiagonalCenter.lean](NHBandPoisson/CrossoverCholeskyDiagonalCenter.lean)
proves that the common scalar mode is independent of the centered
log diagonal paths in the free state. [CrossoverCholeskyRowScale.lean](NHBandPoisson/CrossoverCholeskyRowScale.lean)
shows that common rescaling commutes with the conditional pinned row kernel.

[CrossoverFreeCholeskyHistoryLaw.lean](NHBandPoisson/CrossoverFreeCholeskyHistoryLaw.lean)
recovers the free law by sampling the independent log diagonal histories
first and then applying the row kernels.
[CrossoverFreeCholeskyShapeLaw.lean](NHBandPoisson/CrossoverFreeCholeskyShapeLaw.lean)
proves that the entire determinant-one free Cholesky path is independent
of the Brownian log-determinant path. The corresponding pinned cone law
has the normalized heat-bridge transitions on every finite interior mesh.

[CrossoverWeightedCholeskyLimit.lean](NHBandPoisson/CrossoverWeightedCholeskyLimit.lean)
identifies the finite cyclic quadratic limit at each fixed rank
with the recursion of conditioned Gaussian shear row kernels and
their relative return densities.
[CrossoverWeightedCholeskyShapeLaw.lean](NHBandPoisson/CrossoverWeightedCholeskyShapeLaw.lean)
factors the joint law of the log determinant and the determinant-one
Cholesky path into the scalar Brownian bridge and the weighted marginal
on determinant-one paths. The heat-law identification supplies mass one
at every rank.

[CrossoverCholeskyRowEndpointDisintegration.lean](NHBandPoisson/CrossoverCholeskyRowEndpointDisintegration.lean)
expresses the free shear row and its endpoint through the same
Gaussian bridge kernel as the weighted cyclic law.
[CrossoverWeightedCholeskyLoop.lean](NHBandPoisson/CrossoverWeightedCholeskyLoop.lean)
shows that its cone paths start and end at the identity.
[CrossoverCyclicCholeskyProductLaw.lean](NHBandPoisson/CrossoverCyclicCholeskyProductLaw.lean)
reconstructs the full path from the scalar bridge and the
determinant-one path and gives an iterated integral for any
nonnegative measurable test of the reconstructed path.

[CrossoverCholeskyEndpointDensity.lean](NHBandPoisson/CrossoverCholeskyEndpointDensity.lean)
constructs the sequential density kernel for all diagonal and
shear endpoints. Integrating it gives the free Cholesky path law.
Its value at zero is the weighted cyclic measure with the Gaussian
return factors. [CrossoverCholeskyEndpointReadout.lean](NHBandPoisson/CrossoverCholeskyEndpointReadout.lean)
gives the resulting terminal distribution by reconstruction from
those endpoint coordinates.
[CrossoverCholeskySequentialReturn.lean](NHBandPoisson/CrossoverCholeskySequentialReturn.lean)
computes the flat Frobenius calibration. Equality of the calibrated
sequential return with the cone heat return gives the mass-one identity
`crossoverWeightedCholeskyState_mass_one`.

[CrossoverConeEndpointDistribution.lean](NHBandPoisson/CrossoverConeEndpointDistribution.lean)
identifies the free cone endpoint distribution as the pushforward
of the sequential endpoint density. The zero endpoint is the cone
identity. [CrossoverCholeskyTangentVolume.lean](NHBandPoisson/CrossoverCholeskyTangentVolume.lean)
computes the determinant of the linear map from raw Cholesky tangents
to orthonormal Hermitian coordinates and verifies its action on
Lebesgue volume.

[CrossoverCyclicConeProduct.lean](NHBandPoisson/CrossoverCyclicConeProduct.lean)
reconstructs the cyclic cone law by multiplying the determinant-one
cone path by the exponentiated scalar Brownian bridge.

[CrossoverFreeConeTimeFamily.lean](NHBandPoisson/CrossoverFreeConeTimeFamily.lean)
extends the actual free cone law continuously to the identity path
at time zero. [CrossoverFreeCholeskyShearTangent.lean](NHBandPoisson/CrossoverFreeCholeskyShearTangent.lean)
identifies the rescaled terminal shear limit as the Euclidean
Gaussian tangent, and the joint row family factors at zero.
[CrossoverCholeskyEndpointMoments.lean](NHBandPoisson/CrossoverCholeskyEndpointMoments.lean)
bounds exponential log-path moments of the endpoint density kernels
uniformly over bounded diagonal endpoints and arbitrary shear endpoints.
[CrossoverCholeskyRowEndpointContinuity.lean](NHBandPoisson/CrossoverCholeskyRowEndpointContinuity.lean)
proves continuity of the mass of a single combined endpoint row.
[CrossoverCholeskyEndpointWeakContinuity.lean](NHBandPoisson/CrossoverCholeskyEndpointWeakContinuity.lean)
proves weak continuity of the finite path measures for all endpoints
and all ranks. [CrossoverCholeskyEndpointBridge.lean](NHBandPoisson/CrossoverCholeskyEndpointBridge.lean)
normalizes this family to continuous probability laws supported on
paths with the prescribed terminal state.
[CrossoverConeEndpointChart.lean](NHBandPoisson/CrossoverConeEndpointChart.lean)
proves that sequential endpoint coordinates embed measurably into
the cone and identifies the free law restricted to coordinate sets.
[CrossoverConeEndpointDensityUniqueness.lean](NHBandPoisson/CrossoverConeEndpointDensityUniqueness.lean)
shows that any continuous density representing the terminal law
in these coordinates agrees everywhere with the sequential density.
[CrossoverConeEndpointChartRange.lean](NHBandPoisson/CrossoverConeEndpointChartRange.lean)
proves that every positive Hermitian matrix has a sequential
endpoint coordinate. [CrossoverShearRightTransport.lean](NHBandPoisson/CrossoverShearRightTransport.lean)
transports the weighted shear law through right multiplication of
the weights. [CrossoverBrownianShearPathIndependence.lean](NHBandPoisson/CrossoverBrownianShearPathIndependence.lean)
proves independence of the full shear increment paths on disjoint
intervals for each fixed continuous weight path.
[CrossoverBrownianShearIntervalRescaling.lean](NHBandPoisson/CrossoverBrownianShearIntervalRescaling.lean)
identifies the full shear law on an affine subinterval at the
corresponding shorter time. [CrossoverCholeskyDiagonalIntervalRescaling.lean](NHBandPoisson/CrossoverCholeskyDiagonalIntervalRescaling.lean)
gives the same law for the diagonal log drivers with their drift.
[CrossoverCholeskyShearIntervalTransport.lean](NHBandPoisson/CrossoverCholeskyShearIntervalTransport.lean)
proves the product law for two translated shear segments conditional
on the preceding Cholesky path and the next diagonal path.
[CrossoverFreeCholeskyDisjointIntervals.lean](NHBandPoisson/CrossoverFreeCholeskyDisjointIntervals.lean)
proves independent left-translated increments with the shorter-time
path laws at every rank. [CrossoverFreeCholeskyTerminalSemigroup.lean](NHBandPoisson/CrossoverFreeCholeskyTerminalSemigroup.lean)
proves that the terminal laws compose under triangular matrix
multiplication.
[CrossoverFreeConeTerminalTransition.lean](NHBandPoisson/CrossoverFreeConeTerminalTransition.lean)
gives the corresponding congruence transition on the cone.
[CrossoverFreeCholeskyTangentCoordinates.lean](NHBandPoisson/CrossoverFreeCholeskyTangentCoordinates.lean)
identifies the joint Gaussian limit of the normalized terminal
coordinates. [CrossoverConeSmallTimeTangent.lean](NHBandPoisson/CrossoverConeSmallTimeTangent.lean)
proves convergence of the actual rescaled cone endpoint to the
Hermitian symmetrization of those coordinates.
[CrossoverConeTranslatedTangent.lean](NHBandPoisson/CrossoverConeTranslatedTangent.lean)
transports that limit by matrix congruence.
[CrossoverFreeCholeskyEndpointSemigroup.lean](NHBandPoisson/CrossoverFreeCholeskyEndpointSemigroup.lean)
constructs the Feller transition kernels on the endpoint coordinates
and proves their composition rule.
[CrossoverConeInvariantVolume.lean](NHBandPoisson/CrossoverConeInvariantVolume.lean)
proves invariance of the weighted Cholesky volume under triangular
congruence and constructs the positive, continuous free transition density
in that chart. Bridge mass one is equivalent to the density at the
identity agreeing with the calibrated radial heat return.
[CrossoverCholeskyFrameCoordinates.lean](NHBandPoisson/CrossoverCholeskyFrameCoordinates.lean)
proves exact agreement with ambient Hermitian cone volume in the
Frobenius normalization. The conversion from the original Hermitian
coordinates multiplies the volume by two per complex upper entry.
[CrossoverConeAmbientVolume.lean](NHBandPoisson/CrossoverConeAmbientVolume.lean)
proves invariance under every invertible congruence.
[CrossoverConeWeylVolume.lean](NHBandPoisson/CrossoverConeWeylVolume.lean)
proves the logarithmic Weyl integration formula with the exact radial
volume constant and unitary Haar angular integral.
[CrossoverConeHeatOrbitalLaw.lean](NHBandPoisson/CrossoverConeHeatOrbitalLaw.lean)
constructs the normalized analytic transition from the identity and proves
its absolute continuity against the ambient cone volume.
[CrossoverConeActualMatrixGenerator.lean](NHBandPoisson/CrossoverConeActualMatrixGenerator.lean)
identifies the full generator of the actual cone transition on bounded
ambient matrix tests that are locally `C³` at the starting point.
[CrossoverConeActualMarkovContinuity.lean](NHBandPoisson/CrossoverConeActualMarkovContinuity.lean)
proves that the actual cone transitions form a time-continuous Markov
semigroup, including at the identity transition at time zero.
[CrossoverConeHeatBridgeReduction.lean](NHBandPoisson/CrossoverConeHeatBridgeReduction.lean)
shows that equality with the analytic transition implies exact bridge
normalization. [CrossoverConeHeatLawIdentification.lean](NHBandPoisson/CrossoverConeHeatLawIdentification.lean)
proves equality from the identity for every positive time and rank. Its
return identity normalizes the weighted cyclic Cholesky path measure.
[CrossoverConeAmbientBridgeConditioning.lean](NHBandPoisson/CrossoverConeAmbientBridgeConditioning.lean)
identifies this path measure by conditioning the free cone path on
terminal balls about the identity and taking their radii to zero.
[CrossoverConeHeatTransitionDensity.lean](NHBandPoisson/CrossoverConeHeatTransitionDensity.lean)
gives the free transition density from every positive definite start.
[CrossoverConeFreePathHeatTransition.lean](NHBandPoisson/CrossoverConeFreePathHeatTransition.lean)
identifies the joint law at an interior time and terminal time with
that transition density.
[CrossoverConeBridgeInvariantDensity.lean](NHBandPoisson/CrossoverConeBridgeInvariantDensity.lean)
gives the invariant-volume density of the pinned cone bridge at every
interior time. [CrossoverConeHeatCongruenceSemigroup.lean](NHBandPoisson/CrossoverConeHeatCongruenceSemigroup.lean)
proves pointwise Chapman–Kolmogorov for arbitrary positive-definite
endpoints by congruence invariance.
[CrossoverConeHeatBridgeKernel.lean](NHBandPoisson/CrossoverConeHeatBridgeKernel.lean)
constructs the normalized bridge kernels with arbitrary positive-definite
endpoints and proves their time-inhomogeneous composition.
[CrossoverConeActualBridgePairKernel.lean](NHBandPoisson/CrossoverConeActualBridgePairKernel.lean)
identifies the actual pinned process at two interior times with the
two consecutive normalized heat bridge transitions.
[CrossoverConeBridgeTimeReflection.lean](NHBandPoisson/CrossoverConeBridgeTimeReflection.lean)
proves detailed balance for the heat transition and time reflection
for the one- and two-time laws of the pinned bridge.
[CrossoverConeRadialTransitionIdentification.lean](NHBandPoisson/CrossoverConeRadialTransitionIdentification.lean)
identifies the radial heat transition from every start with simple
log spectrum via an exact reciprocal-Weyl tilted Gaussian orbit.
[CrossoverConeRadialHeatTangent.lean](NHBandPoisson/CrossoverConeRadialHeatTangent.lean)
identifies the rescaled analytic radial density and proves its total
variation limit at small time.
[CrossoverConeHeatOrbitalTangent.lean](NHBandPoisson/CrossoverConeHeatOrbitalTangent.lean)
lifts the small-time limit to the orthonormal coordinates of the
ambient Hermitian tangent space, with standard Gaussian limit.
[CrossoverWeightedCholeskyReturnRanks.lean](NHBandPoisson/CrossoverWeightedCholeskyReturnRanks.lean)
proves the rank-two return identity at every positive time.

### Exact radial bridge meshes and finite centered companion integrals

`map_crossoverPinnedWeylConeBridgeLaw_radial_mesh` identifies the joint
radial law at any nonempty finite ordered mesh of interior times. The
free radial heat kernel agrees with its confluent Weyl formula at every
positive-definite start, including starts with repeated eigenvalues.
The confluent analytic chamber rows compose under the heat semigroup.

`crossoverRingArcSpatialCompanionDensity_eq_freePinnedIntegral` expresses
the exact finite centered companion density in free positive increments
and a signed angular winding integral. Regular radial moment bounds
control the determinant and integrated ordinary factor on the small
field chart. Under a uniform second-moment bound on the canonical scalar
reference, `tendsto_crossoverArcCenterCanonicalReference_moment_of_L2`
identifies the unclipped reference moment with the short-arc series.
The uniform second-moment bound is an explicit hypothesis of this
result. The compact determinant winding and its sign are continuous in
the uniform path topology.

### Path-dependent centered radial means and confluent bridges

The clipped centered reference comparison permits radial arrays that
depend measurably on both the path and the winding. It requires closeness
to one only on the retained small-increment charts. A bounded total
Gaussian-weighted second moment over windings suffices to recover the
unclipped reference limit.

The exact finite regular product separates the normalized causal
determinant, the extensive radial determinant ratio, and the integrated
ordinary radial factor. Its source-free center reference has an exact
Gaussian factorization and the physical scalar prefactor is `1 / π`.
At defect sites the radial variables can be retained while the other
radial variables are integrated exactly.

The normalized radial Doob bridge has a confluent heat row at every
positive starting matrix. The rows compose and converge in total
variation when eigenvalues merge. The compact angular winding agrees
with the sum of the decoded Hermitian traces on a closed lattice path.

### Exact companion radial readout and conditioned heat paths

The exact sitewise radial means satisfy the small-increment condition,
so the normalized companion determinant obeys the clipped centered
reference limit. The signed winding comparison also allows externally
specified likelihoods with a common second-moment bound. The exact
Gaussian test integral for the finite background and the source minor
bound connect those estimates to the original pencil. The flat-source
polynomial has factorial coefficient bounds under prescribed defect-row
perturbations. The physical weighted defect integral remains open.

The analytic Weyl bridge meshes determine a unique continuous radial
path law, realized by the pinned cone. Conditioning the free cone to
return to a shrinking terminal ball gives total variation convergence
of the entire path prefix at each strictly interior time. The decoded
compact winding phase stabilizes to the continuum determinant winding
sign along convergent paths with vanishing step traces.

### Spatial companion defects and compact winding tests

The spatial and cut companion matrices have the same diagonal radial
correction at all regular sites. Their difference therefore satisfies
the scalar defect-row support and interpolation estimates, independently
of the regular radial field. The cut base has uniform inverse row and
column sums. The physical companion retains factorial bounds at each
source degree, and summing the degrees bounds its normalized determinant.
The exact signed radial integral splits over regular and defect sites.
Integrating the unresolved radial variables against their ordinary
weights preserves Gaussian suppression in the adjacent angles.

The compact winding estimate is uniform on compact path sets near the
based loops. For weak path limits supported on those loops, a vanishing
maximum step trace in probability implies convergence in probability of
the phase error restricted to the closed-product event.

The physical pin and Jacobian are included in the absolute winding-sector
density. After integration in both increment coordinates, the centered
flat normalization leaves the two retained scalar likelihoods.
For fixed sufficiently small positive defect threshold, the total
normalized absolute mass over nonempty defect sets and admissible windings
tends to zero as the width tends to infinity. The result permits
site-dependent sources with bounded $WL(B+|w|)^2$, $L=O(W)$, and bounded
gauge modulus, where $B$ bounds the base source at every site.
[CrossoverArcCompanionDefectLimit.lean](NHBandPoisson/CrossoverArcCompanionDefectLimit.lean)

The centered flat defect scale is exactly two thirds of the physical
normalization. The same bound controls chart removal for bounded complex
tests and for the real positive part taken after angular integration.
With $WL|σ|^2=1$, the finite Schur density equals the normalized principal
angular marginal divided by $π$. Hence $π$ times the original density
differs from the regular marginal by $o(1)$ for bounded spatial profiles
and spectral shifts, bounded gauge weight and $L=O(W)$.
[CrossoverArcCompanionPhysicalChartLimit.lean](NHBandPoisson/CrossoverArcCompanionPhysicalChartLimit.lean)

On the regular chart, dividing by the current base determinant cancels
its determinant factor at each source degree. The resulting factorial
series has bounded moments of every fixed integer order under the
centered tangent Gaussian, uniformly in the lattice size and polynomial
degree when the aspect ratio and scaled source budget are bounded.
The normalized companion inherits these bounds for jointly sampled
angular increments and radial means whenever the free amplitude marginal
has this Gaussian law.
[CrossoverArcCompanionRegularMoments.lean](NHBandPoisson/CrossoverArcCompanionRegularMoments.lean)

For the centered nonlinear Gibbs amplitude law, both signs of the local
log likelihood have bounded exponential moments on a fixed increment
cube. The full Gibbs partition function relative to the tangent Gaussian
is bounded below uniformly when $L/W$ is bounded. These estimates
transfer Gaussian moment bounds to the normalized Gibbs measure with
the angular innovation included. The exact radial companion on a regular
chart consequently has uniform moments of every fixed positive integer
order, including when the radial means depend on the angular sample.
[CrossoverArcCenterGibbsCompanionMoments.lean](NHBandPoisson/CrossoverArcCenterGibbsCompanionMoments.lean)

At the microscopic source scale, every fixed positive integer moment
of the regular determinant is bounded uniformly over all winding sectors.
For each fixed winding the Gibbs probability of leaving the chart tends to
zero. These two facts remove the determinant clipping after the signed
winding sum. The resulting reference expectation has the explicit
short-arc second-moment limit for positive aspect ratio, nonzero spectral
shift, and arc fraction in $[0,1]$. The physical Schur integral also
contains the finite angular likelihood and the spatial pin.
[CrossoverArcCenterRegularReferenceMomentLimit.lean](NHBandPoisson/CrossoverArcCenterRegularReferenceMomentLimit.lean)

For a normalized microscopic source and a marked set occupying a fraction
$d$ of the ring, the physical spatial multiplier converges to
$\exp(d|w|^2)$ as the amplitude and angular increments shrink. The
estimate is uniform over the winding and over bounded spatial profiles.
[CrossoverArcSpatialMultiplierUniform.lean](NHBandPoisson/CrossoverArcSpatialMultiplierUniform.lean)

On the regular chart, the tested signed physical integral in each winding
sector equals a Gaussian expectation with the exact centered likelihood,
spatial multiplier, and determinant readout. Translation from the pinned
angular coordinates preserves volume, so this identity retains arbitrary
measurable tests in the original coordinates. Passing the remaining
centered likelihood to the limit is a separate analytic step.
[CrossoverArcRegularSpatialIntegral.lean](NHBandPoisson/CrossoverArcRegularSpatialIntegral.lean)

After normalization, summing the regular sectors gives the finite Gaussian
winding sum exactly. Under the bounded source-energy hypothesis, the
original principal-chart integral differs from this sum by a quantity
tending to zero for every sequence of unit-bounded measurable tests.
[CrossoverArcPhysicalGaussianReduction.lean](NHBandPoisson/CrossoverArcPhysicalGaussianReduction.lean)

The physical spatial multiplier can also be retained inside the centered
Gibbs reference expectation. For every family of tests with uniformly
bounded second moments its contribution to the signed winding sum
converges to that of the constant occupation factor on the regular
chart. For the actual closed-interval mark and determinant this yields
the explicit short-arc second moment, including both interval endpoints.
[CrossoverArcSpatialReferenceMoment.lean](NHBandPoisson/CrossoverArcSpatialReferenceMoment.lean)

At zero background the finite radial ratio is exactly one on the regular
chart. For each winding the actual complex background likelihood and
both physical paths converge jointly. The limiting likelihood is an
explicit exponential of two independent Gaussian scores, multiplied by
the winding sign and a positive constant common to all windings.
Every fixed positive integer moment of the chart-restricted background,
multiplied by its physical winding weight, has a summable Gaussian bound.
[CrossoverArcPhysicalBackgroundLaw.lean](NHBandPoisson/CrossoverArcPhysicalBackgroundLaw.lean)
[CrossoverArcPhysicalBackgroundWinding.lean](NHBandPoisson/CrossoverArcPhysicalBackgroundWinding.lean)

The fixed-winding convergence now includes the full finite companion
determinant jointly with its physical background. The Gaussian cubic
scores and the two Brownian paths are explicit in the limit. The
product on the regular chart has a summable, winding-weighted
second-moment bound; the proof uses fourth moments on the same
Gaussian innovation space.
[CrossoverArcPhysicalCompanionLaw.lean](NHBandPoisson/CrossoverArcPhysicalCompanionLaw.lean)
[CrossoverArcPhysicalProductMoments.lean](NHBandPoisson/CrossoverArcPhysicalProductMoments.lean)

The product of the physical background and the finite companion now
passes through integration and the full winding sum. The independent
Gaussian scores integrate to one. After multiplying by the limiting
spatial occupation factor, the result is the explicit short-arc second
moment times a positive factor common to all winding sectors. The
observable here has the spatial weight already replaced by its limit.
[CrossoverArcPhysicalContinuumMoment.lean](NHBandPoisson/CrossoverArcPhysicalContinuumMoment.lean)

At the microscopic center, the signed principal-chart companion integral
converges to a positive factor times the explicit short-arc second moment.
The proof handles the finite spatial weight, sums over all windings, and
removes the regular-chart cutoff. One positive factor works simultaneously
for all nonzero sources, arc lengths, and uniformly bounded spatial data.
[CrossoverArcPrincipalShortArcMoment.lean](NHBandPoisson/CrossoverArcPrincipalShortArcMoment.lean)

At finite width, Gaussian border duality identifies the raw signed winding
moment at a regular Schur pin with an expectation of a squared determinant.
The Haar block-mass law and the positive pinned Gamma density transfer the
sign to almost every free amplitude. Taking the positive part therefore
preserves the full principal angular integral. At the microscopic center,
the original rank-one spatial Schur density converges to the explicit
short-arc second moment multiplied by a common positive factor divided
by π. Ratios to any positive-length reference arc converge to the ratio
of the explicit moments. The absolute calibration is proved below.
[CrossoverArcPhysicalWindingPositivity.lean](NHBandPoisson/CrossoverArcPhysicalWindingPositivity.lean)
[CrossoverArcPrincipalMarginalPositivity.lean](NHBandPoisson/CrossoverArcPrincipalMarginalPositivity.lean)
[CrossoverArcPhysicalShortArcDensity.lean](NHBandPoisson/CrossoverArcPhysicalShortArcDensity.lean)

### Absolute rank-one interval density at the microscopic center

For positive limiting aspect ratio τ, every fixed complex mark w, every
interval length d in [0,1], and every uniformly bounded triangular array
of spatial sources, the central Schur density converges to
`crossoverArcShortArcSecondMoment (crossoverArcCircleHeatValue S⁻¹) S d (‖w‖^2) / Real.pi`,
where S = 3τ/2. The statement holds for the extended nonnegative density
and its real value. Evaluating the exact radial winding integral at the
constant test 1 identifies the common likelihood amplitude with π times
the normalized unmarked one-point density. Its central circular-law limit
then fixes the amplitude at 1. At zero mark the two Euler sums separate.
Their moving-path limits give exactly d/π, including the empty and full intervals.
For a fixed mark and interval, the convergence is uniform over all spatial
profiles with a common supremum bound.

The unconditional theorem is
`NHBandPoisson.tendsto_crossoverArcIntervalCenterDensity_shortArc`.
Run `lake build NHBandPoisson CircularLawProof` to check the core and
the circular-law calibration together.

[CrossoverArcCenterIntensityNormalization.lean](NHBandPoisson/CrossoverArcCenterIntensityNormalization.lean)
[CrossoverArcAbsoluteCalibration.lean](circular-law/CrossoverArcAbsoluteCalibration.lean)

### Crossover heat and short-arc endpoints

At every positive rank k the unitary heat spectrum above its constant
mode has gap k/2, attained by the determinant mode. Uniform convergence
of the heat kernel to 1 holds at this exponential rate. For a lattice
bridge, leaving closing heat time r ≥ 1 bounds the total variation
distance of the entire observed prefix from the free heat walk by
twice the time-one peak times exp(−(r−1)k/2), independently of the
mesh and prefix length. At diverging total time the compact path
bridge at any distinct interior times converges in total variation to
independent Haar matrices. The lattice block increments obey the same
limit whenever each block time and the remaining return time diverge.

With the Haar volume constant, the compact prefactor tends to 1 at
short time in every rank. In rank two, writing T = 3τ/2, it equals
T² exp(−T/4)/(2π) times
1 + 10 exp(−T) + 9 exp(−2T) + R(T). For T ≥ 1, R(T) is nonnegative
and at most the time-one rank-two heat peak times exp(−3(T−1)).

For the physical central rank-one interval density, take the finite
matrix limit at fixed aspect ratio τ first. Writing y = ‖w‖², the
small-aspect endpoint is d exp(dy)/π, uniformly in the continuum
parameters 0 ≤ d ≤ 1 and bounded y. On the large-aspect side, for
0 < d ≤ d₀ < 1/2, the relative asymptotic is
d exp(dy) sinh(d√(Ty))/(π d√(Ty)), with the quotient interpreted as 1
at zero. The limiting relative error is at most
C(d₀) d√T exp(−(1/2−d₀)²T/4), simultaneously for all y ≥ 0.
In both iterated statements the inner approximation is uniform over
spatial profiles with a fixed supremum bound.

[CrossoverCompactBridgeHaarEndpoint.lean](NHBandPoisson/CrossoverCompactBridgeHaarEndpoint.lean)
[CrossoverRankTwoHeatEndpoints.lean](NHBandPoisson/CrossoverRankTwoHeatEndpoints.lean)
[CrossoverArcPhysicalEndpoints.lean](circular-law/CrossoverArcPhysicalEndpoints.lean)

### Gaussian elimination of the rank-two Schur pin

Write the upper Schur matrix as [[z,u],[0,w]]. For a finite site Gram
F and its three-site average S, the positive cost at that site equals

    F₀₀/S₀₀ |z|² + det(F) S₀₀/(F₀₀ det(S)) |w|²
      + F₀₀ S₀₀/det(S) |u + F₀₁/F₀₀ w − S₀₁/S₀₀ z|².

Consequently at every finite positive width the microscopic positive
cost is its minimum plus A |u + a w − b z|², with A positive and all
three coefficients independent of z and w. For the continuum
mean-normalized Gram path the two shifts coincide. Its cost is exactly
|z|² + |w|² + V |w−z|² + A |u + m(w−z)|², where V is nonnegative.
Integration in u gives π/A times the exponential of minus the minimum.
An arbitrary integrable complex test of u, including a pin-dependent
determinant, is evaluated under the shifted circular Gaussian with
per-real-coordinate variance 1/(2A).

Along converging regular physical frame paths with bounded anchored
prefix and inverse, and vanishing maximal increment coordinate size,
the unnormalized finite pin densities converge in L¹ of the complex
plane with weight exp(s |u|²) for every s strictly below the continuum
pin precision A. This controls pin-dependent tests of any fixed
polynomial growth with a common growth bound along that frame sequence.
At a positive critical aspect ratio the unweighted L¹ error goes to zero
in probability under the normalized quadratic frame reference and under
the exact normalized nonlinear positive-frame measure. The comparison
uses the continuum cost on the path read out from the same finite frame.
The transfer holds in every fixed positive rank for events of vanishing
quadratic probability. It follows by bounding the square of the likelihood
on a frame chart and its absolute first moment outside that chart.

The unnormalized nonlinear positive-frame partition has a finite,
strictly positive limit at every fixed rank. In rank two the limit is
exp(τ P), where P is the positive-frame pressure at the limiting squared
bulk radius. For squared radii tending to zero the partition converges
to exp(5τ/3).
The random frame integration with unbounded determinant weights in the
full two-point intensity remains open.

[CrossoverRankTwoFiniteSchurSource.lean](NHBandPoisson/CrossoverRankTwoFiniteSchurSource.lean)
[CrossoverRankTwoSchurSource.lean](NHBandPoisson/CrossoverRankTwoSchurSource.lean)
[CrossoverRankTwoPinLimit.lean](NHBandPoisson/CrossoverRankTwoPinLimit.lean)
[CrossoverRankTwoPinProbability.lean](NHBandPoisson/CrossoverRankTwoPinProbability.lean)
[CrossoverPositiveFrameContiguity.lean](NHBandPoisson/CrossoverPositiveFrameContiguity.lean)
[CrossoverRankTwoPositivePartition.lean](NHBandPoisson/CrossoverRankTwoPositivePartition.lean)

### Wick contraction of the finite rank-two special determinant

At a fixed positive frame, the microscopic upper-pin integral of the
actual special radial factor is an explicit finite sum. Center the pin
at its conditional Gaussian mean and form its polynomial in v and
conjugate v. For precision p, the coefficient of bidegree (j,j)
contributes j! p^(−j) times that coefficient. The common factor is
π exp(−minimum cost)/p. The formula allows an arbitrary complex affine
source line and arbitrary radial and angular data.

The squared modulus has a nonnegative Gaussian moment obtained from
the polynomial times its conjugate. Beyond centered pin radius R the
integrated squared modulus is bounded by the same Schur mass times
2 exp(−p R²/2) times this polynomial moment at doubled variance. The
moment still depends on the frame, radial data and angular data.

[CrossoverSchurPinWick.lean](NHBandPoisson/CrossoverSchurPinWick.lean)
[CrossoverSchurPinDeterminantTail.lean](NHBandPoisson/CrossoverSchurPinDeterminantTail.lean)

### Two-point Schur integration at a translated bulk center

For physical bulk center s and microscopic diagonal marks z,w, the exact
finite upper-pin exponent has the same precision as at zero center. Its
center parameter gains (α−β) sqrt(W L) s, where L counts sites and α,β
are the two finite frame regression coefficients. Integrating the
canonical shifted Schur integrand itself gives a finite diagonal Wick
sum, including its Gram complement, physical radial translation and
Fourier normalization. The original physical pin variance per real
coordinate is 1/(2WP) for site precision sum P, and the remaining
normalizing factor is L/P times the triangular weight at its maximum.

At positive critical aspect ratio, for marks z and −z and bulk centers
of norm at most one, the finite and continuum conditional unnormalized
densities differ by a quantity tending to zero in probability under
both the quadratic reference and the normalized nonlinear positive
frame law. The error is measured in L¹ of the entire pin plane with
weight exp(b |u|) for every fixed real b. The finite density includes
the physical mixed bulk term. Four evaluations, at 0, 1, −1 and i,
recover the relevant Gaussian constant, precision and pin mean.

[CrossoverSchurPinBulkTranslation.lean](NHBandPoisson/CrossoverSchurPinBulkTranslation.lean)
[CrossoverSchurPinFourValues.lean](NHBandPoisson/CrossoverSchurPinFourValues.lean)
[CrossoverSchurPinBulkLimit.lean](NHBandPoisson/CrossoverSchurPinBulkLimit.lean)
[CrossoverCanonicalRankTwoWick.lean](NHBandPoisson/CrossoverCanonicalRankTwoWick.lean)

The continuum pin mass is a positive continuous function of the
frame path. Normalizing each pin removes the random mass, and the
mean conditional total variation distance then tends to zero under
the true finite frame law. Equivalently, the two joint frame–pin
measures converge to each other in total variation on each finite
frame space. One uses the physical translated pin and the other
uses the continuum pin evaluated on that same finite path readout.

[CrossoverSchurPinConditionalLaw.lean](NHBandPoisson/CrossoverSchurPinConditionalLaw.lean)
[CrossoverSchurPinAnnealedTV.lean](NHBandPoisson/CrossoverSchurPinAnnealedTV.lean)
[CrossoverSchurPinJointLaw.lean](NHBandPoisson/CrossoverSchurPinJointLaw.lean)

### A tail bound for the canonical determinant with growing matrix size

Write P for the physical Schur cost of the single upper matrix unit,
and C for the actual special matrix at the chosen base source. Under
the physical centered pin Gaussian of precision WP, the squared
determinant beyond radius R satisfies, for any η > 0,

    2 det(CC* + η² I) exp(64 l / (3 W η²) − W P R² / 2).

Here the ring has l+1 sites. The bound holds even when C is singular.
For invertible C there is also the bound with base factor |det C|²
and exponent 64(l/W)‖C⁻¹‖²/3 − W P R²/2. The argument uses the exact
Hilbert–Schmidt energy of the two diagonal source blocks and the
Gaussian regression bound. To pass to the full correlation one still
needs corresponding bounds after the other variables are integrated.

[CrossoverSchurPinDeterminantGrowth.lean](NHBandPoisson/CrossoverSchurPinDeterminantGrowth.lean)
[CrossoverSchurPinSpecialGrowth.lean](NHBandPoisson/CrossoverSchurPinSpecialGrowth.lean)
[CrossoverSchurPinGaussianGrowthTail.lean](NHBandPoisson/CrossoverSchurPinGaussianGrowthTail.lean)
[CrossoverCanonicalRankTwoPinTail.lean](NHBandPoisson/CrossoverCanonicalRankTwoPinTail.lean)
[CrossoverSchurPinRidge.lean](NHBandPoisson/CrossoverSchurPinRidge.lean)

The prefactor in the conditional determinant tail can be sharpened to
the product of max(λ, η²) over the eigenvalues λ of CC*. This leaves
all singular values above η unchanged.

At positive critical aspect ratio the normalized true positive frame
path and its normalized upper Schur pin converge jointly against every
bounded continuous test. The frame marginal is the weak limit of the
normalized quadratic reference. Given that limiting path, the upper
pin is a translated and rescaled standard circular Gaussian. Four
evaluations of the continuum cost determine its translation and scale.
For midpoint marks z and −z, this joint limit is common to every
macroscopic center sequence of eventual modulus at most one, with the
positive-frame parameters held fixed.

[CrossoverSchurPinSpectralFloor.lean](NHBandPoisson/CrossoverSchurPinSpectralFloor.lean)
[CrossoverSchurPinSampler.lean](NHBandPoisson/CrossoverSchurPinSampler.lean)
[CrossoverPositiveFramePathLaw.lean](NHBandPoisson/CrossoverPositiveFramePathLaw.lean)
[CrossoverSchurPinJointWeakLimit.lean](NHBandPoisson/CrossoverSchurPinJointWeakLimit.lean)

For a positive two-dimensional Gram matrix F, the inverse Schur precision
has Haar mean one. The same single unitary can rotate an entire Gram
path. Averaging the positive continuum source over that unitary and
integrating the upper entry over the complex plane gives at most
π exp(−|z|²−|w|²), with equality for a constant Gram path.

[CrossoverSchurPinOrbitalIntegral.lean](NHBandPoisson/CrossoverSchurPinOrbitalIntegral.lean)
[CrossoverSchurPinOrbitalPath.lean](NHBandPoisson/CrossoverSchurPinOrbitalPath.lean)
[CrossoverSchurPinOrbitalMass.lean](NHBandPoisson/CrossoverSchurPinOrbitalMass.lean)
[CrossoverSchurPinOrbitalContinuum.lean](NHBandPoisson/CrossoverSchurPinOrbitalContinuum.lean)

The marked finite Gram law is invariant under simultaneous unitary
conjugation at every rank. Under critical scaling this symmetry passes
to the mean of the positive continuum source for any matrix argument.
Consequently the limiting true positive frame law Q satisfies

    0 < E_Q ∫ exp(−C_x([z,v;0,w])) dv ≤ π exp(−|z|²−|w|²).

The upper pin v ranges over the entire complex plane. At finite ring
length L, the Haar-averaged full-plane positive mass is bounded by
π exp(G/(2L)), where G is the unmarked log determinant action. This
bound allows distinct site Grams and three-site averaged Grams.

[CrossoverPositiveFrameUnitary.lean](NHBandPoisson/CrossoverPositiveFrameUnitary.lean)
[CrossoverPositiveSourceUnitaryLimit.lean](NHBandPoisson/CrossoverPositiveSourceUnitaryLimit.lean)
[CrossoverSchurPinTruePartition.lean](NHBandPoisson/CrossoverSchurPinTruePartition.lean)
[CrossoverSchurPinMixedPrecision.lean](NHBandPoisson/CrossoverSchurPinMixedPrecision.lean)
[CrossoverSchurPinFiniteOrbitalMass.lean](NHBandPoisson/CrossoverSchurPinFiniteOrbitalMass.lean)

At zero source shift the finite annealed, unnormalized Schur pin density
converges in L¹ over the entire complex plane, at each pair of fixed
marks. The finite true frame can have any limiting parameter q < 1
within the bulk. The tail bound is uniform in both marks. It follows
from a one-width exponential-moment estimate for the unmarked action,
physical frame height tightness, and the Haar integral of the inverse
upper-pin precision.

[CrossoverPositiveFrameWidthTilt.lean](NHBandPoisson/CrossoverPositiveFrameWidthTilt.lean)
[CrossoverPositiveFrameActionLimit.lean](NHBandPoisson/CrossoverPositiveFrameActionLimit.lean)
[CrossoverTrueFrameHeightTight.lean](NHBandPoisson/CrossoverTrueFrameHeightTight.lean)
[CrossoverSchurPinPhysicalOrbitalBound.lean](NHBandPoisson/CrossoverSchurPinPhysicalOrbitalBound.lean)
[CrossoverSchurPinPhysicalTail.lean](NHBandPoisson/CrossoverSchurPinPhysicalTail.lean)
[CrossoverSchurPinTrueMassLimit.lean](NHBandPoisson/CrossoverSchurPinTrueMassLimit.lean)

At zero source shift the joint positive law of the physical frame path
and the complex pin converges against continuous tests in [0,1]. This
also holds after dividing by the full joint mass. The finite normalizers
converge to the strictly positive expectation of the path pin mass, and
the tested pin marginals converge in L¹. This preserves correlations
between a bounded path observable and the upper Schur entry.

[CrossoverSchurPinJointMass.lean](NHBandPoisson/CrossoverSchurPinJointMass.lean)

For a translated trace-free rank-two source, the finite collar estimates
now retain a positive multiple of the quadratic Schur cost under every
common unitary change of basis. Decreasing the width by one absorbs the
inverse-precision factor. The resulting pointwise sector bound already
includes the full complex pin plane and the physical bulk translation.

[CrossoverSchurPinBulkCoercivity.lean](NHBandPoisson/CrossoverSchurPinBulkCoercivity.lean)
[CrossoverSchurPinBulkOrbitalSector.lean](NHBandPoisson/CrossoverSchurPinBulkOrbitalSector.lean)

For every fixed macroscopic interior bulk center, or a sequence with
convergent squared modulus in the interior, the true frame expectation
of the translated orbital pin mass outside any fixed coordinate chart
tends to zero. The upper pin is integrated over the whole plane before
this limit. On a sufficiently small regular chart, a positive fraction
of the Gaussian cost is available and the quartic loss has bounded
exponential moments under the true frame law.

[CrossoverSchurPinBulkOffChart.lean](NHBandPoisson/CrossoverSchurPinBulkOffChart.lean)
[CrossoverSchurPinBulkMeasure.lean](NHBandPoisson/CrossoverSchurPinBulkMeasure.lean)
[CrossoverSchurPinBulkRegular.lean](NHBandPoisson/CrossoverSchurPinBulkRegular.lean)

### Joint limit at a macroscopic bulk center

Let the squared moduli of the bulk centers converge while staying a fixed
positive distance below one, and let the ring length divided by the width
converge to a positive constant. For every fixed centered microscopic
pair $z,-z$, the frame-tested pin densities converge in $L^1(\mathbb C)$.
Their total masses converge to a strictly positive continuum mass at most
$\pi\exp(-2|z|^2)$. The normalized joint frame and pin integrals converge
for every continuous test valued in $[0,1]$.

[CrossoverSchurPinBulkJointLimit.lean](NHBandPoisson/CrossoverSchurPinBulkJointLimit.lean)

### Central special determinant

At zero marks and zero base source the special matrix is off-diagonal.
The pin perturbation is block diagonal and its relative trace vanishes.
For an invertible central matrix $C$, put $g=4\|C^{-1}\|^2/3$. When
$g<W$, the Gaussian expected absolute change in its squared determinant
is bounded by
$$
 |\det C|^2\,2(e^{1/2}+1)\frac{gW}{(W-g)^2}.
$$
On a singular fiber replace $|\det C|^2$ by the product of the squared
singular values of both off-diagonal blocks, floored individually at
$\eta^2$, and take $g=4/(3\eta^2)$.

[CrossoverCanonicalPinDetError.lean](NHBandPoisson/CrossoverCanonicalPinDetError.lean)
[CrossoverCanonicalPinFloorError.lean](NHBandPoisson/CrossoverCanonicalPinFloorError.lean)

### Arbitrary spectral marks

At the exact translated Gaussian center, let $E$ be the sum of the
squared Hilbert–Schmidt norms of the diagonal blocks. Let $G$ be the
product of the two floored block masses times $\exp(2\eta^{-2}E)$.
With $g=8/(3\eta^2)<W$, the error in freezing the complex Wick sum at
its central determinant is at most
$$
 \sqrt{G}(e^{1/2}+1)\frac{gW}{(W-g)^2}.
$$
The physical integral theorem keeps the original Fourier divisor and
the triangular Gaussian prefactor.

[CrossoverCanonicalSchurIntegralFreezing.lean](NHBandPoisson/CrossoverCanonicalSchurIntegralFreezing.lean)
[CrossoverCanonicalMarkedPinError.lean](NHBandPoisson/CrossoverCanonicalMarkedPinError.lean)

### Averaging the central error over Wishart radii

At bounded aspect ratio, integration over the Gaussian pin and the
product Wishart chart $\|R_i-I\|_{\rm op}\le1$ gives an absolute
squared-determinant freezing error at most $K/W$. The constant is
uniform over frames and angular unitaries on the chart. The angular
unitaries may depend on the entire radial field.

[CrossoverCanonicalPinRadialAverage.lean](NHBandPoisson/CrossoverCanonicalPinRadialAverage.lean)

### Whole-space rank-two radial average

The absolute $K/W$ bound for the central squared determinant holds
after integrating over the entire product Wishart field. It is
uniform at bounded aspect ratio, including when the frame and
angular unitaries depend on the radial field. A compression bound
controls the floored determinant by $256\prod_i p(R_i)$ with
$p(R)=((2+\|R\|_{\mathrm{HS}}^2)/4)^8$. Its one-site expectation
is at most $\exp(C/W)$. Independence gives a bounded full product
and accounts for the large-radius contribution.

[CrossoverCanonicalPinGlobalAverage.lean](NHBandPoisson/CrossoverCanonicalPinGlobalAverage.lean)
[CrossoverSchurPinWishartPolynomial.lean](NHBandPoisson/CrossoverSchurPinWishartPolynomial.lean)

### Marked Wick average under radial translations

With bounded aspect ratio, bounded marked diagonal energy and a uniform
bound on the sum of the Hilbert–Schmidt norms of the site translations,
the complex Wick freezing error is $O(W^{-1})$ in mean over the full
product Wishart law. The spectral marks, source, translations, frame
and angular unitaries can all depend on the radial field.

[CrossoverCanonicalMarkedGlobalAverage.lean](NHBandPoisson/CrossoverCanonicalMarkedGlobalAverage.lean)

### Microscopic marks in the normalized Schur integral

For the actual Ginibre radial translation the sum of shift norms is
controlled by the microscopic mark energy and an angular inverse bound.
At bounded aspect ratio, uniform bounds on the scaled mark energy,
base diagonal Schur cost, angular inverses and the scalar prefactor
after Fourier normalization give a full product Wishart mean error
at most $K/W$ when freezing the Gaussian upper triangular entry.
The prefactor bound is a hypothesis of the normalized theorem.

[CrossoverSchurPinMicroscopicEnergy.lean](NHBandPoisson/CrossoverSchurPinMicroscopicEnergy.lean)
[CrossoverCanonicalMicroscopicPinAverage.lean](NHBandPoisson/CrossoverCanonicalMicroscopicPinAverage.lean)
[CrossoverCanonicalMicroscopicSchurAverage.lean](NHBandPoisson/CrossoverCanonicalMicroscopicSchurAverage.lean)

The angular inverse hypothesis can be replaced by the requirement that
the sum of the two adjacent unitary increments in operator norm is at
most one at each site. On this chart the inverse norm is at most $5/3$.
In the zero-mark, zero-source case the full mean squared-determinant
freezing error tends to zero along every sequence of increasing
bandwidth with eventually bounded aspect ratio and at least three sites.

[CrossoverCanonicalPinGlobalLimit.lean](NHBandPoisson/CrossoverCanonicalPinGlobalLimit.lean)

### Refined Volterra cuts and the Schur pin tail

The cycle Fourier determinant is at most $(l+1)^2(2/3)^l$ uniformly
on every fixed interior bulk disk. The reciprocal of the rank-two
Fourier factor therefore grows without bound. To control normalized
tails at critical aspect ratio, the determinant estimate must retain
its matching Fourier factor.

A greedy Volterra partition can be refined with a fixed number $b$
of equally spaced cuts. If the ring has at least $b$ sites, the
within-interval row energy is bounded by $2/b$ times the corresponding
bound using the full length. Multiplication by the sparse residual
preserves this gain in the squared Hilbert–Schmidt estimate. The
incoming off-diagonal part still factors through the refined
interval labels, so its rank is at most twice the product of the
original interval count, $b$, and the fiber dimension.

For the compressed Volterra determinant, if the ambient inverse
supplies the localized trace bound, these estimates give
$$
 |\det\,\mathrm{minor}(T+\omega E)|
 \le |\det T|\exp\{K(1+j^2)+\theta|\omega|^2\kappa^2\}
$$
for any fixed $\theta>0$, with a cut count independent of the ring
length. Here $j$ is the original interval count. The energy
$\kappa^2$ is the ring length times the squared Hilbert–Schmidt norm
of the sparse residual before Volterra multiplication.

Let $A_x$ be the conditional Gaussian precision. If the residual
energy is bounded by $b_0+c_0A_x|u|^2$ and $\theta c_0\le 1/2$,
the combined theorem controls the determinant-weighted integral
over $A_x|u|^2>R$. Its upper bound is
$$
 4\exp(\theta b_0-R/4)
 \int e^{K(1+j(x)^2)}w(x)|\det T(x)|\,d\mu(x),
$$
where $w$ is the exterior weight and $\mu$ is the exterior law.
Both the Gaussian precision and the greedy interval count may depend
on the exterior sample.
The normalized two-point limit still requires matching the
compressed determinant to the physical integral and controlling
the remaining weights under the true frame and angular laws.

[CrossoverSchurPinFourierScale.lean](NHBandPoisson/CrossoverSchurPinFourierScale.lean)
[CrossoverDeterminantGaussianReserve.lean](NHBandPoisson/CrossoverDeterminantGaussianReserve.lean)
[CrossoverRefinedVolterra.lean](NHBandPoisson/CrossoverRefinedVolterra.lean)
[CrossoverVolterraCompressedReserve.lean](NHBandPoisson/CrossoverVolterraCompressedReserve.lean)
[CrossoverSchurPinWeightedTail.lean](NHBandPoisson/CrossoverSchurPinWeightedTail.lean)
[CrossoverVolterraCompressedPinTail.lean](NHBandPoisson/CrossoverVolterraCompressedPinTail.lean)

### Full Wishart radial power moments

For each fixed natural power $m$, the single-site radial majorant
$p(R)=((2+\|R\|_{\mathrm{HS}}^2)/4)^8$ satisfies
$\mathbb E[p(R)^m]\le \exp(C_m/W)$ for $W\ge 4096(m+1)$.
Independence gives $\exp(C_m L/W)$ as an upper bound on the
corresponding full product moment over $L$ sites.

[CrossoverSchurPinWishartPowerMoments.lean](NHBandPoisson/CrossoverSchurPinWishartPowerMoments.lean)

### The physical determinant and unrestricted Schur integration

The incoming part of the cut Volterra kernel satisfies a one-step
recurrence across the refined interval starts. Keeping this recurrence
as a block of the determinant preserves the determinant because the
transition has a strictly lower block triangular part and unit
determinant. Its squared Hilbert–Schmidt cost is linear in the number of
active starts. Rescaling the two local couplings allows the residual
energy coefficient to be made arbitrarily small.

The result applies to the actual physical compression. In Fourier units
the grade polynomial has the exact normalized special determinant at
one and the existing closed scalar factor at zero. Its bound retains
the physical Jacobian, the ratio of the extensive determinant to its
flat value, and an exponent of the form
```
K (1 + j) + θ |ω|² κ².
```
Here the threshold and the number of deterministic cuts stay fixed as
the ring length increases. The coefficient θ can be chosen before the
length and for any bounded critical aspect ratio.

For every fixed bound on the aspect ratio and on the marked diagonal
energy, the physical mixed Schur term and the determinant each
consume at most one eighth of the Gaussian action. The triangular
integral over Schur energy at least r is bounded by exp(−r/4) times
the remaining frame and extensive determinant envelope. The theorem
keeps the actual Fourier divisor and the physical volume factor. At
r = 0 it bounds the entire triangular integral on the retained chart.
The bound holds for any frame with the same site Grams as the physical
frame.

The clipped true positive-frame measure has uniform fixed
exponential moments of the linear greedy count at bounded aspect ratio
once its raw normalizer is bounded below. The same transfer estimate
bounds the frame prefix and its inverse. The centered Wishart trace
and clipped Wishart operator energy have a joint exponential moment
under the full product Wishart law. A pointwise bound for the actual
extensive determinant splits its modulus into the corresponding
frame, radial and angular energies.

[CrossoverVolterraStateSpace.lean](NHBandPoisson/CrossoverVolterraStateSpace.lean)
[CrossoverVolterraLinearReserve.lean](NHBandPoisson/CrossoverVolterraLinearReserve.lean)
[CrossoverNormalizedPhysicalGrade.lean](NHBandPoisson/CrossoverNormalizedPhysicalGrade.lean)
[CrossoverPhysicalSchurEnergyTail.lean](NHBandPoisson/CrossoverPhysicalSchurEnergyTail.lean)
[CrossoverCriticalGreedyMoments.lean](NHBandPoisson/CrossoverCriticalGreedyMoments.lean)
[CrossoverCriticalRadialEnvelopeMoments.lean](NHBandPoisson/CrossoverCriticalRadialEnvelopeMoments.lean)
[CrossoverExtensivePhysicalEnvelope.lean](NHBandPoisson/CrossoverExtensivePhysicalEnvelope.lean)

### Joint moments of the normalized Schur tail

Let `M_r` be the absolute mass of the canonical triangular integral
restricted to Schur energy at least `r`. The integrand contains
the original Fourier divisor and the physical Gram frame. The inner
integral is jointly measurable in the frame, Wishart radius, and
angular variables. The product reference uses the restricted nonlinear
positive-frame law, restricted product Wishart law, and the compact
heat bridge weighted by its absolute angular likelihood. For every
fixed natural power `p` the retained cutoffs can be chosen so that

```
∫ M_r^p dP ≤ C_p exp(−pr/4)
```

The hypotheses include a positive lower bound on the raw frame mass,
upper and lower bounds on total heat time, and a bounded second moment
of the angular likelihood. Frame quartic and transfer moments and cyclic
heat-window estimates control the exponential factors with constants
independent of the ring length.

The exact normalized complex compression uses a fixed determinant
sign from the border permutation. Its change under freezing the
background inverse is bounded by a Hilbert–Schmidt term and a separate
trace term. The determinant-one recurrence for the inter-interval
Volterra part also admits this comparison with the exact exponential
trace correction.

[CrossoverCriticalAngularWindows.lean](NHBandPoisson/CrossoverCriticalAngularWindows.lean)
[CrossoverCriticalAngularEnergy.lean](NHBandPoisson/CrossoverCriticalAngularEnergy.lean)
[CrossoverCriticalFrameEnvelopeMoments.lean](NHBandPoisson/CrossoverCriticalFrameEnvelopeMoments.lean)
[GinibreCanonicalSchurIntegrand.lean](NHBandPoisson/GinibreCanonicalSchurIntegrand.lean)
[CrossoverRetainedPhysicalSchurTail.lean](NHBandPoisson/CrossoverRetainedPhysicalSchurTail.lean)
[CrossoverNormalCompressionExact.lean](NHBandPoisson/CrossoverNormalCompressionExact.lean)
[CrossoverCompressionFreeze.lean](NHBandPoisson/CrossoverCompressionFreeze.lean)

The critical-sequence version obtains the lower frame-mass and angular
second-moment hypotheses from the nonlinear frame limit and compact
chart likelihood. On the retained chart the decoded angular increments
have ordered product exactly one. Their sum of squared logarithm norms
is bounded by the total heat step energy. The complex normalized
integral can be evaluated using Fubini on this measure. Its error upon
discarding Schur energy at least `r` is bounded by the corresponding
absolute tail.

[CrossoverRetainedSchurFubini.lean](NHBandPoisson/CrossoverRetainedSchurFubini.lean)
[CrossoverRetainedAngularDecoder.lean](NHBandPoisson/CrossoverRetainedAngularDecoder.lean)
[CrossoverCriticalPhysicalSchurIntegral.lean](NHBandPoisson/CrossoverCriticalPhysicalSchurIntegral.lean)

### Rank-two marked scales and stability of the physical compression

For two fixed microscopic marks the spectral scale is the inverse
square root of the product of the ring length and width. The heat
time and decoded compact chart are chosen from the physical
parameters. The retained normalized complex integral also permits
measurable complex exterior multipliers. Finite second moments of
the Schur tail and the multiplier give absolute integrability and
the same exponential Schur truncation rate. A small exterior event
under the reference contributes at most the square root of its mass
times the second-moment bound.

The normalized physical compression has a length-uniform freezing
estimate on bounded transfer and residual-energy sets. It retains
the original unitary gauge, while the inverse comparison uses the
flat periodic background. The off-diagonal row and column sums
control the trace change from the sparse residual. A separate
estimate allows arbitrary row-supported defects of the augmented
background at the cost of one interpolation factor per damaged row.
These results retain the normalized background scale. The full
two-point limit still requires integrating the remaining defect
sectors and identifying the continuum determinant.

[CrossoverCriticalRankTwoSchur.lean](NHBandPoisson/CrossoverCriticalRankTwoSchur.lean)
[CrossoverRetainedSchurSmallEvents.lean](NHBandPoisson/CrossoverRetainedSchurSmallEvents.lean)
[CrossoverRingFrozenInverse.lean](NHBandPoisson/CrossoverRingFrozenInverse.lean)
[CrossoverPhysicalResidualFreeze.lean](NHBandPoisson/CrossoverPhysicalResidualFreeze.lean)
[CrossoverPhysicalDefectCompression.lean](NHBandPoisson/CrossoverPhysicalDefectCompression.lean)

### Full Wishart radius in the physical Schur integral

The physical special determinant at arbitrary Wishart radii satisfies
the same Schur energy envelope after comparison with the augmented
background obtained by replacing exceptional radii by the identity.
The exact grade-one identity is used without requiring the original
augmented matrix to be invertible. Each exceptional site changes only
its radial rows and pays a fixed polynomial in its radius and the
number of sites. The Fourier normalization and same-gauge determinant
ratio are retained.

The clipped radial envelope has uniform exponential moments. The
products of the polynomial costs have vanishing mass on the union of
the exceptional sites, at every bounded length-to-width ratio. Together
these yield uniform energy-tail moments under the full Wishart law on
the retained positive and angular charts, and vanishing contributions
from the radial exterior. This applies to the actual rank-two marks at
the microscopic scale and to every fixed natural moment.

The flat site-edge inverse has an exact constant spatial mode. Its
site and edge row sums are respectively ((1-|a|^2)^{-1}) and (3/2),
with vanishing cross row sums. These are the scalar coefficients for
the subsequent causal-kernel approximation.

### Microscopic variables and the translated angular insertion

The exact canonical Schur integral now uses unscaled complex microscopic
variables with the constant prefactor π to the power minus the number
of strictly triangular entries. For trace-free marks its exponent is
the exact translated positive-frame exponent. The nonlinear absolute
angular likelihood has enough square integrability to insert the
actual angular phase and the translated radial exponential. For fixed
trace-free rank-two marks this multiplier shares the full radial law
and the exponentially small Schur-energy tails, including a vanishing
second moment on the radial exterior.

Away from the causal cut and diagonal the physical regression times
its cut inverse has the exact tensor-source entry, with no approximation
of the three-site covariance. The possible discrepancy is supported
on at most four cuts per site. A quantitative estimate controls its
Hilbert–Schmidt contribution when the microscopic entries are
uniformly bounded. A separate flat-inverse trace estimate reduces
trace convergence to bounded-lag traces. The two conclusions address
different parts of the regularized determinant.

For fixed traceless microscopic rank-two marks, the exact change to translated Schur coordinates preserves the special determinant and gives the complex pinning normalization `π^(-m)`. The physical compact angular characteristic and the shifted positive radial weight, integrated against the actual positive frame law and the full Wishart radial law, furnish uniform square bounds. The actual marked special determinant is jointly absolutely integrable, so its two iterated integrals agree, and its absolute contribution from Schur energy above `r` is bounded by `C exp(-r/4)` uniformly in the critical sequence. With any multiplier satisfying the stated square bound, the error from deleting the exterior Wishart radial region is bounded by the multiplier's square norm times the exterior determinant square norm (both square-rooted). The frame and angular chart restrictions still enter these estimates.

The physical residual equals an explicit causal tensor source off the cut and causality exceptions, and the error from those exceptions has a quantitative squared Hilbert–Schmidt bound. For the flat inverse, exact zero-frequency responses are ( (1-|a|^2)^{-1} ) at sites and (3/2) at edges, with zero mixed response. A separate local trace estimate reduces trace convergence to fixed-lag block traces and a geometric lag tail.

The physical cut residual now has an exact pinned-source formula at every pair of sites, including the causality and periodic-cut exceptions. With traceless marks and triangular source, its locally transported block trace is bounded by the departures of a weighted Gram ratio and the local relative angle from the identity. In the flat gauge the upper block is unchanged and the lower block is the negative adjoint with unitary factors on both sides. The physical trace is therefore exactly the trace against the scalar flat inverse in the reindexed gauge. Both cut orientations admit the same local contraction estimate with geometric tails and the exact site and edge zero-mode factors. The finite-rank block reversal is exact, and its off-diagonal diagonal-strip correction has zero ordinary trace and an explicit squared Hilbert–Schmidt bound. The physical gauge also gives the exact positive-frame tensor factors of the two path coefficients and the scalar identity matching the Brownian time.

The frozen physical trace is bounded by a fixed-lag block trace term and an exponentially decaying lag tail. A single bound controls both transported cut blocks at each site pair, in terms of the frame and angular motions. Independently, on bounded physical frame heights the Schur energy controls each Euclidean microscopic triangular coordinate. The causal grid construction now works for any fixed internal dimension. Its exact bordered determinant is the weighted discrete Euler response, and its equal-mesh limit is the determinant of the integrated continuous response. This last result applies once the finite normal border and coefficient fields of the physical perturbation are identified.

The paired normal dimension is even, so the complex bordered determinant equals the compressed determinant with no sign. The finite gradient Jacobian cancels the edge-column Gram determinant exactly, yielding a raw bordered form that also holds at singular perturbations. The physical compression theorem exposes the paired form directly and keeps its earlier unitary-minor consequence.

The full two-cut block operator now has a Hilbert–Schmidt comparison with the flat zero modes. The actual raw normal columns have exact sitewise factors `L^(-1/2) (H_iᴴ ⊗ I)` and `L^(-1/2) (H_i⁻¹ ⊗ I)`. In the unitary gauge the two borders act independently, and the normalized raw determinant is an ordinary determinant of identity plus the gauged residual and border blocks. With constant incoming columns in the balanced ideal kernel, an exact border shear reverses the lower cut and leaves a trace-zero diagonal term. The physical residual-circle module also passed its Lake target after its numerical estimates were factored out of the matrix proof.

At grade one, the physical shifted special determinant equals the raw bordered determinant multiplied by the exact gradient scale. Division by the Fourier determinant yields precisely the factor `((2/3)(1-|a|^2))^p` times the bordered determinant divided by the flat determinant, where `p` is the tensor flavor dimension. This identity does not assume an invertible perturbed matrix. The ideal strictly causal balanced border is exactly the Euler determinant of its finite mesh coefficients.

On a balanced mesh the ideal causal bordered determinant converges to the full matrix path determinant, with the positive and inverse tensor readouts and the exact Brownian coefficient. A comparison theorem for growing meshes transfers this limit under bounded Hilbert–Schmidt norms, vanishing Hilbert–Schmidt difference and vanishing trace difference. The corresponding flat response to the incoming normal has the exact zero mode. For the physical residual the uniform microscopic and fixed-lag bounds imply a vanishing frozen trace, and the causal exception estimate preserves its scale under the unitary gauges. The exact finite normalization of the physical bordered determinant absorbs the Fourier factor into its two normal coordinates and leaves the scalar extensive determinant ratio.

The physical frame similarity is a sitewise block diagonal invertible matrix. In those coordinates the calibrated outgoing normal is exactly the positive and inverse tensor readout with coefficient L^(-1/2), and the flat zero mode of the incoming normal is exactly the constant column with the same coefficient. No invertibility of the marked special matrix is required for that calibration.

The full matrix Euler response is continuous under uniform movement of both coefficient fields. Its weighted determinant is a continuous function of the two paths and the finite determinants converge uniformly on compact families. Bounded tests of this determinant now pass through the joint shifted positive-frame and angular bridge law on the regular chart, with the exact positive source weight and the complex angular phase retained. The theorem allows the coefficient readout itself to vary with the mesh, provided it has the moving-path convergence.

The full matrix ideal test is now specialized to the normalized physical Gram matrices and closed unitary height samples. The empirical Gram normalization converges for moving paths and gives exactly the physical weights at the finite mesh sites. The finite test is the balanced causal determinant after reindexing. The corresponding regular-chart joint shifted integral converges for every bounded continuous function of this determinant.

For the physical comparison, the exact outgoing normal cancels. A squared Hilbert–Schmidt identity separates the ambient response error from the incoming normal error. The flat inverse has a dimension-independent bound for the paired incoming normal with the exact zero mode, and a dimension-independent sum of absolute values in each row. The latter, combined with the fixed bandwidth of the augmented base, bounds the ordinary trace change under inverse replacement by a vanishing factor times the microscopic entry envelope. Finally, convergence of the Schur-energy truncated integrals at all natural cutoffs alone suffices for the unrestricted Schur integral to converge, with an exponential estimate for the difference of its limit from each truncated limit.

The canonical microscopic integrand is now exactly the shifted positive weight times the extensive determinant ratio times the calibrated physical border. An exact unitary change between the canonical cone amplitude and the physical positive-root amplitude keeps the special determinant unchanged. The ambient zero-mode calculation produces the causal and anticausal physical coefficients, with the Brownian-time scalar fixed exactly. The diagonal-strip comparison transfers the ideal determinant limit through the lower-cut reversal. Fixed-lag continuity controls the flat ambient and paired normal response errors. For the actual ambient response, separate Hilbert–Schmidt errors account for cut exceptions, inverse freezing and the flat zero mode. The local radial, frame and angular chart assumptions imply the required flat inverse replacement and a vanishing actual trace.

The incoming normal response now has an operator-norm stable Hilbert–Schmidt comparison. With tracefree microscopic marks, the linear radial trace vanishes at the identity angular matrix. The remaining per-site trace error is bounded by the microscopic scale times the angular increment plus the square of that scale.

A deterministic compact-chart theorem assembles both flat response errors, the trace estimate and the cut reversal into convergence of the actual physical bordered determinant. This theorem uses explicitly stated uniform matrix bounds and local response limits. The second-order periodic log-determinant remainder also works for arbitrary fixed-dimensional site blocks, including the rank-two physical augmented blocks. Its error is the largest row increment times the total squared row increment, with a constant depending only on the block dimension and the stated norm bounds.

The flat-response bounds are now reindexed in the exact physical coordinates. The ideal border has a dimension-independent Hilbert–Schmidt bound on bounded weight families, and the cut-reversal diagonal has the additional inverse-length decay under microscopic scaling. A radial update of order L^(-1) with trace o(L^(-1)) at each site leaves the extensive determinant ratio asymptotically unchanged on the regular chart. This uses the exact flat inverse contraction, a uniform sum of absolute radial entries, and the vanishing Hilbert–Schmidt norm. The continuum Euler determinant has an exponential coefficient bound independent of its finite meshes. Weighted square moments suffice to extend bounded continuous tests to the complex determinant itself, with a quantitative clipping error.

The extensive radial comparison now applies to the marked physical base itself. When the angular inverses approach identity and L times the microscopic scale stays bounded, tracefree marks leave the ratio of the marked and markless extensive determinants tending to one. The rank-two Schur coefficient path is real-affine in the upper pin. The normalized continuum positive source exactly eliminates a planar pin against a translated circular Gaussian, with absolute integrability for every measurable observable with an exponential linear growth bound. A rescaled product Fubini theorem handles the change from the finite Schur coordinate to the microscopic pin.

The finite canonical shifted Schur integral has an exact product Fubini formula after rescaling, with the constant pi^(-m) outside the iterated integral. At the continuum level, uniformly nondegenerate Gaussian Schur costs and exponential growth of the observable give absolute integrability under a finite law of the two paths. The two integrals commute and the pin is represented by the measurable conditional sampler driven by a standard circular Gaussian.

The physical continuum determinant has a uniform exponential bound in the planar Schur pin on every compact family of positive and angular paths. Its weighted Schur integral on such a family is jointly absolutely integrable and equals the finite path measure integral of the conditional Gaussian sampler. The path-law statement applies to any finite measure restricted to the compact family.

The limiting joint contribution of the markless extensive determinant and the removal of the exterior positive-frame and angular chart regions are still needed for the full critical rank-two conclusion. The Schur energy cutoff and full Wishart radial integration have separate verified estimates.

### Markless radial trace, compact winding, and short-arc windows

The exact linear trace tilt of the product Wishart law changes its
rate from `W` to `W-a`, keeping the shape parameter fixed. Its scalar
normalizer has the fixed-aspect-ratio limit given by the flat inverse
trace coefficient. The quadratic trace of each pair of local shifted
blocks is an exact cyclic lag sum. Its coefficients have fixed-lag
limits and a uniform geometric bound, including for the pure radial
quadratic term. Averaging the full quadratic term under the coupled
fields remains open.

The finite quadratic cone law converges to the explicit pinned heat
bridge at every fixed rank. The ordered matrix meshes determine the
continuous ambient bridge. Empirical Gram normalization and the uncut
shifted positive source tests converge to the corresponding expressions
under that bridge. On the compact heat chart, the finite angular phase
can be replaced in a weighted integral by the bounded continuous
determinant winding sign test. The compact pressure limit retains
this sign for every bounded continuous path test on the regular chart.

The centered short-arc density transfers to bounded spatial profiles
on compact root windows. Rotation makes the companion bound uniform
around the mark circle. Jensen's inequality then gives the manuscript's
second factorial moment bound with arbitrarily small slack. The
zero-mark root-mass limit follows from the exact spatial Schur density.
The ordinary derivative is nonzero almost surely under the pinned
Gaussian regression, and the zero-mark border vanishes when the arc
derivative vanishes.

[`CrossoverArcWindowMassLimit.lean`](circular-law/CrossoverArcWindowMassLimit.lean)
checks that the expected root count on a compact window `D` tends to
`d * volume(D) / π` and proves the short-arc factorial moment bound for
the actual pencil.

Cyclic rotations give the same short-arc count bounds at moving starting
positions, including intervals that wrap around the ring. Independent
uniform disk shifts give a product law conditional on the matrix. Each
conditional mean has density equal to the number of unshifted roots in
the translated disk divided by its area.
[`CrossoverArcShortWindowDiscard.lean`](circular-law/CrossoverArcShortWindowDiscard.lean)
bounds the total expected number of points discarded by retaining only
singleton windows in the independently shifted arcs.

[`CrossoverArcLogarithmicPairLimit.lean`](circular-law/CrossoverArcLogarithmicPairLimit.lean)
proves the large-radius logarithmic pair bound with a bounded-support
weight on the first root. After scaling the roots by `1/M` and giving
each point mass `1/(d*M^2)`, the normalized pair bound has relative
error `√(3τ/2)/(s*M)` at kernel radius `s`.

The two-disk smoothing of the logarithmic kernel obeys the enlarged
radius bound at every nonzero separation. The proof uses Jensen's
circle average in the interior and the triangle inequality in the
outer collar. The symmetric Gaussian differences have nonnegative
quadratic energies against finite measures. Their integrated angular
average recovers the logarithmic kernel. For a positive kernel energy,
comparison with area measure on the enlarged disk gives the deterministic
bound on the squared mass discrepancy.
The smoothed logarithmic kernel has nonnegative energy for bounded
real weights on finite measures of bounded support. Its Gaussian
representation justifies the changes of integration order. The
disk-count discrepancy inequality now applies to the smoothed kernel.

[`CrossoverArcDiskVariance.lean`](circular-law/CrossoverArcDiskVariance.lean)
proves the one-disk spectral averaging bound for the actual arc pencil.
The diagonal term uses the uniform bound `1/(π δ²)` for the smoothed
kernel. The other terms use the calibrated first moment, the normalized
logarithmic pair estimate and the inner disk area.

At the manuscript's scales, disk averaging bounds the squared normalized
disk count error by `229/T^2`, uniformly over bounded sets of centers.
The conditional intensity is jointly measurable in the band matrix and
the spectral position. Its expected integrated absolute deviation on `D`
is at most `volume(D) * (d/π) * √229 / T`, and its conditional window mass
has second moment at most `volume(D)^2 * (d/π)^2 * (2 + 458/T^2)`.
[`CrossoverArcPoissonCombinedIntensity.lean`](circular-law/CrossoverArcPoissonCombinedIntensity.lean)
adds the bounds for moving arcs, allowing different lengths and profiles.
The reference density is the sum of the arc lengths divided by `π`,
and the aggregate second-moment bound scales with the sum of squared lengths.

[`CrossoverConditionalPoissonTransport.lean`](NHBandPoisson/CrossoverConditionalPoissonTransport.lean)
constructs a coupling of the sum of conditionally independent count
vectors with a fixed independent Poisson vector. Its expected count
discrepancy is bounded by the sum of squared conditional arc means,
twice the expected multiple-hit discard, and the total cellwise intensity
mismatch. The proof uses Poisson couplings that are measurable in the
conditioning variable and composes their mixed laws.

[`CrossoverArcPoissonTransport.lean`](circular-law/CrossoverArcPoissonTransport.lean)
applies the coupling to the actual independently shifted arc count
vectors in disjoint compact windows. At each sufficiently large matrix
size the target coordinates are independent Poisson variables of means
`volume(D_i)/π`. The coupling cost is bounded by the disk-intensity
terms and the short-arc factorial estimate, with arbitrarily small
matrix-limit slack. This proves the independently shifted arc comparison.

For the full-ring comparison, the cofactor trace at the two interpolation
endpoints equals the trace on the corresponding support. The zero-source
trace is linear in the mark, and the indicator of its full support
recovers the ordinary simple-root sum.

The full-ring count discrepancy is bounded by the sum of core restriction
errors and the two rim trace contributions for a disjoint lattice
partition. The endpoint traces are measurable jointly in the matrix
and the block profile.

The spatial cofactor convergence now carries a bounded continuous test of
the log-mass path. At zero microscopic displacement, the calibrated
density for a continuous location test is the integral of the
conditional Palm second moment against that test, divided by π.

The same calibration holds for bounded step marks and bounded sequences
of microscopic diagonal profiles. The mixed cofactor expectation for
separated marks has an exponential bound uniform in the profile.
[`CrossoverArcRectangleRestriction.lean`](circular-law/CrossoverArcRectangleRestriction.lean)
uses this estimate in the Cauchy–Pompeiu comparison and passes to closed
rectangular tests. The half-open lattice partition is contained cellwise
in the rotated closed arcs used for the independently shifted comparison,
with at most one additional site per arc. The shared intermediate support
keeps the chosen core away from the sites removed during interpolation.

[`CrossoverArcPoissonBalancedTransport.lean`](circular-law/CrossoverArcPoissonBalancedTransport.lean)
gives the `T^(-1/3) (log T)^(2/3)` transport bound for the independently
shifted closed arcs with the number of arcs and shift radius from the
manuscript. The calibrated limit is stable when the average discrepancy
of the sampled marks tends to zero. This gives the rectangular core trace
bounds for the piecewise constant shifted full ring and for the rotated
closed arcs, including each arc's possible extra lattice site. The two
expected rim traces are bounded using location cutoffs near the arc ends.

[`CrossoverArcPoissonShiftedFullRingEndpoint.lean`](circular-law/CrossoverArcPoissonShiftedFullRingEndpoint.lean)
combines these estimates with the independently shifted arc coupling.
For fixed disjoint closed rectangles, the actual shifted full-ring count
law couples to independent Poisson variables at expected coordinatewise
cost bounded by a window-dependent constant times
`T^(-1/3) (log T)^(2/3)`, for every sufficiently large matrix size at
fixed large `T`. Returning from the shifted full-ring law to the
unshifted fixed-time law still needs spatial-potential invariance.
The unrestricted crossover remains incomplete.

`CrossoverArcPoissonEndpointWeakReturn` preserves the finite Poisson
rate in any weak limit of the shifted count laws. `CrossoverCountTransportClosed`
proves this by tightness of the couplings and lower semicontinuity of
the cost. `SchurFlagRingSpatialHaarCoarea` gives the exact Haar coarea
formula for ordered spectral tuples of the blockwise shifted Gaussian
ring, with the full matrix retained in the test.

`SchurFlagRingSpatialDuality` gives the finite Gaussian dual determinant for
the shifted factorial intensities. `CrossoverSpatialPinEnergy` controls
the spatial regression mean and the residual before Volterra inversion.
`CrossoverSpatialOrdinaryRadial` bounds the normalized ordinary-factor
integrals on arbitrary positive radial domains. `SchurFlagSpatialEigenprofiles`
gives continuous right block-mass profiles at distinct nodes and identifies
them with the ordered right-eigenline marks on simple matrices.
`CrossoverCountMomentDetermination` proves uniqueness of finite count laws
from the mixed factorial moments under exponential moment bounds.

For a spatial scalar potential, the exact special radial determinant
equals the physical cycle-mode determinant at arbitrary flag rank.
The radial defect estimate controls it by the clipped inverse chart,
a product over exceptional sites, and an exponential with an arbitrarily
small coefficient on the spatial pin energy.

The spatial factorial intensity has an exact canonical polar formula at
arbitrary flag rank. The joint ordinary radial measure is dominated by a
product of shifted Wishart measures. The polynomially weighted radial
defect mass tends to zero at bounded aspect ratio. At the spectral
origin, the exact special determinant has a centered bordered
representation with a source-independent trace and a quantitative
weighted comparison on the common physical chart.

`SchurFlagSpatialMarkedPolar` extends the canonical formula to arbitrary
nonnegative measurable tests of the ordered spectrum and the right
block-mass profiles. The selected roots are simple whenever they are
distinct and the complementary determinant is nonzero. The adjugate
profile then agrees with the right line in the flag. The Vandermonde and
complementary factors vanish on the excluded cases.

The exact ordinary determinant and Gaussian pin weight admit a common
logarithm on the regular chart. Its spatial difference is bounded by
an inverse-width term and the radial, angular, and smoothed Gram
deviations. The scale of the amplitude frame cancels from the lifted
residual and the pin energy. The full normalized border is uniformly
bounded in Hilbert–Schmidt norm on bounded charts at bounded aspect
ratio. An exponential Schur-energy tail bound also applies with
exceptional radial rows. The spatial comparison on the full joint
height and angular law remains open.

The centered compact comparison also bounds the product of the exact
ordinary and special determinants and the Gaussian pin weight. Its
error is controlled by inverse square-root width, inverse width, and
the three inverse deviations. A common-chart integration theorem
passes this comparison to bounded tests given bounds on the common
prefactor and the two exterior integrals.

The ordinary determinant powers retain a uniform angular penalty at
regular radial sites for arbitrary bounded spatial sources. A small
exponential charge per omitted site and the polynomial defect weight
are absorbed by the shifted Wishart tail. Replacing selected site rows
of the augmented operator with the flat rows yields a uniformly
invertible banded matrix with summable inverse rows and columns. The
ungauged difference is supported on the same exceptional sites. The
number of angular defect sites is bounded by the total angular energy
divided by the square of the deviation threshold.

The exact spatial special determinant now accepts any invertible
comparison matrix with bounded inverse row and column sums whose
difference from the physical matrix is supported on exceptional rows.
Applying this to the clipped matrix yields the finite special
determinant bound with explicit factors for those rows.

At the spectral origin the special determinant bound permits both
angular and radial defects. Each replaced site pays a polynomial cost
depending on its own radial matrix. The two costs separate. At bounded
aspect ratio an arbitrarily small share of the ordinary angular
penalty absorbs the angular polynomial, and the shifted Wishart tail
absorbs the radial cost. The determinant of the clipped reference
operator still enters the bound.

A closed unitary path can be repaired after dropping its large
increments. Each step of the repaired path differs from the
corresponding retained step by at most `π / ℒ`. The clipped determinant
is bounded by that of the repaired reference with a constant
exponential charge per replaced site and one constant independent of
the ring length.

The repaired path admits Hermitian increments whose total squared
operator norm is bounded by the original angular action and a
constant times the inverse ring length. This gives a bound for the
clipped determinant entirely in terms of the original frame and
angular energies, the clipped radial trace and deviation, and the
number of replaced sites. The centered special determinant accepts
independently chosen radial and angular defect thresholds.

The centered spatial special determinant now has a bound in the
original energies with no auxiliary determinant prefactor. The
constant charge for replacing site rows is included in the radial
and angular polynomial weights already used for the exceptional
sites.

At intact sites the ordinary determinant retains the original
angular power under bounded microscopic spatial perturbations.
Damage costs are paid from the angular penalty on the damaged sites
alone. The angular action of an intact pair has an exact quadratic
part and a quartic remainder. At each damaged pair a quadratic
reserve controls either surviving endpoint. The same Gaussian
precision used for deleted coordinates now bounds the compact
angular sector, with half of the original damaged-pair penalty
still available.

The angular quartic error is integrable under the completed Gaussian
with cost exponential in `ℒ/W`, including an extra fixed quadratic
weight. The surviving-coordinate integral is bounded in the pinned
tangent units with exact Gaussian factors for the omitted coordinates.
A damaged Haar step supplies the corresponding Gaussian volume and
an exponential penalty. Cyclic rotation preserves the closed Haar
integral, so the cut can be placed at a damaged step.

The retained angular coordinates have the exact Haar density in
Frobenius coordinates, with a quadratic bound on its logarithmic
correction. Every removed increment is incident to two damaged
pairs. Cutting the closing increment separates the remaining
damaged and retained Haar coordinates. Their volume comparison
cancels the independent Gaussian factors on removed coordinates
and keeps the polynomial cost of the closing step explicit.

The exact compact angular weight, on a prescribed angular defect
sector containing the closing increment, has a finite integral bound
in the pinned tangent normalization. The bound keeps the exponential
gain for the closing defect and for each removed free increment.

Cyclic rotation makes the sector estimate apply to each nonempty
defect set. Their sum bounds the mass of the exact ordinary compact
angular determinant on the bad-step event. At bounded aspect ratio
this mass tends to zero in pinned tangent Gaussian units.

The angular sector estimate permits an individual lower energy
cutoff at each removed step and a fixed quadratic energy insertion.
An intact step removed because of a radial defect can use cutoff
zero. Its Haar volume still cancels its Gaussian volume, and the
tangent-normalized bound charges only the specified energy cutoffs.

The spatial ordinary determinant and both radial and angular defect
costs are bounded pointwise by the shifted Wishart factor times the
cut compact angular envelope. The conditional angular bound separates
the radial-defect term from the exponentially small sum over angular
defects. In the shifted Wishart product law the mixed envelope has
vanishing normalized mass on the union of the two defect events.

The exact shifted Wishart product density connects the mixed defect
envelope to the original ordinary determinant integral. With bounded
microscopic sources, the normalized absolute ordinary contribution
with the defect polynomial and a fixed angular energy insertion
tends to zero. The shifted Wishart law also has uniform exponential
moments for its clipped radial trace and operator energy.

The defect limit accepts square-integrable radial weights. In
particular it accepts the clipped trace and operator-energy insertion
from the exact spatial special determinant estimate. At fixed frame
and strict Schur data, the absolute joint ordinary and special
determinant defect integral is bounded by this weighted defect mass
times the explicit frame factor.

The exact pin weight absorbs the strict Schur part of the joint
defect envelope. The remaining frame factor has a bounded moment
on the retained positive-frame chart in the aspect range covered by
the true tangent moment theorem. In that range the joint absolute
radial and angular defect contribution tends to zero on this chart,
also under frame likelihoods with bounded second moments.

The augmented row replacement inverse now requires small positive
increments only near retained rows. It permits large positive
increments at exceptional neighborhoods.

At every positive finite limiting aspect ratio, the normalized true frame
on the retained chart controls the full defect Schur envelope. The proof
uses the positive limit of the true normalizer and a linear greedy-count
moment. Thus the strictly integrated physical radial-angular defect
contribution tends to zero in the centered spatial scaling at that aspect
ratio, including frame insertions with bounded second moment.

The local covariance in a defective positive row is bounded below by
one third of the identity. The gauged augmented entry has a polynomial
bound in the neighboring positive increments and its own radial matrix.
After replacing the exceptional rows, the inverse remains summable in
both indices even after undoing the unitary gauge.

The row replacement product now has a polynomial upper bound even when
a positive increment is large. For the Volterra state recurrence, a
scaling at exceptional endpoints controls both the input and transition
energies. The compressed determinant tracks the cost of that scaling
as an explicit product. Both directions of a positive increment are
bounded by an exponential of its site cost. A fixed width shift absorbs
fixed exponential powers of these costs in the closed Haar weight, and
the tangent partition changes by a bounded factor at bounded aspect.

Adding a Volterra cut after a failed positive transfer creates at most
one new active start. The compressed determinant keeps an arbitrarily
small quadratic reserve for the source under this refinement, with an
explicit polynomial cost from the exceptional state scaling. In tangent
units, positive defect mass tends to zero after insertion of fixed
powers of the width and exponential site costs per failure.

The scaled state recurrence now bounds the sparse residual of the
exact physical spatial special determinant with positive failures.
Cutting a positive increment affects only its local rows. The remaining
linear trace is controlled by the costs of the deleted increments, so
the repaired comparison determinant retains the radial trace and the
quadratic energies of the surviving frame. The positive factors from
row interpolation also reduce to a fixed exponential of the deleted
site costs.
