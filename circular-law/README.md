# Poisson limits and bulk density

In *BandColumn_expanded*, [PoissonFullRange.lean](PoissonFullRange.lean)
proves Theorems 1.2, 1.3 and 1.8(c). The core results are
`NHBandPoisson.expanded_theorem1_2`, `NHBandPoisson.expanded_theorem1_3`
and `NHBandPoisson.expanded_theorem1_8c`. The full range is
$W/\sqrt{N}\to0$. See the [project overview](../README.md) for the
normalizations and build commands.

## Earlier numbering and circular-law estimates

`ReferenceRingRadialTail.lean` proves
`NHBandPoisson.exists_bulkMeanDensityLimit_lower`, the positive lower
bound in Theorem 1.4. Its reference rings have `W²` blocks and `W³`
sites. The exact Gaussian law is preserved when the sites are reindexed
as a finite interval. A bounded Lipschitz test supported outside the bulk
circle transfers mean circular convergence to a lower bound on the
expected fraction of eigenvalues outside that circle.

`GaussianDiffusePotential.lean` combines the Gaussian determinant
estimate with the permanent calibration from the existing
`PeriodicBands` and `EllipticLaw` Lean projects. The extension uses their
checked declarations for doubly stochastic variance profiles with
vanishing maximum variance.

`ReferenceRingCircularLaw.lean` also verifies mean bounded Lipschitz
convergence for any sequence of periodic Gaussian rings whose block
width tends to infinity. `ReferenceRingRadialTail.lean` transfers
this result to tests of the expected empirical spectral measure
of the matrix law. The number of ring blocks may vary independently
provided there are at least three blocks.

`ReferenceRingRadialTail.lean` proves `NHBandPoisson.theorem16_1` for
the finite positive crossover ratio `τ`. The result gives absolute
intensity convergence at moving bulk sources and weak convergence of
the normalized Palm law of the actual right-eigenline mass profile.

`PoissonWithCircularLower.lean` proves
`NHBandPoisson.theorem1_4 : Theorem1_4`. It combines the density lower
bound with the width-uniform second inverse-mark bounds proved in the
core project. The statement includes the uniform Laplace-functional
limit throughout each closed bulk disk for the periodic ensemble.
`NHBandPoisson.theorem1_4_pointProcess` proves convergence in law in the
vague topology for every sequence of bulk centers.
`NHBandPoisson.theorem1_4_v64` includes the uniform growing-width density
estimate at rate `W^(-1/200)` and the Poisson limits at scale `sqrt(N)`
with intensity `1/π` for the periodic ensemble and the open chain.
`NHBandPoisson.proposition5_3_openPoisson` gives both Poisson limits for
the ordinary open chain, using the periodic density for unfolding.
`PoissonAtOrigin.lean` proves `NHBandPoisson.theorem1_4_explicitOriginScale`
for the `sqrt(N / π)` unfolding at zero and for centers approaching
zero at the rate stated in the paper.

Run `lake build CircularLawProof` from the project root to build the
extension with its bundled Lean source dependencies. Run
`lake env lean circular-law/CheckCircularProof.lean` to check the
axiom audit.

`CheckCircularProof.lean` audits the circular limit, the radial tail,
the bulk lower bound, Theorem 1.4, and Theorem 16.1. The saved audit records only Lean's standard
`propext`, `Classical.choice` and `Quot.sound` axioms.

`NHBandPoisson.proposition4_6_bulkLower` gives the positive uniform lower
bound for the limiting density and half that bound for finite rings with
at least `A * W^2 * log (2 * W)` sites.

The upper bound for the finite-size Jensen count in the bulk pair
calibration follows from Lemma 18.3 and the unconditional pin density
in Theorem 16.1. The statement concerns the logarithmic count under
the actual rank-one complementary Palm measure.
