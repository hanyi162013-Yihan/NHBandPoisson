module

public import NHBandPoisson.PoissonGeometricRealIntervalCount

/-! For the Poisson sample the eventual dyadic count equals the
number of actual nearest ties in the open segment. -/

@[expose] public section

noncomputable section

open Function Filter MeasureTheory Metric Set
open scoped Topology

namespace NHBandPoisson.PlanarPoissonSample

theorem ae_eventually_dyadicNearestSwitchCount_eq_ncard_segmentNearestTieTimes {r : ℝ} (hr : 0 < r) :
    ∀ᵐ p ∂law, ∀ᶠ n in atTop, dyadicNearestSwitchCount 0 (r : ℂ) n p = (segmentNearestTieTimes r p).ncard := by
  simpa only [Complex.ofReal_zero,segmentNearestTieTimes] using
    (ae_eventually_dyadicNearestSwitchCount_eq_ncard_nearestTieTimes_realInterval hr)

theorem ae_segmentNearestSwitchInteger_eq_ncard_segmentNearestTieTimes {r : ℝ} (hr : 0 < r) :
    ∀ᵐ p ∂law, segmentNearestSwitchInteger 0 (r : ℂ) p = (segmentNearestTieTimes r p).ncard := by
  simpa only [Complex.ofReal_zero,segmentNearestTieTimes] using
    (ae_segmentNearestSwitchInteger_eq_ncard_nearestTieTimes_realInterval hr)

end NHBandPoisson.PlanarPoissonSample
