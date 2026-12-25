module

public import NHBandPoisson.RectangleCountTraceComparison

/-! The rectangular contour and its perimeter factor. -/

@[expose] public section

namespace NHBandPoisson

noncomputable def SpectralCountRegion.rectangle (a b c d : ℝ)
    (hab : a≤b) (hcd : c≤d) : SpectralCountRegion where
  interior := planarRectangle a b c d
  boundary := planarRectangleBoundary a b c d
  factor := ((b-a)+(d-c))/Real.pi
  factor_nonneg := div_nonneg (add_nonneg (sub_nonneg.mpr hab) (sub_nonneg.mpr hcd)) Real.pi_pos.le
  measurable_interior := measurableSet_planarRectangle a b c d
  measurable_boundary := measurableSet_planarRectangleBoundary a b c d
  volume_boundary := volume_planarRectangleBoundary hab hcd
  trace_bound := by
    intro I J Ω hI hJ hΩ W μ hFinite sizes sizes' A B hA hB C hC
    exact lintegral_abs_boxFamilyRectangleCount_sub_le_of_trace μ sizes sizes' A B hA hB hab hcd hC

end NHBandPoisson
