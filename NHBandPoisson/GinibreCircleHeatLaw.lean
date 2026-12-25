module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-! The circle Brownian step law is the projection of a centered
real Gaussian. It is a symmetric probability convolution semigroup. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory
open scoped MeasureTheory NNReal

namespace NHBandPoisson

def ginibreCircleHeatLaw (T : ℝ) (t : ℝ≥0) : Measure (AddCircle T) :=
  (gaussianReal 0 t).map (QuotientAddGroup.mk' (AddSubgroup.zmultiples T))

instance ginibreCircleHeatLaw_isProbabilityMeasure (T : ℝ) (t : ℝ≥0) :
    IsProbabilityMeasure (ginibreCircleHeatLaw T t) :=
  (Measure.isProbabilityMeasure_map_iff AddCircle.measurable_mk'.aemeasurable).mpr inferInstance

@[simp] theorem ginibreCircleHeatLaw_zero (T : ℝ) : ginibreCircleHeatLaw T 0 = Measure.dirac 0 := by
  rw [ginibreCircleHeatLaw,gaussianReal_zero_var]
  change Measure.map ((↑) : ℝ → AddCircle T) (Measure.dirac 0) = _
  rw [Measure.map_dirac' AddCircle.measurable_mk']
  rfl

theorem ginibreCircleHeatLaw_conv (T : ℝ) (s t : ℝ≥0) :
    ginibreCircleHeatLaw T s ∗ ginibreCircleHeatLaw T t = ginibreCircleHeatLaw T (s+t) := by
  unfold ginibreCircleHeatLaw
  rw [← Measure.map_conv_addMonoidHom _ AddCircle.measurable_mk',gaussianReal_conv_gaussianReal,zero_add]

theorem measurePreserving_ginibreCircleHeatLaw_neg (T : ℝ) (t : ℝ≥0) :
    MeasurePreserving (fun z : AddCircle T ↦ -z) (ginibreCircleHeatLaw T t) (ginibreCircleHeatLaw T t) := by
  let π := QuotientAddGroup.mk' (AddSubgroup.zmultiples T)
  have hπ : Measurable π := AddCircle.measurable_mk'
  refine ⟨measurable_neg,?_⟩
  unfold ginibreCircleHeatLaw
  rw [Measure.map_map measurable_neg hπ,
    show (fun z : AddCircle T ↦ -z) ∘ π = π ∘ (fun x : ℝ ↦ -x) by
      funext x
      exact (map_neg π x).symm,
    ← Measure.map_map hπ measurable_neg,gaussianReal_map_neg,neg_zero]

end NHBandPoisson
