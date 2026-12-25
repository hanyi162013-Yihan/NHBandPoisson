module

public import Mathlib.MeasureTheory.Integral.CircleAverage

/-! Circle averages as expectations under the uniform angle law. -/

@[expose] public noncomputable section

open MeasureTheory Set Metric Real
open scoped ENNReal NNReal

namespace NHBandPoisson

def crossoverAngleProbability : Measure ℝ :=
  (ENNReal.ofReal (2*π))⁻¹ • volume.restrict (Ioc 0 (2*π))

instance : IsProbabilityMeasure crossoverAngleProbability := by
  constructor
  unfold crossoverAngleProbability
  rw [Measure.smul_apply,smul_eq_mul,Measure.restrict_apply MeasurableSet.univ,univ_inter,
    Real.volume_Ioc,sub_zero,ENNReal.inv_mul_cancel]
  · exact (ENNReal.ofReal_pos.mpr two_pi_pos).ne'
  · exact ENNReal.ofReal_ne_top

def crossoverCircleProbability (R : ℝ) : Measure ℂ :=
  crossoverAngleProbability.map (circleMap 0 R)

instance (R : ℝ) : IsProbabilityMeasure (crossoverCircleProbability R) :=
  (Measure.isProbabilityMeasure_map_iff (continuous_circleMap 0 R).measurable.aemeasurable).mpr inferInstance

theorem ae_mem_sphere_crossoverCircleProbability (R : ℝ) :
    ∀ᵐ z ∂crossoverCircleProbability R, z∈sphere (0:ℂ) |R| := by
  unfold crossoverCircleProbability
  exact (ae_map_iff (continuous_circleMap 0 R).measurable.aemeasurable
    isClosed_sphere.measurableSet).mpr (ae_of_all _ (circleMap_mem_sphere' 0 R))

theorem integral_crossoverCircleProbability_eq_circleAverage {f : ℂ→ℝ} (hf : Measurable f)
    (R : ℝ) : (∫ z,f z ∂crossoverCircleProbability R)=circleAverage f 0 R := by
  unfold crossoverCircleProbability crossoverAngleProbability
  rw [integral_map (continuous_circleMap 0 R).measurable.aemeasurable hf.aestronglyMeasurable,
    integral_smul_measure,ENNReal.toReal_inv,ENNReal.toReal_ofReal two_pi_pos.le,
    circleAverage_def,intervalIntegral.integral_of_le two_pi_pos.le]

theorem integrable_crossoverCircleProbability_of_continuous {f : ℂ→ℝ}
    (hf : Continuous f) (R : ℝ) : Integrable f (crossoverCircleProbability R) := by
  unfold crossoverCircleProbability
  refine (integrable_map_measure hf.measurable.aestronglyMeasurable
    (continuous_circleMap 0 R).measurable.aemeasurable).mpr ?_
  unfold crossoverAngleProbability
  exact (((hf.comp (continuous_circleMap 0 R)).integrableOn_Icc).mono_set Ioc_subset_Icc_self).smul_measure
    (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr two_pi_pos).ne')

theorem lintegral_le_of_le_circleAverage {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [SFinite μ] {R : ℝ} (hR : 0 < R)
    {f : Ω → ℝ} {F : Ω × ℂ → ℝ} (hF : Measurable F)
    (hCont : ∀ x, Continuous (fun z ↦ F (x,z)))
    (hNonneg : ∀ x z, 0 ≤ F (x,z))
    (hPoint : ∀ᵐ x ∂μ, f x ≤ circleAverage (fun z ↦ F (x,z)) 0 R)
    {C : ℝ≥0∞} (hBound : ∀ z ∈ sphere (0:ℂ) R,
      (∫⁻ x, ENNReal.ofReal (F (x,z)) ∂μ) ≤ C) :
    (∫⁻ x, ENNReal.ofReal (f x) ∂μ) ≤ C := by
  let ν := crossoverCircleProbability R
  calc
    _ ≤ ∫⁻ x, ENNReal.ofReal (∫ z, F (x,z) ∂ν) ∂μ := by
      apply lintegral_mono_ae
      filter_upwards [hPoint] with x hx
      rw [integral_crossoverCircleProbability_eq_circleAverage (hCont x).measurable R]
      exact ENNReal.ofReal_le_ofReal hx
    _ = ∫⁻ x, ∫⁻ z, ENNReal.ofReal (F (x,z)) ∂ν ∂μ := by
      apply lintegral_congr
      intro x
      exact ofReal_integral_eq_lintegral_ofReal
        (integrable_crossoverCircleProbability_of_continuous (hCont x) R) (ae_of_all ν (hNonneg x))
    _ = ∫⁻ z, ∫⁻ x, ENNReal.ofReal (F (x,z)) ∂μ ∂ν :=
      lintegral_lintegral_swap hF.ennreal_ofReal.aemeasurable
    _ ≤ ∫⁻ _ : ℂ, C ∂ν := by
      apply lintegral_mono_ae
      filter_upwards [ae_mem_sphere_crossoverCircleProbability R] with z hz
      exact hBound z (by simpa only [abs_of_pos hR] using hz)
    _ = C := by simp [ν]

end NHBandPoisson
