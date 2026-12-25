module

public import NHBandPoisson.GinibreHaarTranslatedTubeComparison

/-! A bounded flag mark multiplies a pointwise error budget through
the outer Haar integral and the triangular integral. -/

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal

namespace NHBandPoisson

theorem enorm_ginibreMarkedIteratedIntegral_sub_le
    {U V : Type*} [MeasurableSpace U] [MeasurableSpace V]
    (μ : Measure U) (ν : Measure V) [SFinite ν]
    (mark : U→ℂ) (hm : Measurable mark) {M : ℝ≥0∞} (hM : M≠⊤)
    (hBound : ∀ᵐ u ∂μ,‖mark u‖ₑ≤M)
    (f g : U×V→ℂ) (hf : Measurable f) (hg : Measurable g)
    (B : U→V→ℝ≥0∞) (hB : ∀ᵐ u ∂μ,∀ v,‖f (u,v)-g (u,v)‖ₑ≤B u v) :
    ‖(∫ u,mark u*(∫ v,f (u,v) ∂ν) ∂μ)-(∫ u,mark u*(∫ v,g (u,v) ∂ν) ∂μ)‖ₑ≤
      M*(∫⁻ u,∫⁻ v,B u v ∂ν ∂μ) := by
  let F (u : U) := mark u*(∫ v,f (u,v) ∂ν)
  let G (u : U) := mark u*(∫ v,g (u,v) ∂ν)
  have hF : Measurable F := hm.mul hf.stronglyMeasurable.integral_prod_right'.measurable
  have hG : Measurable G := hm.mul hg.stronglyMeasurable.integral_prod_right'.measurable
  refine (enorm_integral_difference_le_lintegral μ F G hF.aestronglyMeasurable hG.aestronglyMeasurable).trans ?_
  rw [← lintegral_const_mul' _ _ hM]
  apply lintegral_mono_ae
  filter_upwards [hBound,hB] with u hu hBu
  have hfu : Measurable (fun v ↦ f (u,v)) := hf.comp (measurable_const.prodMk measurable_id)
  have hgu : Measurable (fun v ↦ g (u,v)) := hg.comp (measurable_const.prodMk measurable_id)
  unfold F G
  rw [← mul_sub,enorm_mul]
  exact mul_le_mul' hu ((enorm_integral_difference_le_lintegral ν _ _ hfu.aestronglyMeasurable
    hgu.aestronglyMeasurable).trans (lintegral_mono hBu))

end NHBandPoisson
