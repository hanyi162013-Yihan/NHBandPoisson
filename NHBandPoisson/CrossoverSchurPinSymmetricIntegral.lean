module

public import NHBandPoisson.CrossoverSchurPinTiltMoment
public import NHBandPoisson.PoissonBoundedGaussianTranslation

/-! Integration of the even pin response under the actual centered
complex Gaussian. -/

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal NNReal

namespace NHBandPoisson

instance (a : ℝ) : IsProbabilityMeasure (crossoverSchurPinGaussian a) := by
  unfold crossoverSchurPinGaussian
  infer_instance

theorem measurePreserving_neg_crossoverSchurPinGaussian (a : ℝ) :
    MeasurePreserving (fun z : ℂ ↦ -z) (crossoverSchurPinGaussian a) (crossoverSchurPinGaussian a) := by
  refine ⟨continuous_neg.measurable,?_⟩
  unfold crossoverSchurPinGaussian
  simpa using circularGaussian_scaled_real_map (Real.toNNReal ((2*a)⁻¹)) (-1)

theorem abs_integral_sub_le_lintegral_even_error {a : ℝ} (f : ℂ → ℝ) (hf : Integrable f (crossoverSchurPinGaussian a))
    (b : ℝ) :
    ENNReal.ofReal |(∫ u, f u ∂crossoverSchurPinGaussian a)-b| ≤
      ∫⁻ u, ENNReal.ofReal |(f u+f (-u))/2-b| ∂crossoverSchurPinGaussian a := by
  let μ := crossoverSchurPinGaussian a
  have hn := measurePreserving_neg_crossoverSchurPinGaussian a
  change MeasurePreserving (fun z : ℂ ↦ -z) μ μ at hn
  change Integrable f μ at hf
  have hi : Integrable (fun u : ℂ ↦ f (-u)) μ := hn.integrable_comp_of_integrable hf
  have he : (∫ u, f (-u) ∂μ) = ∫ u, f u ∂μ := by
    have hh := integral_map hn.measurable.aemeasurable (f:=f) (hn.map_eq.symm ▸ hf.aestronglyMeasurable)
    simpa only [hn.map_eq] using hh.symm
  let e (u : ℂ) := (f u+f (-u))/2-b
  have hI : Integrable e μ := ((hf.add hi).div_const 2).sub (integrable_const _)
  have hmean : (∫ u, e u ∂μ) = (∫ u, f u ∂μ)-b := by
    change (∫ u, (f u+f (-u))/2-b ∂μ) = _
    have hh : Integrable (fun u ↦ (f u+f (-u))/2) μ := (hf.add hi).div_const 2
    rw [integral_sub hh (integrable_const b),integral_div,integral_add hf hi,he,integral_const]
    simp only [probReal_univ,one_smul]
    ring
  change ENNReal.ofReal |(∫ u, f u ∂μ)-b| ≤ ∫⁻ u, ENNReal.ofReal |e u| ∂μ
  rw [← hmean,← ofReal_integral_eq_lintegral_ofReal hI.abs (ae_of_all _ fun u ↦ abs_nonneg _)]
  exact ENNReal.ofReal_le_ofReal abs_integral_le_integral_abs

theorem norm_integral_sub_le_lintegral_even_error {a : ℝ} (f : ℂ → ℂ) (hf : Integrable f (crossoverSchurPinGaussian a))
    (b : ℂ) :
    ENNReal.ofReal ‖(∫ u, f u ∂crossoverSchurPinGaussian a)-b‖ ≤
      ∫⁻ u, ENNReal.ofReal ‖(f u+f (-u))/2-b‖ ∂crossoverSchurPinGaussian a := by
  let μ := crossoverSchurPinGaussian a
  have hn := measurePreserving_neg_crossoverSchurPinGaussian a
  change MeasurePreserving (fun z : ℂ ↦ -z) μ μ at hn
  change Integrable f μ at hf
  have hi : Integrable (fun u : ℂ ↦ f (-u)) μ := hn.integrable_comp_of_integrable hf
  have he : (∫ u, f (-u) ∂μ) = ∫ u, f u ∂μ := by
    have hh := integral_map hn.measurable.aemeasurable (f:=f) (hn.map_eq.symm ▸ hf.aestronglyMeasurable)
    simpa only [hn.map_eq] using hh.symm
  let e (u : ℂ) := (f u+f (-u))/2-b
  have hI : Integrable e μ := ((hf.add hi).div_const 2).sub (integrable_const _)
  have hmean : (∫ u, e u ∂μ) = (∫ u, f u ∂μ)-b := by
    change (∫ u, (f u+f (-u))/2-b ∂μ) = _
    have hh : Integrable (fun u ↦ (f u+f (-u))/2) μ := (hf.add hi).div_const 2
    rw [integral_sub hh (integrable_const b),integral_div,integral_add hf hi,he,integral_const]
    simp only [probReal_univ,one_smul]
    ring
  change ENNReal.ofReal ‖(∫ u, f u ∂μ)-b‖ ≤ ∫⁻ u, ENNReal.ofReal ‖e u‖ ∂μ
  rw [← hmean,← ofReal_integral_eq_lintegral_ofReal hI.norm (ae_of_all _ fun u ↦ norm_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (norm_integral_le_integral_norm _)

theorem integrable_crossoverSchurPinGaussian_of_quadraticGrowth {a d H : ℝ} (ha : 0<a) (hd : d<a)
    (hH : 0≤H) (f : ℂ → ℝ) (hf : Measurable f) (hf₀ : ∀ u, 0≤f u) (hB : ∀ u, f u≤H*Real.exp (d*‖u‖^2)) :
    Integrable f (crossoverSchurPinGaussian a) := by
  have hh := setLIntegral_crossoverSchurPinGaussian_quadraticGrowth ha hd hH f hB Set.univ MeasurableSet.univ
  simp only [Measure.restrict_univ,measure_univ,mul_one] at hh
  exact (lintegral_ofReal_ne_top_iff_integrable hf.aestronglyMeasurable (ae_of_all _ hf₀)).mp
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hh)

end NHBandPoisson
