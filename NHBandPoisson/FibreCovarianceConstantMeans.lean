module

public import Mathlib.Probability.Moments.Covariance
public import Mathlib.MeasureTheory.Integral.Prod

/-! If both fibre means are fixed, averaging the fibre covariance
recovers covariance for the jointly sampled observations. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory

namespace NHBandPoisson

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

theorem covariance_prod_eq_integral_fibre_of_constant_means
    (μ : Measure X) [IsProbabilityMeasure μ] (ν : Measure Y) [IsProbabilityMeasure ν]
    {F G : X × Y → ℝ} (hF : MemLp F 2 (μ.prod ν)) (hG : MemLp G 2 (μ.prod ν))
    {a b : ℝ} (ha : ∀ᵐ x ∂μ, (∫ y, F (x, y) ∂ν) = a) (hb : ∀ᵐ x ∂μ, (∫ y, G (x, y) ∂ν) = b) :
    covariance F G (μ.prod ν) = ∫ x, covariance (fun y ↦ F (x, y)) (fun y ↦ G (x, y)) ν ∂μ := by
  have hFa : (∫ x, F x ∂μ.prod ν) = a := by
    rw [integral_prod _ (hF.integrable (by norm_num)), integral_congr_ae ha, integral_const, probReal_univ, one_smul]
  have hGb : (∫ x, G x ∂μ.prod ν) = b := by
    rw [integral_prod _ (hG.integrable (by norm_num)), integral_congr_ae hb, integral_const, probReal_univ, one_smul]
  have hI : Integrable (fun x ↦ (F x - a) * (G x - b)) (μ.prod ν) :=
    (hF.sub (memLp_const a)).integrable_mul (hG.sub (memLp_const b))
  unfold covariance
  rw [hFa, hGb, integral_prod _ hI]
  apply integral_congr_ae
  filter_upwards [ha, hb] with x hx hx'
  rw [hx, hx']

theorem covariance_eq_integral_rotated_fibre_of_constant_means
    (μ : Measure X) [IsProbabilityMeasure μ] (ν : Measure Y) [IsProbabilityMeasure ν]
    {T : X × Y → X} (hT : MeasurePreserving T (μ.prod ν) μ)
    {F G : X → ℝ} (hF : MemLp F 2 μ) (hG : MemLp G 2 μ)
    {a b : ℝ} (ha : ∀ᵐ x ∂μ, (∫ y, F (T (x, y)) ∂ν) = a)
    (hb : ∀ᵐ x ∂μ, (∫ y, G (T (x, y)) ∂ν) = b) :
    covariance F G μ = ∫ x, covariance (fun y ↦ F (T (x, y))) (fun y ↦ G (T (x, y))) ν ∂μ := by
  have hCov := covariance_map_fun (μ := μ.prod ν)
    (hT.map_eq.symm ▸ hF.aestronglyMeasurable) (hT.map_eq.symm ▸ hG.aestronglyMeasurable) hT.aemeasurable
  rw [hT.map_eq] at hCov
  rw [hCov]
  exact covariance_prod_eq_integral_fibre_of_constant_means μ ν
    (hF.comp_measurePreserving hT) (hG.comp_measurePreserving hT) ha hb

end NHBandPoisson
