module

public import NHBandPoisson.DependentDensityProduct
public import Mathlib.Probability.Distributions.Gaussian.Real

/-! Removing the standard Gaussian exponential weight from a finite
product measure leaves Lebesgue measure with its exact scalar factor. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal BigOperators

namespace NHBandPoisson

variable {I : Type*} [Fintype I]

def ginibreStandardGaussianFactor : ℝ≥0∞ :=
  ENNReal.ofReal (Real.sqrt (2*Real.pi))⁻¹

theorem ginibreStandardGaussianFactor_ne_zero : ginibreStandardGaussianFactor≠0 :=
  ENNReal.ofReal_ne_zero_iff.mpr (inv_pos.mpr (Real.sqrt_pos.mpr (by positivity)))

theorem ginibreStandardGaussianFactor_ne_top : ginibreStandardGaussianFactor≠⊤ :=
  ENNReal.ofReal_ne_top

theorem ginibreGaussianPDF_one_eq (x : ℝ) :
    gaussianPDF 0 1 x = ginibreStandardGaussianFactor*ENNReal.ofReal (Real.exp (-x^2/2)) := by
  unfold ginibreStandardGaussianFactor
  rw [gaussianPDF_def,gaussianPDFReal_def,← ENNReal.ofReal_mul (by positivity)]
  simp [neg_div]

theorem ginibreStandardGaussianPi_eq_density :
    Measure.pi (fun _ : I ↦ gaussianReal 0 1) =
      volume.withDensity (fun x : I → ℝ ↦ ginibreStandardGaussianFactor^(Fintype.card I) *
        ENNReal.ofReal (Real.exp (- (∑ i, (x i)^2)/2))) := by
  have hG : gaussianReal 0 1 = volume.withDensity (gaussianPDF 0 1) :=
    gaussianReal_of_var_ne_zero _ (by norm_num)
  have hS : SigmaFinite ((volume : Measure ℝ).withDensity (gaussianPDF 0 1)) := by
    rw [← hG]
    infer_instance
  simp_rw [hG]
  rw [pi_eq_withDensity_dependent_prod _
    (fun _ : I ↦ measurable_gaussianPDF 0 1) (fun _ ↦ hS)]
  congr 1
  funext x
  simp_rw [ginibreGaussianPDF_one_eq,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ]
  rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _ ↦ Real.exp_nonneg _),← Real.exp_sum,
    ← Finset.sum_div,Finset.sum_neg_distrib]

theorem lintegral_ginibreStandardGaussianPi_unweight (f : (I → ℝ) → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ x : I → ℝ, ENNReal.ofReal (Real.exp ((∑ i, (x i)^2)/2))*f x
      ∂(Measure.pi fun _ : I ↦ gaussianReal 0 1)) =
      ginibreStandardGaussianFactor^(Fintype.card I)*(∫⁻ x, f x) := by
  let b (x : I → ℝ) := (∑ i, (x i)^2)/2
  have hb : Continuous b := by
    unfold b
    fun_prop
  have hPos : Measurable (fun x : I → ℝ ↦ ENNReal.ofReal (Real.exp (b x))) :=
    (Real.continuous_exp.comp hb).measurable.ennreal_ofReal
  have hNeg : Measurable (fun x : I → ℝ ↦ ENNReal.ofReal (Real.exp (-b x))) :=
    (Real.continuous_exp.comp hb.neg).measurable.ennreal_ofReal
  have hW (x : I → ℝ) : ENNReal.ofReal (Real.exp (-b x))*ENNReal.ofReal (Real.exp (b x))=1 := by
    rw [← ENNReal.ofReal_mul (Real.exp_nonneg _),← Real.exp_add,neg_add_cancel,Real.exp_zero,
      ENNReal.ofReal_one]
  rw [ginibreStandardGaussianPi_eq_density]
  simp_rw [neg_div]
  change (∫⁻ x : I → ℝ, ENNReal.ofReal (Real.exp (b x))*f x
    ∂volume.withDensity (fun x ↦ ginibreStandardGaussianFactor^(Fintype.card I) *
      ENNReal.ofReal (Real.exp (-b x)))) = _
  rw [lintegral_withDensity_eq_lintegral_mul (volume : Measure (I → ℝ))
    (f := fun x ↦ ginibreStandardGaussianFactor^(Fintype.card I)*ENNReal.ofReal (Real.exp (-b x)))
    (g := fun x ↦ ENNReal.ofReal (Real.exp (b x))*f x) (hNeg.const_mul _) (hPos.mul hf)]
  have he (x : I → ℝ) : ((ginibreStandardGaussianFactor^(Fintype.card I)*
      ENNReal.ofReal (Real.exp (-b x)))*(ENNReal.ofReal (Real.exp (b x))*f x)) =
      ginibreStandardGaussianFactor^(Fintype.card I)*f x := by
    rw [mul_assoc,← mul_assoc (ENNReal.ofReal (Real.exp (-b x))),hW,one_mul]
  simp only [Pi.mul_apply,he]
  exact lintegral_const_mul _ hf

end NHBandPoisson
