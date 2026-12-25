module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-! The Laplace factor of a weighted square of a standard real Gaussian. -/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace NHBandPoisson

theorem integral_gaussianReal_standard_exp_neg_mul_sq {t : ℝ} (ht : 0 ≤ t) :
    (∫ x, Real.exp (-(t * x ^ 2)) ∂gaussianReal 0 1) = (Real.sqrt (1 + 2 * t))⁻¹ := by
  have hρ (x : ℝ) : (gaussianPDF 0 1 x).toReal = (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2) := by
    rw [gaussianPDF_def, ENNReal.toReal_ofReal (gaussianPDFReal_nonneg _ _ _)]
    simp [gaussianPDFReal_def]
  have hFactor (x : ℝ) :
      (gaussianPDF 0 1 x).toReal * Real.exp (-(t * x ^ 2)) =
        (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(t + 1 / 2) * x ^ 2) := by
    rw [hρ, mul_assoc, ← Real.exp_add]
    congr 2
    ring
  rw [gaussianReal_of_var_ne_zero _ (by norm_num : (1 : ℝ≥0) ≠ 0),
    integral_withDensity_eq_integral_toReal_smul (measurable_gaussianPDF 0 1)
      (ae_of_all _ fun _ ↦ by rw [gaussianPDF_def]; exact ENNReal.ofReal_lt_top)]
  simp_rw [smul_eq_mul, hFactor, integral_const_mul, integral_gaussian]
  have hTilt : 0 < 1 + 2 * t := by positivity
  have hR : Real.pi / (t + 1 / 2) = (2 * Real.pi) / (1 + 2 * t) := by
    field_simp [show t + 1 / 2 ≠ 0 by positivity, hTilt.ne']
    ring
  rw [hR, Real.sqrt_div (by positivity), div_eq_mul_inv, ← mul_assoc,
    inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr (by positivity)), one_mul]

end NHBandPoisson
