module

public import Mathlib.Probability.Distributions.Gaussian.Real

/-! The Gaussian integral gives the scalar squared-Gaussian
Laplace transform. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace NHBandPoisson

private theorem gaussianPDFReal_mul_exp_neg_mul_sq (v : ℝ≥0) (s x : ℝ) :
    gaussianPDFReal 0 v x • Real.exp (-s*x^2) =
      (Real.sqrt (2*Real.pi*(v:ℝ)))⁻¹*Real.exp (-(s+(2*(v:ℝ))⁻¹)*x^2) := by
  simp only [gaussianPDFReal_def,smul_eq_mul,sub_zero,mul_assoc,← Real.exp_add]
  congr 2
  ring

theorem integral_exp_neg_mul_sq_gaussianReal_zero_of_pos (v : ℝ≥0) {s : ℝ}
    (hs : 0 < 1+2*s*(v:ℝ)) :
    (∫ x, Real.exp (-s*x^2) ∂gaussianReal 0 v) = (Real.sqrt (1+2*s*(v:ℝ)))⁻¹ := by
  by_cases hv : v = 0
  · simp [hv,gaussianReal_zero_var]
  let b := s+(2*(v:ℝ))⁻¹
  have hv₀ : 0 < (v:ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  have hb' : b*(2*(v:ℝ)) = 1+2*s*(v:ℝ) := by
    unfold b
    field_simp [hv₀.ne']
    ring
  have hv₂ : 0 < 2*(v:ℝ) := by positivity
  have hb : 0 < b := (mul_pos_iff_of_pos_right hv₂).mp (by rwa [hb'])
  rw [integral_gaussianReal_eq_integral_smul hv]
  simp_rw [gaussianPDFReal_mul_exp_neg_mul_sq]
  change ((∫ x : ℝ, (Real.sqrt (2*Real.pi*(v:ℝ)))⁻¹*Real.exp (-b*x^2))) = _
  rw [integral_const_mul,integral_gaussian,inv_mul_eq_div,
    ← Real.sqrt_div (div_nonneg Real.pi_pos.le hb.le)]
  have hB : b*(2*Real.pi*(v:ℝ)) = Real.pi*(1+2*s*(v:ℝ)) := by
    unfold b
    field_simp [hv₀.ne']
    ring
  have hR : (Real.pi/b)/(2*Real.pi*(v:ℝ)) = (1+2*s*(v:ℝ))⁻¹ := by
    rw [div_div,hB]
    field_simp [Real.pi_ne_zero,hs.ne']
  rw [hR,Real.sqrt_inv]

theorem integral_exp_neg_mul_sq_gaussianReal_zero (v : ℝ≥0) {s : ℝ} (hs : 0 ≤ s) :
    (∫ x, Real.exp (-s*x^2) ∂gaussianReal 0 v) = (Real.sqrt (1+2*s*(v:ℝ)))⁻¹ :=
  integral_exp_neg_mul_sq_gaussianReal_zero_of_pos v (by positivity)

theorem integrable_exp_neg_mul_sq_gaussianReal_zero_iff (v : ℝ≥0) (s : ℝ) :
    Integrable (fun x ↦ Real.exp (-s*x^2)) (gaussianReal 0 v) ↔ 0 < 1+2*s*(v:ℝ) := by
  by_cases hv : v = 0
  · simp only [hv,gaussianReal_zero_var,NNReal.coe_zero,mul_zero,add_zero,zero_lt_one,iff_true]
    exact integrable_dirac (by simp)
  have hv₀ : 0 < (v:ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  let b := s+(2*(v:ℝ))⁻¹
  let c := (Real.sqrt (2*Real.pi*(v:ℝ)))⁻¹
  have hc : 0 < c := by unfold c; positivity
  rw [gaussianReal_of_var_ne_zero _ hv,
    integrable_withDensity_iff_integrable_smul' (measurable_gaussianPDF _ _)
      (Filter.Eventually.of_forall fun _ ↦ gaussianPDF_lt_top)]
  simp_rw [gaussianPDF_def,ENNReal.toReal_ofReal (gaussianPDFReal_nonneg _ _ _),
    gaussianPDFReal_mul_exp_neg_mul_sq]
  change Integrable (fun x : ℝ ↦ c*Real.exp (-b*x^2)) ↔ 0 < 1+2*s*(v:ℝ)
  rw [integrable_const_mul_iff hc.ne'.isUnit,integrable_exp_neg_mul_sq_iff]
  have hb : b*(2*(v:ℝ)) = 1+2*s*(v:ℝ) := by
    unfold b
    field_simp [hv₀.ne']
    ring
  rw [← hb,mul_pos_iff_of_pos_right (mul_pos (by norm_num) hv₀)]

end NHBandPoisson
