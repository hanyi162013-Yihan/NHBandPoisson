module

public import NHBandPoisson.EntryDensity
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! Completing a square gives the Laplace transform of the squared
modulus of an affine circular Gaussian. -/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped ENNReal NNReal

namespace NHBandPoisson

theorem integral_complex_exp_neg_mul_norm_sq {c : ℝ} (hc : 0 < c) :
    (∫ z : ℂ, Real.exp (-(c * ‖z‖ ^ 2))) = Real.pi / c := by
  let σ : ℝ≥0 := ⟨(2 * c)⁻¹, by positivity⟩
  have hσ : 0 < σ := by exact_mod_cast (show (0 : ℝ) < (σ : ℝ) from by change 0 < (2 * c)⁻¹; positivity)
  have hρ (z : ℂ) : (circularGaussianDensity σ z).toReal =
      (c / Real.pi) * Real.exp (-(c * ‖z‖ ^ 2)) := by
    rw [circularGaussianDensity_eq_ofReal hσ, ENNReal.toReal_ofReal (circularGaussianDensityReal_nonneg _ _)]
    change (2 * Real.pi * (2 * c)⁻¹)⁻¹ * Real.exp (-‖z‖ ^ 2 / (2 * (2 * c)⁻¹)) = _
    have hScale : 2 * (2 * c)⁻¹ = c⁻¹ := by field_simp [hc.ne']
    rw [show 2 * Real.pi * (2 * c)⁻¹ = Real.pi * (2 * (2 * c)⁻¹) by ring, hScale,
      mul_inv, inv_inv, div_inv_eq_mul, div_eq_mul_inv]
    ring_nf
  have h := (show (∫ _ : ℂ, (1 : ℝ) ∂circularGaussian σ) = 1 by simp)
  rw [circularGaussian_eq_withDensity hσ.ne', integral_withDensity_eq_integral_toReal_smul
    (measurable_circularGaussianDensity σ) (ae_of_all _ fun z ↦ by
      rw [circularGaussianDensity_eq_ofReal hσ]
      exact ENNReal.ofReal_lt_top)] at h
  simp_rw [smul_eq_mul, mul_one, hρ, integral_const_mul] at h
  apply (eq_div_iff hc.ne').mpr
  field_simp [Real.pi_ne_zero] at h
  linarith

theorem circularGaussian_half_density_toReal (z : ℂ) :
    (circularGaussianDensity (1 / 2) z).toReal = Real.pi⁻¹ * Real.exp (-‖z‖ ^ 2) := by
  rw [circularGaussianDensity_eq_ofReal (by norm_num : (0 : ℝ≥0) < 1 / 2),
    ENNReal.toReal_ofReal (circularGaussianDensityReal_nonneg _ _)]
  simp only [circularGaussianDensityReal, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
  rw [show (2 : ℝ) * Real.pi * (1 / 2) = Real.pi by ring, show (2 : ℝ) * (1 / 2) = 1 by norm_num, div_one]

theorem norm_sq_affine_complete_square (z a : ℂ) (t b : ℝ) (hc : 1 + t * b ^ 2 ≠ 0) :
    ‖z‖ ^ 2 + t * ‖a + (b : ℂ) * z‖ ^ 2 =
      (1 + t * b ^ 2) * ‖z + ((t * b / (1 + t * b ^ 2) : ℝ) : ℂ) * a‖ ^ 2 +
        t * ‖a‖ ^ 2 / (1 + t * b ^ 2) := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
  field_simp
  <;> ring

set_option maxHeartbeats 1800000 in
theorem integral_circularGaussian_half_exp_neg_affine_norm_sq (a : ℂ) (b : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    (∫ z, Real.exp (-(t * ‖a + (b : ℂ) * z‖ ^ 2)) ∂circularGaussian (1 / 2)) =
      Real.exp (-(t * ‖a‖ ^ 2 / (1 + t * b ^ 2))) / (1 + t * b ^ 2) := by
  let c := 1 + t * b ^ 2
  have hc : 0 < c := by dsimp [c]; positivity
  let d : ℂ := ((t * b / c : ℝ) : ℂ) * a
  let f (z : ℂ) := Real.exp (-(c * ‖z‖ ^ 2))
  have hFactor z :
      (circularGaussianDensity (1 / 2) z).toReal * Real.exp (-(t * ‖a + (b : ℂ) * z‖ ^ 2)) =
        (Real.pi⁻¹ * Real.exp (-(t * ‖a‖ ^ 2 / c))) * f (z + d) := by
    rw [circularGaussian_half_density_toReal, mul_assoc, ← Real.exp_add, mul_assoc]
    change Real.pi⁻¹ * Real.exp (-‖z‖ ^ 2 + -(t * ‖a + (b : ℂ) * z‖ ^ 2)) =
      Real.pi⁻¹ * (Real.exp (-(t * ‖a‖ ^ 2 / c)) * Real.exp (-(c * ‖z + d‖ ^ 2)))
    rw [← Real.exp_add]
    congr 2
    rw [← neg_add, norm_sq_affine_complete_square z a t b hc.ne']
    change -(c * ‖z + d‖ ^ 2 + t * ‖a‖ ^ 2 / c) =
      -(t * ‖a‖ ^ 2 / c) + -(c * ‖z + d‖ ^ 2)
    ring
  rw [circularGaussian_eq_withDensity (by norm_num : (1 / 2 : ℝ≥0) ≠ 0),
    integral_withDensity_eq_integral_toReal_smul (measurable_circularGaussianDensity _) (ae_of_all _ fun z ↦ by
      rw [circularGaussianDensity_eq_ofReal (by norm_num : (0 : ℝ≥0) < 1 / 2)]
      exact ENNReal.ofReal_lt_top)]
  simp_rw [smul_eq_mul, hFactor, integral_const_mul, integral_add_right_eq_self (f := f)]
  rw [show (∫ z, f z) = Real.pi / c from integral_complex_exp_neg_mul_norm_sq hc]
  change (Real.pi⁻¹ * Real.exp (-(t * ‖a‖ ^ 2 / c))) * (Real.pi / c) =
    Real.exp (-(t * ‖a‖ ^ 2 / c)) / c
  field_simp [Real.pi_ne_zero]

end NHBandPoisson
