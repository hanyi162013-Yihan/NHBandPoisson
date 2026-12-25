module

public import PeriodicBands.StandardGaussianRealEntry
public import EllipticLaw.Section4.AffineEntryFourthControls

/-! # The actual real Gaussian entry embedded in C has all affine moments, zero third mixed moments, and exact fourth norm moment three -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory EllipticLaw EllipticLaw.Section4
open scoped ENNReal ComplexConjugate
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2600000

theorem standard_gaussian_complex_affine_memLp (b c : ℂ) (p : ℕ) :
    MemLp (fun u : ℂ => b + c * u) (p : ℝ≥0∞) standardGaussianRealEntryLaw.complexLaw := by
  change MemLp _ _ (Measure.map Complex.ofReal (gaussianReal 0 1))
  apply (memLp_map_measure_iff (by fun_prop) (by fun_prop)).mpr
  have h := (memLp_const b).add
    ((memLp_id_gaussianReal' (μ := 0) (v := 1) (p : ℝ≥0∞) (by simp)).ofReal.const_mul c)
  exact h

theorem standard_gaussian_complex_affine_norm_power_integrable (b c : ℂ) (p : ℕ) :
    Integrable (fun u : ℂ => ‖b + c * u‖ ^ p) standardGaussianRealEntryLaw.complexLaw :=
  (standard_gaussian_complex_affine_memLp b c p).integrable_norm_pow'

theorem standard_gaussian_complex_affine_mixed_integrable (b c : ℂ) (a d : ℕ) :
    Integrable (fun u : ℂ => (b + c * u) ^ a * conj (b + c * u) ^ d) standardGaussianRealEntryLaw.complexLaw := by
  apply (standard_gaussian_complex_affine_norm_power_integrable b c (a + d)).mono' (by fun_prop)
  filter_upwards [] with u
  simp only [norm_mul, norm_pow, Complex.norm_conj, pow_add, le_refl]

theorem standard_gaussian_complex_affine_mixed_norm_bound (b c : ℂ) (a d : ℕ) :
    ‖∫ u : ℂ, (b + c * u) ^ a * conj (b + c * u) ^ d ∂standardGaussianRealEntryLaw.complexLaw‖ ≤
      ∫ u : ℂ, ‖b + c * u‖ ^ (a + d) ∂standardGaussianRealEntryLaw.complexLaw := by
  have h := norm_integral_le_integral_norm (μ := standardGaussianRealEntryLaw.complexLaw)
    (fun u : ℂ => (b + c * u) ^ a * conj (b + c * u) ^ d)
  simpa only [norm_mul, norm_pow, Complex.norm_conj, pow_add] using h

theorem standard_gaussian_complex_third_mixed_zero (a d : ℕ) (had : a + d = 3) :
    (∫ u : ℂ, u ^ a * conj u ^ d ∂standardGaussianRealEntryLaw.complexLaw) = 0 := by
  change (∫ u : ℂ, u ^ a * conj u ^ d ∂Measure.map Complex.ofReal (gaussianReal 0 1)) = 0
  rw [integral_map (by fun_prop) (by fun_prop)]
  simp only [Complex.conj_ofReal, ← Complex.ofReal_pow, ← Complex.ofReal_mul, ← pow_add, had]
  rw [integral_complex_ofReal, gaussianReal_centered_thirdMoment, Complex.ofReal_zero]

theorem standard_gaussian_complex_fourth_norm_moment :
    (∫ u : ℂ, ‖u‖ ^ 4 ∂standardGaussianRealEntryLaw.complexLaw) = 3 := by
  change (∫ u : ℂ, ‖u‖ ^ 4 ∂Measure.map Complex.ofReal (gaussianReal 0 1)) = 3
  rw [integral_map (by fun_prop) (by fun_prop)]
  have hPoint (x : ℝ) : ‖(x : ℂ)‖ ^ 4 = x ^ 4 := by
    simp only [Complex.norm_real, Real.norm_eq_abs, show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_abs]
  simp_rw [hPoint]
  norm_num [gaussianReal_centered_fourthMoment]

end PeriodicBands
