module

public import PeriodicBands.ComplexGaussianFourthMoment

/-! # Every centered unit complex Gaussian affine fourth moment obeys the same uniform degree-four upper polynomial -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory EllipticLaw EllipticLaw.Section4
open scoped ComplexConjugate
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2800000

theorem complex_gaussian_affine_cross_energy (L : CenteredUnitLaw) [IsGaussian L.law] (b c : ℂ) :
    Integrable (fun u => affineCross b c u * ‖c * u‖ ^ 2) L.law ∧
    (∫ u, affineCross b c u * ‖c * u‖ ^ 2 ∂L.law) = 0 := by
  have hiMono : Integrable (fun u : ℂ => u * conj u ^ 2) L.law := by
    simpa only [zero_add, one_mul, pow_one] using complex_gaussian_affine_mixed_integrable L 0 1 1 2
  have hThird : (∫ u : ℂ, u * conj u ^ 2 ∂L.law) = 0 := by
    simpa only [pow_one] using complex_gaussian_third_mixed_zero L 1 2 (by decide)
  have hi := hiMono.const_mul (b * c * conj c ^ 2)
  have hFun : (fun u => affineCross b c u * ‖c * u‖ ^ 2) =
      (fun u => ((b * c * conj c ^ 2) * (u * conj u ^ 2)).re) := funext (affineCross_energy_identity b c)
  rw [hFun]
  refine ⟨hi.re, ?_⟩
  have h := integral_re hi
  rw [integral_const_mul, hThird, mul_zero, map_zero] at h
  simpa only [RCLike.re_eq_complex_re] using h

theorem complex_gaussian_affine_fourth_bound (L : CenteredUnitLaw) [IsGaussian L.law] (b c : ℂ) :
    (∫ u : ℂ, ‖b + c * u‖ ^ 4 ∂L.law) ≤
      ‖b‖ ^ 4 + 6 * ‖b‖ ^ 2 * ‖c‖ ^ 2 + 3 * ‖c‖ ^ 4 := by
  have hRmean := affineCross_integrable_mean L b c
  have hVariance := L.variance
  have hRTmean := complex_gaussian_affine_cross_energy L b c
  have hT : Integrable (fun u : ℂ => ‖c * u‖ ^ 2) L.law := by
    simpa only [zero_add] using complex_gaussian_affine_norm_power_integrable L 0 c 2
  have hT4 : Integrable (fun u : ℂ => ‖c * u‖ ^ 4) L.law := by
    simpa only [zero_add] using complex_gaussian_affine_norm_power_integrable L 0 c 4
  have hTmean : (∫ u : ℂ, ‖c * u‖ ^ 2 ∂L.law) = ‖c‖ ^ 2 := by
    simp_rw [norm_mul, mul_pow]
    rw [integral_const_mul, hVariance, mul_one]
  have hT4mean : (∫ u : ℂ, ‖c * u‖ ^ 4 ∂L.law) ≤ 3 * ‖c‖ ^ 4 := by
    simp_rw [norm_mul, mul_pow]
    rw [integral_const_mul]
    nlinarith [mul_le_mul_of_nonneg_left (complex_gaussian_fourth_norm_le_three L) (pow_nonneg (norm_nonneg c) 4)]
  have hi₁ := (integrable_const (‖b‖ ^ 4)).add (hRmean.1.const_mul (4 * ‖b‖ ^ 2))
  change Integrable (fun u => ‖b‖ ^ 4 + 4 * ‖b‖ ^ 2 * affineCross b c u) L.law at hi₁
  have hi₂ := hi₁.add (hT.const_mul (6 * ‖b‖ ^ 2))
  change Integrable (fun u => ‖b‖ ^ 4 + 4 * ‖b‖ ^ 2 * affineCross b c u + 6 * ‖b‖ ^ 2 * ‖c * u‖ ^ 2) L.law at hi₂
  have hi₃ := hi₂.add (hRTmean.1.const_mul 4)
  change Integrable (fun u => ‖b‖ ^ 4 + 4 * ‖b‖ ^ 2 * affineCross b c u +
    6 * ‖b‖ ^ 2 * ‖c * u‖ ^ 2 + 4 * (affineCross b c u * ‖c * u‖ ^ 2)) L.law at hi₃
  have hi₄ := hi₃.add hT4
  have h := integral_mono (complex_gaussian_affine_norm_power_integrable L b c 4) hi₄
    (affine_fourth_pointwise_bound b c)
  simp only [Pi.add_apply] at h
  rw [integral_add hi₃ hT4, integral_add hi₂ (hRTmean.1.const_mul 4),
    integral_add hi₁ (hT.const_mul (6 * ‖b‖ ^ 2)),
    integral_add (integrable_const _) (hRmean.1.const_mul (4 * ‖b‖ ^ 2)),
    integral_const, probReal_univ, one_smul, integral_const_mul, integral_const_mul, integral_const_mul,
    hRmean.2, hRTmean.2, hTmean] at h
  simp only [mul_zero, add_zero] at h
  linarith

end PeriodicBands
