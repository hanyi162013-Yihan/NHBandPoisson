module

public import NHBandPoisson.CrossoverSchurPinPrecisionTilt
public import NHBandPoisson.SphereDirectionalLog

/-! A quadratic observable under a quadratic tilt has an exact
Gaussian integral. -/

@[expose] public noncomputable section

open MeasureTheory
open scoped NNReal ENNReal

namespace NHBandPoisson

theorem lintegral_crossoverSchurPinGaussian_normSq {a : ℝ} (ha : 0<a) :
    (∫⁻ u : ℂ, ENNReal.ofReal (‖u‖^2) ∂crossoverSchurPinGaussian a) = ENNReal.ofReal a⁻¹ := by
  unfold crossoverSchurPinGaussian
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_norm_sq_circularGaussian _)
    (ae_of_all _ fun u ↦ sq_nonneg _),integral_norm_sq_circularGaussian,
    Real.coe_toNNReal _ (by positivity)]
  congr 1
  field_simp

theorem lintegral_crossoverSchurPinGaussian_normSq_exp {a b : ℝ} (ha : 0<a) (hb : b<a) :
    (∫⁻ u : ℂ, ENNReal.ofReal (‖u‖^2*Real.exp (b*‖u‖^2)) ∂crossoverSchurPinGaussian a) =
      ENNReal.ofReal (a/(a-b)^2) := by
  let w (u : ℂ) := ENNReal.ofReal (Real.exp (b*‖u‖^2))
  let N (u : ℂ) := ENNReal.ofReal (‖u‖^2)
  have hw : Measurable w := by dsimp [w]; fun_prop
  have hn : Measurable N := by dsimp [N]; fun_prop
  have hi : (∫⁻ u, ENNReal.ofReal (‖u‖^2*Real.exp (b*‖u‖^2)) ∂crossoverSchurPinGaussian a) =
      ∫⁻ u, N u ∂(crossoverSchurPinGaussian a).withDensity w := by
    rw [lintegral_withDensity_eq_lintegral_mul _ hw hn]
    apply lintegral_congr
    intro u
    simp only [N,w,Pi.mul_apply,ENNReal.ofReal_mul (sq_nonneg _),mul_comm]
  rw [hi,show (crossoverSchurPinGaussian a).withDensity w = _ from crossoverSchurPinGaussian_quadraticTilt ha hb,
    lintegral_smul_measure]
  change _ * (∫⁻ u : ℂ, ENNReal.ofReal (‖u‖^2) ∂crossoverSchurPinGaussian (a-b)) = _
  rw [lintegral_crossoverSchurPinGaussian_normSq (sub_pos.mpr hb),
    ← ENNReal.ofReal_mul (div_nonneg ha.le (sub_pos.mpr hb).le)]
  congr 1
  field_simp [(sub_pos.mpr hb).ne']

theorem lintegral_crossoverSchurPinGaussian_le_of_quadraticError {a b H : ℝ} (ha : 0<a) (hb : b<a)
    (hH : 0≤H) (f : ℂ → ℝ) (hf : ∀ u, f u ≤ H*(‖u‖^2*Real.exp (b*‖u‖^2))) :
    (∫⁻ u : ℂ, ENNReal.ofReal (f u) ∂crossoverSchurPinGaussian a) ≤ ENNReal.ofReal (H*(a/(a-b)^2)) := by
  calc
    _ ≤ ∫⁻ u : ℂ, ENNReal.ofReal H*ENNReal.ofReal (‖u‖^2*Real.exp (b*‖u‖^2)) ∂crossoverSchurPinGaussian a := by
      apply lintegral_mono
      intro u
      simpa only [ENNReal.ofReal_mul hH] using ENNReal.ofReal_le_ofReal (hf u)
    _ = _ := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,lintegral_crossoverSchurPinGaussian_normSq_exp ha hb,ENNReal.ofReal_mul hH]

end NHBandPoisson
