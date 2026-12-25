module

public import NHBandPoisson.GaussianPencilGate
public import NHBandPoisson.GaussianPencilRegression

/-! Comparison of the pencil root intensity with the physical root intensity
on the Gaussian event that keeps the rescaled row mean sufficiently large. -/

@[expose] public section

open MeasureTheory
open scoped ENNReal NNReal

namespace NHBandPoisson

theorem half_physical_pencilDensity_le {a b g t : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hg : 0 ≤ g) (ht₀ : 1/2 ≤ t) (ht₁ : t ≤ 1) :
    (1/2) * ((a+b)*Real.exp (-g)) ≤ (a+t*b)*Real.exp (-t*g) := by
  have h₁ : (a+b)/2 ≤ a+t*b := by
    nlinarith [mul_nonneg (sub_nonneg.mpr ht₀) hb]
  have h₂ : Real.exp (-g) ≤ Real.exp (-t*g) :=
    Real.exp_le_exp.mpr (by nlinarith [mul_nonneg (sub_nonneg.mpr ht₁) hg])
  rw [← mul_assoc, show (1/2:ℝ)*(a+b)=(a+b)/2 by ring]
  exact mul_le_mul h₁ h₂ (Real.exp_nonneg _) (by positivity)

theorem pencilRowNorm_gate_bounds {f g : ℂ} (h : ‖f‖ < ‖g‖) :
    1/2 ≤ ‖g / (pencilRowNorm f g : ℂ)‖ ^ 2 ∧ ‖g / (pencilRowNorm f g : ℂ)‖ ^ 2 ≤ 1 := by
  have hg : 0 < ‖g‖ := (norm_nonneg f).trans_lt h
  have hsq : 0 < ‖f‖ ^ 2 + ‖g‖ ^ 2 :=
    add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hg)
  simp only [norm_div, Complex.norm_real, Real.norm_eq_abs, div_pow,
    pencilRowNorm, abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt hsq.le]
  constructor
  · apply (le_div_iff₀ hsq).mpr
    nlinarith [sq_le_sq₀ (norm_nonneg f) (norm_nonneg g) |>.mpr h.le]
  · apply (div_le_iff₀ hsq).mpr
    nlinarith [sq_nonneg ‖f‖]

/-- Integrating the comparison on the Gaussian gate absorbs the exponential
weight of the physical pinned row. -/
theorem gaussianPencil_absorbs_physical_weight {σ : ℝ≥0} (hσ : 0 < σ)
    (z : ℂ) (q : ℝ≥0∞) (P : ℂ × ℂ → ℝ≥0∞)
    (hP : ∀ p : ℂ × ℂ, ‖p.1-z‖ < ‖p.2‖ → (1/2 : ℝ≥0∞)*q ≤ P p) :
    ENNReal.ofReal (Real.exp (-‖z‖^2/(2*(σ:ℝ)))) * q ≤
      4 * ∫⁻ p, P p ∂(circularGaussian σ).prod (circularGaussian σ) := by
  let S : Set (ℂ × ℂ) := {p | ‖p.1-z‖ < ‖p.2‖}
  let μ := (circularGaussian σ).prod (circularGaussian σ)
  have hS : MeasurableSet S :=
    measurableSet_lt (continuous_fst.sub continuous_const).norm.measurable
      continuous_snd.norm.measurable
  have hExp : ENNReal.ofReal (Real.exp (-‖z‖^2/(2*(σ:ℝ)))) ≤ (2 : ℝ≥0∞) * μ S := by
    change _ ≤ (2 : ℝ≥0∞) * ((circularGaussian σ).prod (circularGaussian σ)) S
    rw [circularGaussian_pencilGate hσ z]
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
      ← ENNReal.ofReal_mul (by norm_num)]
    apply ENNReal.ofReal_le_ofReal
    rw [show (2:ℝ)*(1/2*Real.exp (-‖z‖^2/(4*(σ:ℝ)))) =
      Real.exp (-‖z‖^2/(4*(σ:ℝ))) by ring]
    apply Real.exp_le_exp.mpr
    have hσ' : 0 < (σ:ℝ) := NNReal.coe_pos.mpr hσ
    have h₁ : 0 < 2*(σ:ℝ) := by positivity
    have h₂ : 0 < 4*(σ:ℝ) := by positivity
    apply (div_le_div_iff₀ h₁ h₂).mpr
    nlinarith [mul_nonneg (sq_nonneg ‖z‖) hσ'.le]
  have hL : (1/2 : ℝ≥0∞)*q*μ S ≤ ∫⁻ p, P p ∂μ := by
    calc
      _ = ∫⁻ _p in S, (1/2 : ℝ≥0∞)*q ∂μ := (setLIntegral_const _ _).symm
      _ ≤ ∫⁻ p in S, P p ∂μ := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem hS] with p hp using hP p hp
      _ ≤ _ := lintegral_mono' Measure.restrict_le_self le_rfl
  calc
    _ ≤ (2 * μ S) * q := mul_le_mul_of_nonneg_right hExp zero_le
    _ = (4 : ℝ≥0∞) * ((1/2 : ℝ≥0∞)*q*μ S) := by
      rw [← mul_assoc, ← mul_assoc, show (2 : ℝ≥0∞) * μ S * q =
        (2 : ℝ≥0∞) * q * μ S by ac_rfl]
      have hh : (4 : ℝ≥0∞) * (1/2) = 2 := by
        rw [one_div, show (4 : ℝ≥0∞) = 2 * 2 by norm_num, mul_assoc,
          ENNReal.mul_inv_cancel (by norm_num) (by norm_num), mul_one]
      rw [hh]
    _ ≤ _ := mul_le_mul_of_nonneg_left hL zero_le

end NHBandPoisson
