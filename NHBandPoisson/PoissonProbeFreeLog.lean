module

public import NHBandPoisson.PoissonProbeRatioLog

/-! Integrate the two terms in the quotient rule. The denominator
is sampled independently, while the numerator is a conditioned row. -/

@[expose] public noncomputable section

open MeasureTheory Filter
open scoped ENNReal NNReal ComplexConjugate

namespace NHBandPoisson

variable {J : Type*} [Fintype J]

def probeNormalizedForm (a : J → ℂ) (c : ℂ) (r : ℝ) (x : J → ℂ) :=
  (gaussianRowAction a x + c) / (r:ℂ)

theorem integrable_probeNormalizedForm (σ : ℝ≥0) (a : J → ℂ) (c : ℂ) (r : ℝ) :
    Integrable (probeNormalizedForm a c r) (probeGaussianLaw J σ) :=
  ((memLp_two_gaussianRowAffine σ a c).integrable (by norm_num)).div_const _

theorem integral_norm_probeNormalizedForm (σ : ℝ≥0) (a : J → ℂ) (c : ℂ) {r : ℝ}
    (hr : 0 < r) :
    (∫ x, ‖probeNormalizedForm a c r x‖ ∂probeGaussianLaw J σ) = probeAffineMean σ a c / r := by
  simp only [probeNormalizedForm,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr,
    integral_div,probeAffineMean]

theorem probeDerivativeRatio_free_log (σ : ℝ≥0) (a d : J → ℂ) (u c x g : ℂ)
    (ha : 0 < probeGaussianScale σ a) {D s : ℝ} (hD : 0 < D) (hs : 0 ≤ s) :
    (∫⁻ y, ENNReal.ofReal (poissonProbeLog (probeDerivativeRatio x
      (probeNormalizedForm a (-u) (probeGaussianScale σ a) y) g (probeNormalizedForm d c D y)))
      ∂probeGaussianLaw J σ) ≤
    ENNReal.ofReal (10 + 2*s + ‖x‖ + Real.exp (-s)*‖g‖ +
      Real.exp (-s) * (probeAffineMean σ d c / D)) := by
  let μ := probeGaussianLaw J σ
  let Y := probeNormalizedForm a (-u) (probeGaussianScale σ a)
  let H := probeNormalizedForm d c D
  let C := 1 + 2*s + ‖x‖ + Real.exp (-s)*‖g‖
  let f (y : J → ℂ) := C + Real.exp (-s) * ‖H y‖
  have hf : Integrable f μ := (integrable_const _).add
    ((integrable_probeNormalizedForm σ d c D).norm.const_mul _)
  have hf₀ (y : J → ℂ) : 0 ≤ f y := by unfold f C; positivity
  have hg : Measurable (fun y ↦ negativeLogNorm (Y y)) :=
    measurable_negativeLogNorm.comp
      (((continuous_gaussianRowAction a).add continuous_const).div_const _).measurable
  have hy : (∫⁻ y, negativeLogNorm (Y y) ∂μ) ≤ ENNReal.ofReal 3 :=
    lintegral_probeGaussian_negativeLog σ a ha u
  refine le_trans (b := ∫⁻ y, ENNReal.ofReal (f y) + ENNReal.ofReal 3 * negativeLogNorm (Y y)
    ∂μ) (lintegral_mono fun y ↦ ?_) ?_
  · refine (ENNReal.ofReal_le_ofReal (probeDerivativeRatio_log_le x (Y y) g (H y) hs)).trans_eq ?_
    rw [← add_assoc,ENNReal.ofReal_add (hf₀ y)
      (mul_nonneg (by norm_num) (poissonProbeLog_nonneg _)),ENNReal.ofReal_mul (by norm_num),
      ofReal_poissonProbeLog_inv]
  rw [lintegral_add_right _ (hg.const_mul _),lintegral_const_mul _ hg,
    ← ofReal_integral_eq_lintegral_ofReal hf (ae_of_all _ hf₀)]
  refine (add_le_add le_rfl (mul_le_mul_right hy _)).trans_eq ?_
  have he : (∫ y, f y ∂μ) = C + Real.exp (-s) * (probeAffineMean σ d c / D) := by
    unfold f μ H
    rw [integral_add (integrable_const _)
      ((integrable_probeNormalizedForm σ d c D).norm.const_mul _),integral_const,
      probReal_univ,one_smul,integral_const_mul,integral_norm_probeNormalizedForm σ d c hD]
  rw [← ENNReal.ofReal_mul (by norm_num),← ENNReal.ofReal_add (integral_nonneg hf₀)
      (by norm_num),he]
  congr 1
  unfold C
  ring

end NHBandPoisson

