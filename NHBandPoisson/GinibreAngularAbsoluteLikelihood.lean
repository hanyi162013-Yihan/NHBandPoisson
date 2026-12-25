module

public import NHBandPoisson.GinibreRetainedMeasureTransfer
public import NHBandPoisson.GinibreComplexAngularMultiplier

/-! The absolute angular multiplier transfers retained moments by a
single uniform square-integrability bound. -/

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal

namespace NHBandPoisson

variable {Ω : Type*} [MeasurableSpace Ω]

def ginibreAngularAbsoluteLikelihood (c u : Ω → ℝ) (x : Ω) : ℝ≥0∞ :=
  ENNReal.ofReal (c x*Real.exp (u x))

theorem measurable_ginibreAngularAbsoluteLikelihood (c u : Ω → ℝ)
    (hc : Measurable c) (hu : Measurable u) : Measurable (ginibreAngularAbsoluteLikelihood c u) :=
  (hc.mul (Real.measurable_exp.comp hu)).ennreal_ofReal

theorem ofReal_norm_ginibreCutoffAngularMultiplier (c u θ : Ω → ℝ) (x : Ω) (hc : 0≤c x) :
    ENNReal.ofReal ‖(c x:ℂ)*ginibreComplexAngularMultiplier (u x) (θ x)‖=
      ginibreAngularAbsoluteLikelihood c u x := by
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg hc,ginibreComplexAngularMultiplier,Complex.norm_exp]
  simp only [Complex.add_re,Complex.ofReal_re,Complex.mul_re,Complex.I_re,Complex.I_im,Complex.ofReal_im,
    zero_mul,mul_zero,sub_zero,add_zero,ginibreAngularAbsoluteLikelihood]

theorem lintegral_ginibreAngularAbsoluteLikelihood_sq_le (ν : Measure Ω) [IsProbabilityMeasure ν]
    (c u : Ω → ℝ) (hc : ∀ x, c x∈Set.Icc (0:ℝ) 1) {P B : ℝ} (hP : 2≤P)
    (hI : Integrable (fun x ↦ Real.exp (P*|u x|)-1) ν)
    (hMean : (∫ x, Real.exp (P*|u x|)-1 ∂ν)≤B) :
    (∫⁻ x, (ginibreAngularAbsoluteLikelihood c u x)^2 ∂ν)≤ENNReal.ofReal (1+B) := by
  let f (x : Ω) := Real.exp (P*|u x|)
  have hF : Integrable f ν := by
    have h := hI.add (integrable_const (1:ℝ) (μ:=ν))
    apply h.congr
    exact ae_of_all _ fun x ↦ (show Real.exp (P*|u x|)-1+1=f x from sub_add_cancel _ _)
  have h₀ (x : Ω) : 0≤f x := Real.exp_nonneg _
  have hPt (x : Ω) : (ginibreAngularAbsoluteLikelihood c u x)^2≤ENNReal.ofReal (f x) := by
    unfold ginibreAngularAbsoluteLikelihood
    rw [← ENNReal.ofReal_pow (mul_nonneg (hc x).1 (Real.exp_nonneg _))]
    apply ENNReal.ofReal_le_ofReal
    refine (pow_le_pow_left₀ (mul_nonneg (hc x).1 (Real.exp_nonneg _))
      (mul_le_of_le_one_left (Real.exp_nonneg _) (hc x).2) 2).trans ?_
    rw [← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    change (2:ℝ)*u x≤P*|u x|
    exact (mul_le_mul_of_nonneg_left (le_abs_self _) (by norm_num)).trans
      (mul_le_mul_of_nonneg_right hP (abs_nonneg _))
  refine (lintegral_mono hPt).trans ?_
  rw [← ofReal_integral_eq_lintegral_ofReal hF (ae_of_all _ h₀)]
  apply ENNReal.ofReal_le_ofReal
  have he : (∫ x, f x ∂ν)=(∫ x, Real.exp (P*|u x|)-1 ∂ν)+1 := by
    change (∫ x, f x ∂ν)=(∫ x, f x-1 ∂ν)+1
    have h1 : (∫ _ : Ω, (1:ℝ) ∂ν)=1 := by simp
    rw [integral_sub hF (integrable_const _),h1,sub_add_cancel]
  rw [he,add_comm 1 B]
  exact add_le_add hMean le_rfl

end NHBandPoisson
