module

public import NHBandPoisson.LaplaceNonnegativeConvolution
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-! The nonnegative gamma power kernel gives a negative power of
the Laplace parameter. At shape one it gives the distribution function. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal

namespace NHBandPoisson

def gammaPowerKernel (a : ℝ) (x : ℝ) : ℝ≥0∞ :=
  if 0 < x then ENNReal.ofReal (x^(a-1)/Real.Gamma a) else 0

theorem measurable_gammaPowerKernel (a : ℝ) : Measurable (gammaPowerKernel a) := by
  have h : gammaPowerKernel a = fun x ↦ if 0 < x then
      ENNReal.ofReal (Real.exp (Real.log x*(a-1))/Real.Gamma a) else 0 := by
    funext x
    by_cases hx : 0 < x
    · rw [gammaPowerKernel,ite_eq_left hx,ite_eq_left hx,Real.rpow_def_of_pos hx]
    · rw [gammaPowerKernel,ite_eq_right hx,ite_eq_right hx]
  rw [h]
  exact Measurable.ite measurableSet_Ioi
    ((Real.continuous_exp.measurable.comp (Real.measurable_log.mul_const _)).div_const _).ennreal_ofReal
    measurable_const

theorem lintegral_realLaplaceWeight_mul_gammaPowerKernel {a u : ℝ} (ha : 0 < a) (hu : 0 < u) :
    (∫⁻ x, realLaplaceWeight u x*gammaPowerKernel a x) = ENNReal.ofReal ((1/u)^a) := by
  let F (x : ℝ) := x^(a-1)*Real.exp (-u*x)
  have hG : 0 < Real.Gamma a := Real.Gamma_pos_of_pos ha
  have hFI : IntegrableOn F (Ioi 0) := by
    simpa only [F,Real.rpow_one] using
      integrableOn_rpow_mul_exp_neg_mul_rpow (p:=1) (s:=a-1) (b:=u) (by linarith) zero_lt_one hu
  have hF₀ : 0 ≤ᵐ[volume.restrict (Ioi (0:ℝ))] (fun x ↦ F x/Real.Gamma a) := by
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ)))] with x hx
    exact div_nonneg (mul_nonneg (Real.rpow_nonneg hx.le _) (Real.exp_pos _).le) hG.le
  have hE : (fun x ↦ realLaplaceWeight u x*gammaPowerKernel a x) =
      (Ioi (0:ℝ)).indicator (fun x ↦ ENNReal.ofReal (F x/Real.Gamma a)) := by
    funext x
    by_cases hx : 0 < x
    · rw [indicator_of_mem (show x ∈ Ioi (0:ℝ) from hx),gammaPowerKernel,ite_eq_left hx,realLaplaceWeight,
        ← ENNReal.ofReal_mul (Real.exp_pos _).le]
      congr 1
      unfold F
      ring
    · rw [indicator_of_notMem (show x ∉ Ioi (0:ℝ) from hx),gammaPowerKernel,ite_eq_right hx,mul_zero]
  rw [hE,lintegral_indicator measurableSet_Ioi,
    ← ofReal_integral_eq_lintegral_ofReal (hFI.div_const _) hF₀,integral_div,
    show (∫ x in Ioi (0:ℝ), F x) = (1/u)^a*Real.Gamma a from by
      simpa only [F,neg_mul] using Real.integral_rpow_mul_exp_neg_mul_Ioi ha hu,
    mul_div_cancel_right₀ _ hG.ne']

theorem lintegral_realLaplaceWeight_mul_measure_Iio (P : ProbabilityMeasure ℝ)
    {u : ℝ} (hu : 0 < u) :
    (∫⁻ x, realLaplaceWeight u x*(P : Measure ℝ) (Iio x)) =
      (∫⁻ y, realLaplaceWeight u y ∂(P : Measure ℝ))*ENNReal.ofReal (1/u) := by
  have he (x : ℝ) : nonnegativeRealConvolution (P : Measure ℝ) 1 (gammaPowerKernel 1) x =
      (P : Measure ℝ) (Iio x) := by
    unfold nonnegativeRealConvolution
    rw [← lintegral_indicator_one measurableSet_Iio]
    apply lintegral_congr
    intro y
    change 1*gammaPowerKernel 1 (x-y) = (Iio x).indicator 1 y
    by_cases hy : y < x
    · rw [one_mul,gammaPowerKernel,ite_eq_left (sub_pos.mpr hy),indicator_of_mem (show y ∈ Iio x from hy)]
      norm_num [Real.Gamma_one]
    · rw [one_mul,gammaPowerKernel,ite_eq_right (fun h ↦ hy (sub_pos.mp h)),
        indicator_of_notMem (show y ∉ Iio x from hy)]
  simp_rw [← he]
  rw [lintegral_realLaplaceWeight_mul_nonnegativeRealConvolution _ (f:=1) measurable_const (measurable_gammaPowerKernel 1),
    lintegral_realLaplaceWeight_mul_gammaPowerKernel zero_lt_one hu,Real.rpow_one]
  simp only [Pi.one_apply,mul_one]

end NHBandPoisson
