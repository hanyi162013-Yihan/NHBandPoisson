module

public import NHBandPoisson.LaplaceNonnegativeConvolution
public import NHBandPoisson.NonnegativeLaplaceUniqueness
public import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
public import Mathlib.Tactic.Ring

/-! Exponential weighting reduces uniqueness for nonnegative
functions to uniqueness for finite measures. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal

namespace NHBandPoisson

theorem realLaplaceWeight_add_rate (u v x : ℝ) :
    realLaplaceWeight (u+v) x = realLaplaceWeight u x*realLaplaceWeight v x := by
  unfold realLaplaceWeight
  rw [show -(u+v)*x = -u*x+ -v*x by ring,Real.exp_add,ENNReal.ofReal_mul (Real.exp_pos _).le]

set_option maxHeartbeats 3600000 in
theorem ae_eq_of_nonnegative_functionLaplace {f g : ℝ → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g)
    (hf₀ : ∀ x < (0:ℝ), f x = 0) (hg₀ : ∀ x < (0:ℝ), g x = 0)
    (hFin : (∫⁻ x, realLaplaceWeight 1 x*f x) ≠ ∞)
    (h : ∀ u > (0:ℝ), (∫⁻ x, realLaplaceWeight u x*f x) =
      (∫⁻ x, realLaplaceWeight u x*g x)) :
    f =ᵐ[volume] g := by
  let T (a : ℝ → ℝ≥0∞) := volume.withDensity (fun x ↦ realLaplaceWeight 1 x*a x)
  have hTF (a : ℝ → ℝ≥0∞) : T a univ = ∫⁻ x, realLaplaceWeight 1 x*a x := by
    unfold T
    rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
  haveI : IsFiniteMeasure (T f) := ⟨by rw [hTF]; exact hFin.lt_top⟩
  haveI : IsFiniteMeasure (T g) := ⟨by rw [hTF,← h 1 zero_lt_one]; exact hFin.lt_top⟩
  have hSupport (a : ℝ → ℝ≥0∞) (ha : ∀ x < (0:ℝ), a x = 0) : ∀ᵐ x ∂T a, 0 ≤ x := by
    rw [ae_iff]
    have he : {x : ℝ | ¬0 ≤ x} = Iio 0 := by ext x; exact not_le
    rw [he]
    unfold T
    rw [withDensity_apply _ measurableSet_Iio]
    trans ∫⁻ _x in Iio (0:ℝ), (0:ℝ≥0∞)
    · apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Iio (a:=(0:ℝ)))] with x hx
      rw [ha x hx,mul_zero]
    · exact lintegral_zero
  have hIntegral (a : ℝ → ℝ≥0∞) (ha : Measurable a) (u : ℝ) :
      (∫ x, Real.exp (-u*x) ∂T a) = (∫⁻ x, realLaplaceWeight (u+1) x*a x).toReal := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun x ↦ (Real.exp_pos (-u*x)).le)
      (Real.continuous_exp.measurable.comp (measurable_id.const_mul (-u))).aestronglyMeasurable]
    congr 1
    change (∫⁻ x, realLaplaceWeight u x ∂T a) = _
    unfold T
    have hm : Measurable (fun x ↦ realLaplaceWeight 1 x*a x) := (measurable_realLaplaceWeight 1).mul ha
    rw [lintegral_withDensity_eq_lintegral_mul volume hm (measurable_realLaplaceWeight u)]
    apply lintegral_congr
    intro x
    rw [realLaplaceWeight_add_rate]
    change realLaplaceWeight 1 x*a x*realLaplaceWeight u x =
      realLaplaceWeight u x*realLaplaceWeight 1 x*a x
    ac_rfl
  have he : T f = T g := by
    apply measure_eq_of_nonnegative_laplace (hSupport f hf₀) (hSupport g hg₀)
    intro u hu
    rw [hIntegral f hf,hIntegral g hg,h (u+1) (add_pos_of_nonneg_of_pos hu zero_lt_one)]
  have hEq := (withDensity_eq_iff_of_sigmaFinite ((measurable_realLaplaceWeight 1).mul hf).aemeasurable
    ((measurable_realLaplaceWeight 1).mul hg).aemeasurable).mp he
  filter_upwards [hEq] with x hx
  change realLaplaceWeight 1 x*f x = realLaplaceWeight 1 x*g x at hx
  have h0 : realLaplaceWeight 1 x ≠ 0 := (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
  have hTop : realLaplaceWeight 1 x ≠ ∞ := ENNReal.ofReal_ne_top
  exact (ENNReal.mul_right_inj h0 hTop).mp hx

end NHBandPoisson
