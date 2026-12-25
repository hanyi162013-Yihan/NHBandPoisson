module

public import NHBandPoisson.IndependentDensityShiftDerivative
public import NHBandPoisson.IntegrableTranslationBounds

/-! Uniform pointwise, Lipschitz and integrated translation bounds
are stable under taking linear combinations and averaging shifts. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped NNReal

namespace NHBandPoisson

structure DensityDerivativeBounds (f : ℝ → ℝ) (K : ℝ) : Prop where
  nonneg : 0 ≤ K
  pointwise : ∀ x, |f x| ≤ K
  lipschitz : ∀ x y, |f x-f y| ≤ K*|x-y|
  translation : IntegrableTranslationBound f K

namespace DensityDerivativeBounds

theorem mono {f : ℝ → ℝ} {K L : ℝ} (hf : DensityDerivativeBounds f K) (h : K ≤ L) :
    DensityDerivativeBounds f L :=
  ⟨hf.nonneg.trans h,fun x ↦ (hf.pointwise x).trans h,
    fun x y ↦ (hf.lipschitz x y).trans (mul_le_mul_of_nonneg_right h (abs_nonneg _)),hf.translation.mono h⟩

theorem lipschitzWith {f : ℝ → ℝ} {K : ℝ} (hf : DensityDerivativeBounds f K) :
    LipschitzWith K.toNNReal f := by
  apply LipschitzWith.of_dist_le_mul
  simpa only [Real.dist_eq,Real.coe_toNNReal _ hf.nonneg] using hf.lipschitz

theorem continuous {f : ℝ → ℝ} {K : ℝ} (hf : DensityDerivativeBounds f K) : Continuous f :=
  hf.lipschitzWith.continuous

theorem const_mul {f : ℝ → ℝ} {K : ℝ} (hf : DensityDerivativeBounds f K) (c : ℝ) :
    DensityDerivativeBounds (fun x ↦ c*f x) (|c| *K) := by
  refine ⟨mul_nonneg (abs_nonneg _) hf.nonneg,?_,?_,hf.translation.const_mul c⟩
  · intro x
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hf.pointwise x) (abs_nonneg _)
  · intro x y
    rw [← mul_sub,abs_mul,mul_assoc]
    exact mul_le_mul_of_nonneg_left (hf.lipschitz x y) (abs_nonneg _)

theorem sub {f g : ℝ → ℝ} {K L : ℝ}
    (hf : DensityDerivativeBounds f K) (hg : DensityDerivativeBounds g L) :
    DensityDerivativeBounds (fun x ↦ f x-g x) (K+L) := by
  refine ⟨add_nonneg hf.nonneg hg.nonneg,fun x ↦ (abs_sub _ _).trans
    (add_le_add (hf.pointwise x) (hg.pointwise x)),?_,hf.translation.sub hg.translation⟩
  intro x y
  rw [show (f x-g x)-(f y-g y) = (f x-f y)-(g x-g y) by ring,add_mul]
  exact (abs_sub _ _).trans (add_le_add (hf.lipschitz x y) (hg.lipschitz x y))

theorem integrable_shift_value {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    {Y : Ω → ℝ} (hY : Measurable Y) {f : ℝ → ℝ} {K : ℝ}
    (hf : DensityDerivativeBounds f K) (x : ℝ) :
    Integrable (fun ω ↦ f (x-Y ω)) μ :=
  Integrable.of_bound (hf.translation.measurable.comp (measurable_const.sub hY)).aestronglyMeasurable K
    (ae_of_all _ fun ω ↦ by rw [Real.norm_eq_abs]; exact hf.pointwise (x-Y ω))

theorem integral_shift {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    {Y : Ω → ℝ} (hY : Measurable Y) {f : ℝ → ℝ} {K : ℝ} (hf : DensityDerivativeBounds f K) :
    DensityDerivativeBounds (fun x ↦ ∫ ω, f (x-Y ω) ∂μ) (K*μ.real univ) := by
  refine ⟨mul_nonneg hf.nonneg measureReal_nonneg,?_,?_,hf.translation.integral_shift_finite μ hY⟩
  · intro x
    rw [← Real.norm_eq_abs]
    have h (ω : Ω) : ‖f (x-Y ω)‖ ≤ K := by
      simpa only [Real.norm_eq_abs] using hf.pointwise (x-Y ω)
    exact norm_integral_le_of_norm_le_const (μ:=μ) (ae_of_all _ h)
  · intro x y
    rw [← integral_sub (hf.integrable_shift_value μ hY x) (hf.integrable_shift_value μ hY y),← Real.norm_eq_abs]
    have hBound (ω : Ω) : ‖f (x-Y ω)-f (y-Y ω)‖ ≤ K*|x-y| := by
      simpa only [Real.norm_eq_abs,sub_sub_sub_cancel_right] using hf.lipschitz (x-Y ω) (y-Y ω)
    have h := norm_integral_le_of_norm_le_const (μ:=μ) (ae_of_all _ hBound)
    exact h.trans_eq (by ring)

theorem hasDerivAt_integral_shift {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    {Y : Ω → ℝ} (hY : Measurable Y) {f g : ℝ → ℝ} {K L : ℝ}
    (hf : DensityDerivativeBounds f K) (hg : DensityDerivativeBounds g L) (h : ∀ x, HasDerivAt f (g x) x)
    (x : ℝ) :
    HasDerivAt (fun t ↦ ∫ ω, f (t-Y ω) ∂μ) (∫ ω, g (x-Y ω) ∂μ) x :=
  hasDerivAt_integral_shift_of_lipschitz hY hf.translation.measurable hg.translation.measurable hf.lipschitzWith x
    (hf.integrable_shift_value μ hY x) (ae_of_all _ fun ω ↦ h (x-Y ω))

end DensityDerivativeBounds

end NHBandPoisson
