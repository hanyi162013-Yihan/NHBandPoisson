module

public import NHBandPoisson.DensityDerivativeBounds
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Measure.Haar.Unique

/-! Tail increments recover the underlying density, and convolution
with a finite density can be written in either order. -/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped Interval ENNReal

namespace NHBandPoisson

theorem measure_eq_withDensity_of_tail_integral {P : Measure ℝ} [IsFiniteMeasure P]
    {g : ℝ → ℝ} (hI : Integrable g) (hg₀ : ∀ t, 0 ≤ g t)
    (hTail : ∀ s t, P.real (Ioi s)-P.real (Ioi t) = ∫ x in s..t, g x) :
    P = volume.withDensity (fun t ↦ ENNReal.ofReal (g t)) := by
  apply Measure.ext_of_Ioc
  intro s t hst
  have h := hTail s t
  rw [← Ioc_union_Ioi_eq_Ioi hst.le,
    measureReal_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi,add_sub_cancel_right,
    intervalIntegral.integral_of_le hst.le] at h
  rw [withDensity_apply _ measurableSet_Ioc,
    ← ofReal_integral_eq_lintegral_ofReal hI.integrableOn (ae_of_all _ hg₀),
    ← h,measureReal_def,ENNReal.ofReal_toReal (measure_ne_top P _)]

theorem integral_comp_sub_left_volume (F : ℝ → ℝ) (t : ℝ) :
    (∫ y, F (t-y)) = ∫ y, F y := by
  have h := integral_neg_eq_self (μ:=(volume : Measure ℝ)) (f:=fun y ↦ F (t+y))
  change (∫ y, F (t+ -y)) = (∫ y, F (t+y)) at h
  simp only [← sub_eq_add_neg] at h
  rw [h]
  exact integral_add_left_eq_self (μ:=(volume : Measure ℝ)) (f:=F) t

theorem integral_shift_of_map_eq_withDensity_comm
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {Y : Ω → ℝ} (hY : Measurable Y)
    {f g : ℝ → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hf₀ : ∀ t, 0 ≤ f t) (hg₀ : ∀ t, 0 ≤ g t)
    (hMap : μ.map Y = volume.withDensity (fun x ↦ ENNReal.ofReal (f x))) (t : ℝ) :
    (∫ ω, g (t-Y ω) ∂μ) = ∫ y, f (t-y) ∂volume.withDensity (fun x ↦ ENNReal.ofReal (g x)) := by
  let F (x : ℝ) := f x*g (t-x)
  have hgM : Measurable (fun x : ℝ ↦ g (t-x)) :=
    hg.comp (measurable_const.sub measurable_id : Measurable (fun x : ℝ ↦ t-x))
  have h₁ : (∫ ω, g (t-Y ω) ∂μ) = ∫ x, F x := by
    rw [← integral_map hY.aemeasurable hgM.aestronglyMeasurable,hMap,
      integral_withDensity_eq_integral_toReal_smul hf.ennreal_ofReal (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    simp only [F,ENNReal.toReal_ofReal (hf₀ _),smul_eq_mul]
  rw [h₁,integral_withDensity_eq_integral_toReal_smul hg.ennreal_ofReal (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top),
    ← integral_comp_sub_left_volume F t]
  simp only [F,sub_sub_cancel,ENNReal.toReal_ofReal (hg₀ _),smul_eq_mul,mul_comm]

end NHBandPoisson
