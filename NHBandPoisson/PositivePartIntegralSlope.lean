module

public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! The two one-sided slopes of the integral of a positive part
recover the strict and nonstrict distribution functions. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace NHBandPoisson

def positivePartIntegral {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (Y : Ω → ℝ) (x : ℝ) : ℝ :=
  ∫ ω, max (x-Y ω) 0 ∂μ

private theorem integrable_positivePartIntegral_integrand {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] {Y : Ω → ℝ} (hY : Measurable Y)
    (hNonneg : ∀ᵐ ω ∂μ, 0 ≤ Y ω) (x : ℝ) :
    Integrable (fun ω ↦ max (x-Y ω) 0) μ := by
  have hm : Measurable (fun ω ↦ max (x-Y ω) 0) :=
    (measurable_const.sub hY).max measurable_const
  refine (integrable_const (max x 0)).mono' hm.aestronglyMeasurable ?_
  filter_upwards [hNonneg] with ω hω
  rw [Real.norm_eq_abs,abs_of_nonneg (le_max_right _ _)]
  exact max_le_max (sub_le_self _ hω) le_rfl

private theorem norm_positivePart_slope_le_one (x c y : ℝ) :
    ‖(max (c-y) 0-max (x-y) 0)/(c-x)‖ ≤ 1 := by
  have h : |max (c-y) 0-max (x-y) 0| ≤ |c-x| := by
    have hh := abs_max_sub_max_le_max (c-y) 0 (x-y) 0
    simpa only [show c-y-(x-y) = c-x by ring,sub_self,abs_zero,max_eq_left (abs_nonneg (c-x))] using hh
  by_cases hc : c = x
  · subst c
    simp
  · rw [Real.norm_eq_abs,abs_div,div_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr hc)),one_mul]
    exact h

private theorem positivePart_slope_eq_one {x c y : ℝ} (hc : c ≠ x) (hx : y ≤ x) (hy : y ≤ c) :
    (max (c-y) 0-max (x-y) 0)/(c-x) = 1 := by
  rw [max_eq_left (sub_nonneg.mpr hy),max_eq_left (sub_nonneg.mpr hx),
    show c-y-(x-y) = c-x by ring,div_self (sub_ne_zero.mpr hc)]

private theorem positivePart_slope_eq_zero {x c y : ℝ} (hx : x ≤ y) (hy : c ≤ y) :
    (max (c-y) 0-max (x-y) 0)/(c-x) = 0 := by
  rw [max_eq_right (sub_nonpos.mpr hy),max_eq_right (sub_nonpos.mpr hx),sub_self,zero_div]

private theorem tendsto_positivePart_slope_right (x y : ℝ) :
    Tendsto (fun c ↦ (max (c-y) 0-max (x-y) 0)/(c-x)) (𝓝[>] x)
      (𝓝 ((Iic x).indicator (1:ℝ → ℝ) y)) := by
  by_cases h : y ≤ x
  · rw [indicator_of_mem (mem_Iic.mpr h)]
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin] with c (hc : x < c)
    exact (positivePart_slope_eq_one hc.ne' h (h.trans hc.le)).symm
  · rw [indicator_of_notMem (fun hy ↦ h (mem_Iic.mp hy))]
    apply tendsto_const_nhds.congr'
    filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (lt_of_not_ge h))] with c (hc : c < y)
    exact (positivePart_slope_eq_zero (le_of_not_ge h) hc.le).symm

private theorem tendsto_positivePart_slope_left (x y : ℝ) :
    Tendsto (fun c ↦ (max (c-y) 0-max (x-y) 0)/(c-x)) (𝓝[<] x)
      (𝓝 ((Iio x).indicator (1:ℝ → ℝ) y)) := by
  by_cases h : y < x
  · rw [indicator_of_mem (mem_Iio.mpr h)]
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (lt_mem_nhds h)]
      with c (hc : c < x) (hcy : y < c)
    exact (positivePart_slope_eq_one hc.ne h.le hcy.le).symm
  · rw [indicator_of_notMem (fun hy ↦ h (mem_Iio.mp hy))]
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin] with c (hc : c < x)
    exact (positivePart_slope_eq_zero (le_of_not_gt h) (hc.le.trans (le_of_not_gt h))).symm

set_option maxHeartbeats 6000000 in
theorem positivePartIntegral_hasDerivAt_eq_cdf {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] {Y : Ω → ℝ} (hY : Measurable Y)
    (hNonneg : ∀ᵐ ω ∂μ, 0 ≤ Y ω) {x d : ℝ} (hD : HasDerivAt (positivePartIntegral μ Y) d x) :
    d = μ.real (Y ⁻¹' Iic x) ∧ d = μ.real (Y ⁻¹' Iio x) := by
  let Z (c : ℝ) (ω : Ω) := (max (c-Y ω) 0-max (x-Y ω) 0)/(c-x)
  have hInt (c : ℝ) : (∫ ω,Z c ω ∂μ) = slope (positivePartIntegral μ Y) x c := by
    unfold Z
    rw [slope_def_field,positivePartIntegral,positivePartIntegral,integral_div,integral_sub
      (integrable_positivePartIntegral_integrand μ hY hNonneg c)
      (integrable_positivePartIntegral_integrand μ hY hNonneg x)]
  have hM (c : ℝ) : AEStronglyMeasurable (Z c) μ := by
    have hP (b : ℝ) : Measurable (fun ω ↦ max (b-Y ω) 0) := (measurable_const.sub hY).max measurable_const
    exact (((hP c).sub (hP x)).div_const (c-x)).aestronglyMeasurable
  have hB (c : ℝ) : ∀ᵐ ω ∂μ, ‖Z c ω‖ ≤ 1 := ae_of_all _ fun ω ↦ norm_positivePart_slope_le_one x c (Y ω)
  have hApply (s : Set ℝ) (hs : MeasurableSet s) (l : Filter ℝ) [l.IsCountablyGenerated]
      (h : ∀ ω, Tendsto (fun c ↦ Z c ω) l (𝓝 (s.indicator (1:ℝ → ℝ) (Y ω)))) :
      Tendsto (slope (positivePartIntegral μ Y) x) l (𝓝 (μ.real (Y ⁻¹' s))) := by
    have hT := tendsto_integral_filter_of_norm_le_const (μ:=μ)
      (Eventually.of_forall hM) ⟨1,Eventually.of_forall hB⟩ (ae_of_all _ h)
    have he : (fun ω ↦ s.indicator (1:ℝ → ℝ) (Y ω)) = (Y ⁻¹' s).indicator (1:Ω → ℝ) := by
      funext ω
      by_cases hω : Y ω ∈ s
      · rw [indicator_of_mem hω,indicator_of_mem (show ω ∈ Y ⁻¹' s from hω)]
        rfl
      · rw [indicator_of_notMem hω,indicator_of_notMem (show ω ∉ Y ⁻¹' s from hω)]
    rw [he,integral_indicator_one (hY hs)] at hT
    exact hT.congr hInt
  exact ⟨tendsto_nhds_unique (hD.tendsto_slope.mono_left (nhdsGT_le_nhdsNE _))
      (hApply (Iic x) measurableSet_Iic _ fun ω ↦ tendsto_positivePart_slope_right x (Y ω)),
    tendsto_nhds_unique (hD.tendsto_slope.mono_left (nhdsLT_le_nhdsNE _))
      (hApply (Iio x) measurableSet_Iio _ fun ω ↦ tendsto_positivePart_slope_left x (Y ω))⟩

end NHBandPoisson
