module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-! A Fubini identity for the triangle that describes adjoining
nonnegative gaps on the arc. -/

@[expose] public noncomputable section

open MeasureTheory Set

namespace NHBandPoisson

theorem crossoverArc_integral_triangle_swap (F : ℝ×ℝ→ℝ) (hF : Continuous F)
    {d : ℝ} (hd : 0≤d) :
    (∫ x in (0:ℝ)..d, ∫ y in (0:ℝ)..(d-x), F (x,y)) =
      ∫ y in (0:ℝ)..d, ∫ x in (0:ℝ)..(d-y), F (x,y) := by
  let S := Ioc (0:ℝ) d
  let μ : Measure ℝ := volume.restrict S
  let E : Set (ℝ×ℝ) := {p | p.1+p.2≤d}
  have hE : MeasurableSet E := measurableSet_le (measurable_fst.add measurable_snd) measurable_const
  let G := E.indicator F
  have hFc : IntegrableOn F (Icc (0:ℝ) d ×ˢ Icc (0:ℝ) d) :=
    hF.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have hFr : Integrable F (μ.prod μ) := by
    change Integrable F ((volume.restrict S).prod (volume.restrict S))
    rw [Measure.prod_restrict,← Measure.volume_eq_prod]
    exact hFc.mono_set (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  have hG : Integrable G (μ.prod μ) := hFr.indicator hE
  have hInner {f : ℝ→ℝ} {x : ℝ} (hx : x∈S) :
      (∫ y, (Iic (d-x)).indicator f y ∂μ) = ∫ y in (0:ℝ)..(d-x), f y := by
    change (∫ y, (Iic (d-x)).indicator f y ∂(volume.restrict S)) = _
    rw [integral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic,
      intervalIntegral.integral_of_le (sub_nonneg.mpr hx.2)]
    congr 2
    ext y
    constructor
    · intro hy
      exact ⟨hy.2.1,hy.1⟩
    · intro hy
      exact ⟨hy.2, hy.1,hy.2.trans (sub_le_self d hx.1.le)⟩
  have hLeft (x : ℝ) (hx : x∈S) :
      (∫ y, G (x,y) ∂μ) = ∫ y in (0:ℝ)..(d-x), F (x,y) := by
    convert hInner (f:=fun y ↦ F (x,y)) hx using 1
    apply integral_congr_ae
    exact .of_forall fun y ↦ by
      have h : (x,y)∈E ↔ y∈Iic (d-x) := by
        change x+y≤d ↔ y≤d-x
        constructor <;> intro h <;> linarith
      simp only [G, Set.indicator, h]
  have hRight (y : ℝ) (hy : y∈S) :
      (∫ x, G (x,y) ∂μ) = ∫ x in (0:ℝ)..(d-y), F (x,y) := by
    convert hInner (f:=fun x ↦ F (x,y)) hy using 1
    apply integral_congr_ae
    exact .of_forall fun x ↦ by
      have h : (x,y)∈E ↔ x∈Iic (d-y) := by
        change x+y≤d ↔ x≤d-y
        constructor <;> intro h <;> linarith
      simp only [G, Set.indicator, h]
  rw [intervalIntegral.integral_of_le hd,intervalIntegral.integral_of_le hd]
  calc
    _ = ∫ x, (∫ y, G (x,y) ∂μ) ∂μ := (setIntegral_congr_fun measurableSet_Ioc hLeft).symm
    _ = ∫ y, (∫ x, G (x,y) ∂μ) ∂μ :=
      integral_integral_swap (f:=fun x y ↦ G (x,y)) hG
    _ = _ := setIntegral_congr_fun measurableSet_Ioc hRight

theorem crossoverArc_integral_upper_triangle_swap (F : ℝ×ℝ→ℝ) (hF : Continuous F)
    {d : ℝ} (hd : 0≤d) :
    (∫ x in (0:ℝ)..d, ∫ y in x..d, F (x,y)) =
      ∫ y in (0:ℝ)..d, ∫ x in (0:ℝ)..y, F (x,y) := by
  let G (p : ℝ×ℝ) := F (p.1,d-p.2)
  have hG : Continuous G := hF.comp (continuous_fst.prodMk (continuous_const.sub continuous_snd))
  have hInner (x : ℝ) : (∫ y in (0:ℝ)..(d-x), G (x,y)) =
      ∫ y in x..d, F (x,y) := by
    simpa only [sub_sub_cancel,sub_zero] using intervalIntegral.integral_comp_sub_left
      (fun z ↦ F (x,z)) (a:=0) (b:=d-x) d
  have hOut : (∫ y in (0:ℝ)..d, ∫ x in (0:ℝ)..(d-y), G (x,y)) =
      ∫ y in (0:ℝ)..d, ∫ x in (0:ℝ)..y, F (x,y) := by
    simpa only [sub_self,sub_zero] using intervalIntegral.integral_comp_sub_left
      (fun z ↦ ∫ x in (0:ℝ)..z, F (x,z)) (a:=0) (b:=d) d
  simpa only [hInner,hOut] using crossoverArc_integral_triangle_swap G hG hd

end NHBandPoisson
