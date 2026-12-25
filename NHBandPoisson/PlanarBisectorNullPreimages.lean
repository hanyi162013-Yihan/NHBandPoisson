module

public import NHBandPoisson.QuadraticNullPreimages
public import NHBandPoisson.RealBisectorTime
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

/-! Given one fixed planar point, the real bisector time of a
second point pulls back Lebesgue-null time sets to area zero. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory Set
open scoped ENNReal

namespace NHBandPoisson

theorem volume_preimage_realBisectorTime_sub_eq_zero (z : ℂ) (c : ℝ)
    {A : Set ℝ} (hA : MeasurableSet A) (hNull : volume A = 0) :
    (volume : Measure ℂ) ((fun w ↦ realBisectorTime (w,z)-c) ⁻¹' A) = 0 := by
  let G (w : ℂ) := realBisectorTime (w,z)-c
  let e := Complex.measurableEquivRealProd
  let B := e.symm ⁻¹' (G ⁻¹' A)
  have hG : Measurable G :=
    (measurable_realBisectorTime.comp (measurable_id.prodMk measurable_const)).sub_const c
  have hB : MeasurableSet B := e.symm.measurable (hG hA)
  change (volume : Measure ℂ) (G ⁻¹' A) = 0
  rw [← Complex.volume_preserving_equiv_real_prod.symm.map_eq,Measure.map_apply e.symm.measurable (hG hA)]
  change (volume : Measure (ℝ × ℝ)) B = 0
  rw [Measure.volume_eq_prod,Measure.prod_apply hB]
  have hAE : (fun x ↦ (volume : Measure ℝ) (Prod.mk x ⁻¹' B)) =ᵐ[volume] 0 := by
    have hNe : ∀ᵐ x ∂(volume : Measure ℝ), x ≠ z.re := by
      rw [ae_iff,show {x : ℝ | ¬x ≠ z.re} = {z.re} by ext x; simp,measure_singleton]
    filter_upwards [hNe] with x hx
    let d := 2*(z.re-x)
    let a := -(d⁻¹)
    let b := (‖z‖^2-x^2)/d-c
    have hD : d ≠ 0 := mul_ne_zero (by norm_num) (sub_ne_zero.mpr hx.symm)
    have ha : a ≠ 0 := neg_ne_zero.mpr (inv_ne_zero hD)
    have hSlice : Prod.mk x ⁻¹' B = (fun y : ℝ ↦ a*y^2+b) ⁻¹' A := by
      ext y
      change G (⟨x,y⟩ : ℂ) ∈ A ↔ a*y^2+b ∈ A
      have he : G (⟨x,y⟩ : ℂ) = a*y^2+b := by
        change (‖z‖^2-‖(⟨x,y⟩ : ℂ)‖^2)/d-c = _
        have hW : ‖(⟨x,y⟩ : ℂ)‖^2 = x*x+y*y := by
          rw [Complex.sq_norm,Complex.normSq_apply]
        rw [hW]
        dsimp [a,b]
        ring
      rw [he]
    change (volume : Measure ℝ) (Prod.mk x ⁻¹' B) = 0
    rw [hSlice]
    exact volume_preimage_affine_square_eq_zero hA hNull ha
  rw [lintegral_congr_ae hAE]
  exact lintegral_zero

end NHBandPoisson
