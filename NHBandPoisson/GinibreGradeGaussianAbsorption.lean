module

public import NHBandPoisson.GinibreGradeCircleRemainder
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

/-! The radius proportional to the reciprocal square root of the
aspect parameter leaves half of the Schur Gaussian for integration. -/

@[expose] public noncomputable section

open Polynomial MeasureTheory
open scoped ENNReal Polynomial

namespace NHBandPoisson

theorem ginibre_weighted_positive_grades_le (p : ℂ[X]) {h c C H B κ X Y D l : ℝ}
    (hh : 0 < h) (hc : 0 < c) (hRadius : h ≤ c^2)
    (hC : 0 ≤ C) (hB : 0 ≤ B) (hX : 0 ≤ X)
    (hSmall : C*H*c^2 ≤ 1/4) (hκ : κ^2 ≤ H*h*(1+X))
    (hCost : 3*X/4-D ≤ Y)
    (hCircle : ∀ ω : ℂ, ‖p.eval ω‖ ≤ B*Real.exp (C*(1+l^2+‖ω‖^2*κ^2))) :
    Real.exp (-Y)*‖p.eval 1-p.eval 0‖ ≤
      (2*B*(Real.sqrt h/c)*Real.exp (C*(1+l^2)+1/4+D))*Real.exp (-X/2) := by
  let r := c/Real.sqrt h
  have hsh : 0 < Real.sqrt h := Real.sqrt_pos.mpr hh
  have hr : 1 ≤ r := by
    unfold r
    apply (le_div_iff₀ hsh).2
    rw [one_mul]
    exact Real.sqrt_le_left hc.le |>.2 hRadius
  have hWeight : C*(r^2*κ^2) ≤ (1/4)*(1+X) := by
    calc
      _ ≤ C*(r^2*(H*h*(1+X))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hκ (sq_nonneg _)) hC
      _ = (C*H*c^2)*(1+X) := by
        unfold r
        rw [div_pow,Real.sq_sqrt hh.le]
        field_simp [hh.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_right hSmall (by positivity)
  let Λ := B*Real.exp (C*(1+l^2+r^2*κ^2))
  have hDet := norm_ginibrePolynomial_eval_one_sub_eval_zero_le_of_circle p hr
    (C:=Λ) (fun ω hω ↦ by simpa only [hω] using hCircle ω)
  have hExp : -Y+C*(1+l^2+r^2*κ^2) ≤ (C*(1+l^2)+1/4+D)+(-X/2) := by
    linarith only [hWeight,hCost,mul_add C (1+l^2) (r^2*κ^2),
      mul_add (1/4:ℝ) 1 X,mul_one (1/4:ℝ)]
  have hPref : 0 ≤ 2*B*(Real.sqrt h/c) := by positivity
  calc
    _ ≤ Real.exp (-Y)*(2*Λ/r) := mul_le_mul_of_nonneg_left hDet (Real.exp_nonneg _)
    _ = (2*B*(Real.sqrt h/c))*Real.exp (-Y+C*(1+l^2+r^2*κ^2)) := by
      unfold Λ r
      rw [Real.exp_add]
      field_simp [hc.ne',hsh.ne']
    _ ≤ (2*B*(Real.sqrt h/c))*Real.exp ((C*(1+l^2)+1/4+D)+(-X/2)) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hExp) hPref
    _ = _ := by rw [Real.exp_add,← mul_assoc]

theorem lintegral_ginibre_weighted_positive_grades_le {V : Type*} [MeasurableSpace V]
    (μ : Measure V) (p : V → ℂ[X]) (κ X Y : V → ℝ) {h c C H B D l : ℝ}
    (hh : 0 < h) (hc : 0 < c) (hRadius : h ≤ c^2) (hC : 0 ≤ C) (hB : 0 ≤ B)
    (hSmall : C*H*c^2 ≤ 1/4) (hX : ∀ v, 0 ≤ X v) (hκ : ∀ v, (κ v)^2 ≤ H*h*(1+X v))
    (hCost : ∀ v, 3*X v/4-D ≤ Y v)
    (hCircle : ∀ v ω, ‖(p v).eval ω‖ ≤ B*Real.exp (C*(1+l^2+‖ω‖^2*(κ v)^2))) :
    (∫⁻ v, ENNReal.ofReal (Real.exp (-Y v)*‖(p v).eval 1-(p v).eval 0‖) ∂μ) ≤
      ENNReal.ofReal (2*B*(Real.sqrt h/c)*Real.exp (C*(1+l^2)+1/4+D)) *
        (∫⁻ v, ENNReal.ofReal (Real.exp (-X v/2)) ∂μ) := by
  let A := 2*B*(Real.sqrt h/c)*Real.exp (C*(1+l^2)+1/4+D)
  have hA : 0 ≤ A := by unfold A; positivity
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun v ↦ ?_
  rw [← ENNReal.ofReal_mul hA]
  exact ENNReal.ofReal_le_ofReal (ginibre_weighted_positive_grades_le (p v) hh hc hRadius hC hB
    (hX v) hSmall (hκ v) (hCost v) (hCircle v))

end NHBandPoisson
