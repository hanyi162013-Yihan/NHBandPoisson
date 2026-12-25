module

public import NHBandPoisson.GinibreHaarGaussianStep

/-! A small quartic exponential error preserves a Gaussian envelope. -/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace NHBandPoisson

theorem ginibre_exp_sub_one_le_mul_exp (v : ℝ) :
    Real.exp v-1≤v*Real.exp v := by
  have h : 1-v≤Real.exp (-v) := by linarith only [Real.add_one_le_exp (-v)]
  have h' := mul_le_mul_of_nonneg_right h (Real.exp_nonneg v)
  rw [← Real.exp_add,neg_add_cancel,Real.exp_zero] at h'
  linarith only [h']

theorem ginibre_exp_quartic_error_mul_gaussian_le {c C W S : ℝ}
    (hc : 0<c) (hC : 0<C) (hW : 0<W) (hS : 0≤S) (hS' : C*S≤c/4) (hW' : C≤W*c/4) :
    (Real.exp (C*(W*S^2+S))-1)*Real.exp (-(c*W*S)) ≤
      (C/W)*(2/(c/4)^2+1/(c/4))*Real.exp (-(c/4*W*S)) := by
  let a := c/4
  let t := W*S
  let y := a*t
  let v := C*(W*S^2+S)
  have ha : 0<a := by dsimp [a]; positivity
  have ht : 0≤t := mul_nonneg hW.le hS
  have hy : 0≤y := mul_nonneg ha.le ht
  have hv : 0≤v := by dsimp [v]; positivity
  have hv' : v≤2*y := by
    have h₁ := mul_le_mul_of_nonneg_right hS' ht
    have h₂ := mul_le_mul_of_nonneg_right hW' hS
    dsimp [v,y,t,a] at *
    nlinarith only [h₁,h₂]
  have h1 : y≤Real.exp y := by linarith only [Real.add_one_le_exp y]
  have h2 : y^2≤2*Real.exp y := by
    have h := Real.pow_div_factorial_le_exp y hy 2
    norm_num [Nat.factorial] at h
    linarith
  have ht1 : t≤Real.exp y/a := (le_div_iff₀ ha).mpr (by simpa only [y,mul_comm] using h1)
  have ht2 : t^2≤2*Real.exp y/a^2 := (le_div_iff₀ (sq_pos_of_pos ha)).mpr (by
    calc
      t^2*a^2=y^2 := by dsimp [y]; ring
      _ ≤ _ := h2)
  have hV : v≤(C/W)*(2/a^2+1/a)*Real.exp y := by
    have hForm : v=(C/W)*(t^2+t) := by
      dsimp only [v,t]
      field_simp
    rw [hForm]
    refine (mul_le_mul_of_nonneg_left (add_le_add ht2 ht1) (div_nonneg hC.le hW.le)).trans_eq ?_
    ring
  have hExp : Real.exp (v-c*t)≤Real.exp (-2*y) := by
    apply Real.exp_le_exp.mpr
    have hh : c*t=4*y := by dsimp [y,a]; ring
    linarith only [hh,hv']
  rw [mul_assoc c W S,mul_assoc (c/4) W S]
  change (Real.exp v-1)*Real.exp (-(c*t)) ≤ (C/W)*(2/a^2+1/a)*Real.exp (-y)
  calc
    _ ≤ (v*Real.exp v)*Real.exp (-(c*t)) :=
      mul_le_mul_of_nonneg_right (ginibre_exp_sub_one_le_mul_exp v) (Real.exp_nonneg _)
    _ = v*Real.exp (v-c*t) := by rw [mul_assoc,← Real.exp_add,sub_eq_add_neg]
    _ ≤ v*Real.exp (-2*y) := mul_le_mul_of_nonneg_left hExp hv
    _ ≤ ((C/W)*(2/a^2+1/a)*Real.exp y)*Real.exp (-2*y) :=
      mul_le_mul_of_nonneg_right hV (Real.exp_nonneg _)
    _ = _ := by rw [mul_assoc,← Real.exp_add,show y+(-2*y) = -y by ring]

end NHBandPoisson
