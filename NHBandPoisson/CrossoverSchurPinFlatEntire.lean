module

public import Mathlib.Analysis.Complex.Schwarz
public import Mathlib.Analysis.Complex.Liouville

/-! A dimension-free second-order estimate for entire functions with
Gaussian growth and vanishing derivative at the origin. -/

@[expose] public noncomputable section

open Metric Filter Set
open scoped Topology

namespace NHBandPoisson

theorem norm_sub_le_of_flat_entire_gaussian_growth (f : ℂ → ℂ) (hd : Differentiable ℂ f)
    (hflat : HasDerivAt f 0 0) {x : ℝ} (hx : 0≤x)
    (hb : ∀ z, ‖f z‖ ≤ Real.exp (‖z‖^2*x/2)) :
    ‖f 1-f 0‖ ≤ x*(Real.exp ((x+1)/2)+1) := by
  rcases hx.eq_or_lt with he|hx
  · have hBound : Bornology.IsBounded (range f) := (show Bornology.IsBounded (closedBall (0:ℂ) 1) from Metric.isBounded_closedBall).subset
      (by rintro _ ⟨z,rfl⟩; simpa [mem_closedBall,← he] using hb z)
    rw [hd.apply_eq_apply_of_bounded hBound 1 0,sub_self,norm_zero,← he,zero_mul]
  have h₀ : ‖f 0‖≤1 := by simpa using hb 0
  let R := Real.sqrt (1+1/x)
  have hs : R^2=1+1/x := Real.sq_sqrt (by positivity)
  have hR₁ : 1<R := by nlinarith [one_div_pos.mpr hx,show 0≤R from Real.sqrt_nonneg _]
  let B := Real.exp ((x+1)/2)+1
  have hm : MapsTo f (ball 0 R) (closedBall (f 0) B) := by
    intro z hz
    have hn : ‖z‖<R := by simpa using hz
    apply mem_closedBall.mpr
    rw [dist_eq_norm]
    apply (norm_sub_le _ _).trans
    apply add_le_add _ h₀
    apply (hb z).trans
    apply Real.exp_le_exp.mpr
    have h := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg z) hn.le 2) hx.le
    rw [hs,add_mul,one_mul,one_div_mul_cancel hx.ne'] at h
    linarith
  have h := Complex.dist_le_mul_div_pow_of_mapsTo_ball_of_isLittleO (n:=1) hd.differentiableOn hm
    (by simpa only [pow_one,sub_zero,smul_zero] using hflat.isLittleO.norm_right)
    (z:=(1:ℂ)) (by simpa [mem_ball] using hR₁)
  rw [dist_eq_norm,dist_zero_right,norm_one] at h
  apply h.trans
  change B*(1/R)^2 ≤ x*B
  rw [mul_comm x B,div_pow,one_pow,hs]
  apply mul_le_mul_of_nonneg_left _ (by dsimp [B]; positivity)
  apply (div_le_iff₀ (by positivity)).mpr
  field_simp
  linarith

theorem hasDerivAt_zero_of_even_entire (f : ℂ → ℂ) (hd : Differentiable ℂ f) (he : ∀ z, f (-z)=f z) :
    HasDerivAt f 0 0 := by
  have hh := ((hd (-(0:ℂ))).hasDerivAt.comp 0 (hasDerivAt_id (0:ℂ)).neg)
  change HasDerivAt (fun z : ℂ ↦ f (-z)) (deriv f (-0) * -1) 0 at hh
  simp only [he,neg_zero,mul_neg_one] at hh
  have hz := ((hd (0:ℂ)).hasDerivAt).unique hh
  have h : deriv f 0=0 := by linear_combination (norm:=ring) hz/2
  simpa only [h] using (hd 0).hasDerivAt

theorem abs_normSq_sub_le_of_flat_entire_gaussian_growth (f : ℂ → ℂ) (hd : Differentiable ℂ f)
    (hflat : HasDerivAt f 0 0) {x : ℝ} (hx : 0≤x)
    (hb : ∀ z, ‖f z‖ ≤ Real.exp (‖z‖^2*x/2)) :
    |‖f 1‖^2-‖f 0‖^2| ≤ (2*(Real.exp (1/2)+1))*x*Real.exp x := by
  let E := Real.exp (x/2)
  let T := Real.exp (1/2)
  have hE : 1≤E := Real.one_le_exp (by positivity)
  have hD : ‖f 1‖ ≤ E := by simpa [E] using hb 1
  have h₀ : ‖f 0‖≤1 := by simpa using hb 0
  have hSub := norm_sub_le_of_flat_entire_gaussian_growth f hd hflat hx hb
  have hExp : Real.exp ((x+1)/2)=T*E := by
    rw [show (x+1)/2=1/2+x/2 by ring,Real.exp_add]
  have h₁ : |‖f 1‖-‖f 0‖| ≤ x*((T+1)*E) := by
    apply (abs_norm_sub_norm_le _ _).trans (hSub.trans _)
    rw [hExp]
    exact mul_le_mul_of_nonneg_left (by nlinarith) hx
  have h₂ : ‖f 1‖+‖f 0‖≤2*E := by linarith
  have hEE : E*E=Real.exp x := by rw [← Real.exp_add,show x/2+x/2=x by ring]
  calc
    _ = |‖f 1‖-‖f 0‖| * (‖f 1‖+‖f 0‖) := by
      rw [show ‖f 1‖^2-‖f 0‖^2=(‖f 1‖-‖f 0‖)*(‖f 1‖+‖f 0‖) by ring,abs_mul,abs_of_nonneg (by positivity : 0≤‖f 1‖+‖f 0‖)]
    _ ≤ (x*((T+1)*E))*(2*E) := mul_le_mul (h₁) h₂ (by positivity)
      (mul_nonneg hx (mul_nonneg (add_nonneg (Real.exp_nonneg _) zero_le_one) (Real.exp_nonneg _)))
    _ = _ := by rw [← hEE]; dsimp only [T]; ring

end NHBandPoisson
