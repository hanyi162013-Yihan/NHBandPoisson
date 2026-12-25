module

public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.MeasureTheory.Function.JacobianOneDim
public import Mathlib.Tactic

/-! A reciprocal change of variables reduces the Gaussian integral
with the additional inverse-square term to the ordinary Gaussian integral. -/

@[expose] public noncomputable section

open MeasureTheory Set

namespace NHBandPoisson

private theorem image_div_Ioi_zero {b : ℝ} (hb : 0 < b) :
    (fun x : ℝ ↦ b/x) '' Ioi (0:ℝ) = Ioi 0 := by
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact div_pos hb hx
  · intro hy
    refine ⟨b/y,div_pos hb hy,?_⟩
    exact div_div_cancel₀ hb.ne'

private theorem hasDerivAt_const_div {b x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (fun y : ℝ ↦ b/y) (-b/x^2) x := by
  have h := (hasDerivAt_const x b).div (hasDerivAt_id x) hx
  change HasDerivAt (fun y : ℝ ↦ b/y) ((0*x-b*1)/x^2) x at h
  simpa only [zero_mul,mul_one,zero_sub] using h

private theorem image_sub_const_div_Ioi_zero {b : ℝ} (hb : 0 < b) :
    (fun x : ℝ ↦ x-b/x) '' Ioi (0:ℝ) = univ := by
  apply eq_univ_of_forall
  intro y
  let z := Real.sqrt (y^2+4*b)
  have hz₀ : 0 ≤ z := Real.sqrt_nonneg _
  have hz₂ : z^2 = y^2+4*b := Real.sq_sqrt (by positivity)
  have hz : -y < z := by
    by_contra! h
    have hh := pow_le_pow_left₀ hz₀ h 2
    nlinarith only [hh,hz₂,hb]
  let x := (y+z)/2
  have hx : 0 < x := by unfold x; linarith
  have he : x^2-y*x-b = 0 := by unfold x; nlinarith only [hz₂]
  refine ⟨x,hx,?_⟩
  change x-b/x = y
  field_simp [hx.ne']
  nlinarith only [he]

theorem integrableOn_Ioi_exp_neg_sq_sub_reciprocal_sq (b : ℝ) :
    IntegrableOn (fun x : ℝ ↦ Real.exp (-x^2-b^2/x^2)) (Ioi 0) := by
  let F (x : ℝ) := Real.exp (-x^2-b^2/x^2)
  have hG : Integrable (fun x : ℝ ↦ Real.exp (-x^2)) := by
    simpa only [neg_one_mul] using integrable_exp_neg_mul_sq (by norm_num : (0:ℝ) < 1)
  have hFM : Measurable F :=
    Real.continuous_exp.measurable.comp ((measurable_id.pow_const 2).neg.sub
      (measurable_const.div (measurable_id.pow_const 2)))
  refine hG.integrableOn.mono' hFM.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  exact Real.exp_le_exp.mpr (sub_le_self _ (div_nonneg (sq_nonneg _) (sq_nonneg _)))

set_option maxHeartbeats 3500000 in
theorem integral_Ioi_exp_neg_sq_sub_reciprocal_sq {b : ℝ} (hb : 0 ≤ b) :
    (∫ x in Ioi (0:ℝ), Real.exp (-x^2-b^2/x^2)) = Real.sqrt Real.pi/2*Real.exp (-2*b) := by
  rcases hb.eq_or_lt with rfl | hb'
  · simpa only [zero_pow (by decide : (2:ℕ) ≠ 0),zero_div,sub_zero,mul_zero,Real.exp_zero,
      mul_one,neg_one_mul,div_one] using integral_gaussian_Ioi (1:ℝ)
  let S := Ioi (0:ℝ)
  let F (x : ℝ) := Real.exp (-x^2-b^2/x^2)
  let G (x : ℝ) := Real.exp (-x^2)
  let R (x : ℝ) := b/x
  let U (x : ℝ) := x-b/x
  have hS : MeasurableSet S := measurableSet_Ioi
  have hFI : IntegrableOn F S := integrableOn_Ioi_exp_neg_sq_sub_reciprocal_sq b
  have hR : InjOn R S := by
    intro x hx y hy h
    have hx₀ : 0 < x := hx
    have hy₀ : 0 < y := hy
    exact (mul_left_cancel₀ hb'.ne' ((div_eq_div_iff hx₀.ne' hy₀.ne').mp h)).symm
  have hRD (x : ℝ) (hx : x ∈ S) : HasDerivWithinAt R (-b/x^2) S x :=
    (hasDerivAt_const_div (show 0 < x from hx).ne').hasDerivWithinAt
  have hRI : R '' S = S := image_div_Ioi_zero hb'
  let J (x : ℝ) := b/x^2*F x
  have hRVal (x : ℝ) (hx : x ∈ S) : |-b/x^2| • F (R x) = J x := by
    have hx₀ : 0 < x := hx
    rw [abs_of_neg (div_neg_of_neg_of_pos (neg_neg_of_pos hb') (sq_pos_of_pos hx₀)),neg_div,neg_neg,smul_eq_mul]
    unfold J
    congr 1
    unfold F R
    congr 1
    field_simp [hb'.ne',hx₀.ne'] <;> ring
  have hJI : IntegrableOn J S := by
    have h := integrableOn_image_iff_integrableOn_abs_deriv_smul hS hRD hR F
    rw [hRI] at h
    exact (h.mp hFI).congr ((ae_restrict_mem hS).mono hRVal)
  have hEqR : (∫ x in S, F x) = ∫ x in S, J x := by
    have h := integral_image_eq_integral_abs_deriv_smul hS hRD hR F
    rw [hRI] at h
    exact h.trans (setIntegral_congr_fun hS hRVal)
  have hU : InjOn U S := by
    apply StrictMonoOn.injOn
    intro x hx y hy hxy
    have hx₀ : 0 < x := hx
    have hh := div_le_div_of_nonneg_left hb'.le hx₀ hxy.le
    unfold U
    linarith only [hxy,hh]
  have hUD (x : ℝ) (hx : x ∈ S) : HasDerivWithinAt U (1+b/x^2) S x := by
    have h := (hasDerivAt_id x).sub (hasDerivAt_const_div (b:=b) (show 0 < x from hx).ne')
    change HasDerivAt (fun y : ℝ ↦ y-b/y) (1-(-b/x^2)) x at h
    have he : 1-(-b/x^2) = 1+b/x^2 := by ring
    rw [he] at h
    exact h.hasDerivWithinAt
  have hUI : U '' S = univ := image_sub_const_div_Ioi_zero hb'
  have hVal (x : ℝ) (hx : x ∈ S) :
      |1+b/x^2| • G (U x) = Real.exp (2*b)*(F x+J x) := by
    have hx₀ : 0 < x := hx
    have he : G (U x) = Real.exp (2*b)*F x := by
      unfold F G U
      rw [← Real.exp_add]
      congr 1
      field_simp [hx₀.ne'] <;> ring
    rw [he,abs_of_pos (by positivity),smul_eq_mul]
    unfold J
    ring
  have h := integral_image_eq_integral_abs_deriv_smul hS hUD hU G
  rw [hUI,Measure.restrict_univ] at h
  have he := h.trans (setIntegral_congr_fun hS hVal)
  have hG : (∫ x, G x) = Real.sqrt Real.pi := by
    simpa only [neg_one_mul,div_one] using integral_gaussian (1:ℝ)
  rw [hG,integral_const_mul,integral_add hFI hJI,← hEqR,← two_mul] at he
  have he' : (∫ x in S, F x) = Real.sqrt Real.pi/(Real.exp (2*b)*2) :=
    (eq_div_iff (by positivity : Real.exp (2*b)*2 ≠ 0)).mpr (by linarith only [he])
  rw [he',show -2*b = -(2*b) by ring,Real.exp_neg]
  ring

end NHBandPoisson
