module

public import NHBandPoisson.ReciprocalGaussianIntegral

/-! A positive reciprocal Gaussian density has the square-root
exponential Laplace transform. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set

namespace NHBandPoisson

def reciprocalGaussianDensity (b x : ℝ) : ℝ :=
  if 0 < x then b/(Real.sqrt Real.pi*(Real.sqrt x)^3)*Real.exp (-b^2/x) else 0

theorem measurable_reciprocalGaussianDensity (b : ℝ) : Measurable (reciprocalGaussianDensity b) := by
  unfold reciprocalGaussianDensity
  apply Measurable.ite measurableSet_Ioi _ measurable_const
  exact (measurable_const.div (Real.continuous_sqrt.measurable.pow_const 3 |>.const_mul _)).mul
    (Real.continuous_exp.measurable.comp (measurable_const.div measurable_id))

theorem reciprocalGaussianDensity_nonneg {b : ℝ} (hb : 0 ≤ b) (x : ℝ) :
    0 ≤ reciprocalGaussianDensity b x := by
  unfold reciprocalGaussianDensity
  split_ifs with hx
  · positivity
  · exact le_rfl

set_option maxHeartbeats 4500000 in
theorem integrable_and_integral_reciprocalGaussianDensity_laplace {b : ℝ} (hb : 0 < b)
    {u : ℝ} (hu : 0 ≤ u) :
    Integrable (fun x ↦ Real.exp (-u*x)*reciprocalGaussianDensity b x) ∧
      (∫ x, Real.exp (-u*x)*reciprocalGaussianDensity b x) = Real.exp (-2*b*Real.sqrt u) := by
  let S := Ioi (0:ℝ)
  let T (t : ℝ) := b^2/t^2
  let T' (t : ℝ) := -(2*b^2)/t^3
  let G (x : ℝ) := Real.exp (-u*x)*reciprocalGaussianDensity b x
  let F (t : ℝ) := 2/Real.sqrt Real.pi*Real.exp (-t^2-(b*Real.sqrt u)^2/t^2)
  have hS : MeasurableSet S := measurableSet_Ioi
  have hR (t : ℝ) (ht : t ∈ S) : 0 < T t :=
    div_pos (sq_pos_of_pos hb) (sq_pos_of_pos (show 0 < t from ht))
  have hTD (t : ℝ) (ht : t ∈ S) : HasDerivWithinAt T (T' t) S t := by
    have ht₀ : 0 < t := ht
    have h := (hasDerivAt_const t (b^2)).div ((hasDerivAt_id t).pow 2) (pow_ne_zero _ ht₀.ne')
    change HasDerivAt T ((0*t^2-b^2*(2*t^1*1))/(t^2)^2) t at h
    have he : (0*t^2-b^2*(2*t^1*1))/(t^2)^2 = T' t := by
      unfold T'
      field_simp [ht₀.ne']
      ring
    rw [he] at h
    exact h.hasDerivWithinAt
  have hT : InjOn T S := by
    intro x hx y hy h
    have hx₀ : 0 < x := hx
    have hy₀ : 0 < y := hy
    have he := (div_eq_div_iff (pow_ne_zero 2 hx₀.ne') (pow_ne_zero 2 hy₀.ne')).mp h
    have hSq := mul_left_cancel₀ (pow_ne_zero 2 hb.ne') he
    nlinarith only [hSq,mul_nonneg hx₀.le hy₀.le,sq_nonneg (x-y),
      show 0 < x+y from add_pos hx₀ hy₀]
  have hImg : T '' S = S := by
    ext x
    constructor
    · rintro ⟨t,ht,rfl⟩
      exact hR t ht
    · intro hx
      have hx₀ : 0 < x := hx
      have hSq := Real.sqrt_pos.mpr hx₀
      refine ⟨b/Real.sqrt x,div_pos hb hSq,?_⟩
      unfold T
      rw [div_pow,Real.sq_sqrt hx₀.le]
      exact div_div_cancel₀ (pow_ne_zero _ hb.ne')
  have hEq (t : ℝ) (ht : t ∈ S) : |T' t| • G (T t) = F t := by
    have ht₀ : 0 < t := ht
    have hT₀ := hR t ht
    have hPi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
    have hSqrt : Real.sqrt (T t) = b/t := by
      unfold T
      rw [← div_pow,Real.sqrt_sq (div_nonneg hb.le ht₀.le)]
    have hT' : T' t < 0 := by
      unfold T'
      exact div_neg_of_neg_of_pos (neg_neg_of_pos (mul_pos (by norm_num) (sq_pos_of_pos hb))) (pow_pos ht₀ _)
    have hExp : Real.exp (-u*T t)*Real.exp (-b^2/T t) =
        Real.exp (-t^2-(b*Real.sqrt u)^2/t^2) := by
      rw [← Real.exp_add]
      congr 1
      unfold T
      rw [mul_pow,Real.sq_sqrt hu]
      field_simp [hb.ne',ht₀.ne'] <;> ring
    have hFactor : (-T' t)*(b/(Real.sqrt Real.pi*(Real.sqrt (T t))^3)) = 2/Real.sqrt Real.pi := by
      unfold T'
      rw [hSqrt]
      field_simp [hb.ne',ht₀.ne',hPi.ne'] <;> ring
    unfold G reciprocalGaussianDensity F
    rw [ite_eq_left hT₀,abs_of_neg hT',smul_eq_mul]
    calc
      _ = (-T' t)*(b/(Real.sqrt Real.pi*(Real.sqrt (T t))^3))*
          (Real.exp (-u*T t)*Real.exp (-b^2/T t)) := by ring
      _ = _ := by rw [hFactor,hExp]
  have hFI : IntegrableOn F S :=
    (integrableOn_Ioi_exp_neg_sq_sub_reciprocal_sq (b*Real.sqrt u)).const_mul _
  have hGI : IntegrableOn G S := by
    have h := integrableOn_image_iff_integrableOn_abs_deriv_smul hS hTD hT G
    rw [hImg] at h
    exact h.mpr (hFI.congr ((ae_restrict_mem hS).mono fun x hx ↦ (hEq x hx).symm))
  have hInd : S.indicator G = G := by
    funext x
    by_cases hx : x ∈ S
    · exact indicator_of_mem hx _
    · rw [indicator_of_notMem hx]
      unfold G reciprocalGaussianDensity
      rw [ite_eq_right (show ¬0 < x from hx),mul_zero]
  refine ⟨?_,?_⟩
  · have h := hGI.integrable_indicator hS
    rw [hInd] at h
    exact h
  change (∫ x, G x) = _
  have h := integral_image_eq_integral_abs_deriv_smul hS hTD hT G
  rw [hImg] at h
  calc
    _ = ∫ x in S, G x := by rw [← integral_indicator hS,hInd]
    _ = ∫ x in S, F x := h.trans (setIntegral_congr_fun hS hEq)
    _ = _ := by
      unfold F
      rw [integral_const_mul,integral_Ioi_exp_neg_sq_sub_reciprocal_sq
        (mul_nonneg hb.le (Real.sqrt_nonneg _))]
      have hp : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
      rw [← mul_assoc,show 2/Real.sqrt Real.pi*(Real.sqrt Real.pi/2) = 1 by field_simp [hp],one_mul]
      congr 1
      ring

end NHBandPoisson
