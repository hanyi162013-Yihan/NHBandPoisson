module

public import NHBandPoisson.ReciprocalGaussianIntegral
public import NHBandPoisson.LaplaceGammaPowerKernel
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-! The inverse Laplace kernel for a square-root exponential divided by
the square root of the Laplace parameter. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal

namespace NHBandPoisson

def reciprocalGaussianHalfPowerKernel (b x : ℝ) : ℝ :=
  if 0 < x then (Real.sqrt Real.pi*Real.sqrt x)⁻¹*Real.exp (-b^2/x) else 0

theorem measurable_reciprocalGaussianHalfPowerKernel (b : ℝ) :
    Measurable (reciprocalGaussianHalfPowerKernel b) := by
  unfold reciprocalGaussianHalfPowerKernel
  refine Measurable.ite measurableSet_Ioi ?_ measurable_const
  fun_prop

theorem reciprocalGaussianHalfPowerKernel_nonneg (b x : ℝ) :
    0 ≤ reciprocalGaussianHalfPowerKernel b x := by
  unfold reciprocalGaussianHalfPowerKernel
  split_ifs <;> positivity

set_option maxHeartbeats 6000000 in
theorem integrable_and_integral_reciprocalGaussianHalfPowerKernel_laplace
    {b u : ℝ} (hb : 0 < b) (hu : 0 < u) :
    Integrable (fun x ↦ Real.exp (-u*x)*reciprocalGaussianHalfPowerKernel b x) ∧
      (∫ x, Real.exp (-u*x)*reciprocalGaussianHalfPowerKernel b x) =
        Real.exp (-2*b*Real.sqrt u)/Real.sqrt u := by
  let S := Ioi (0:ℝ)
  let T (t : ℝ) := t^2/u
  let T' (t : ℝ) := 2*t/u
  let G (x : ℝ) := Real.exp (-u*x)*reciprocalGaussianHalfPowerKernel b x
  let F (t : ℝ) := (2/(Real.sqrt Real.pi*Real.sqrt u))*
    Real.exp (-t^2-(b*Real.sqrt u)^2/t^2)
  have hS : MeasurableSet S := measurableSet_Ioi
  have hR (t : ℝ) (ht : t ∈ S) : 0 < T t := by
    exact div_pos (sq_pos_of_pos (show 0 < t from ht)) hu
  have hTD (t : ℝ) (_ht : t ∈ S) : HasDerivWithinAt T (T' t) S t := by
    have h := ((hasDerivAt_id t).pow 2).div_const u
    convert h.hasDerivWithinAt using 1
    · rfl
    · norm_num [T']
  have hT : InjOn T S := by
    intro s hs t ht h
    have hs₀ : 0 < s := hs
    have ht₀ : 0 < t := ht
    exact (sq_eq_sq₀ hs₀.le ht₀.le).mp ((div_left_inj' hu.ne').mp h)
  have hImg : T '' S = S := by
    ext x
    constructor
    · rintro ⟨t,ht,rfl⟩
      exact hR t ht
    · intro hx
      have hx₀ : 0 < x := hx
      refine ⟨Real.sqrt (u*x),Real.sqrt_pos.mpr (mul_pos hu hx₀),?_⟩
      unfold T
      rw [Real.sq_sqrt (mul_nonneg hu.le hx₀.le)]
      exact mul_div_cancel_left₀ x hu.ne'
  have hEq (t : ℝ) (ht : t ∈ S) : |T' t| • G (T t) = F t := by
    have ht₀ : 0 < t := ht
    have hT' : 0 ≤ T' t := by dsimp [T']; positivity
    have hSqrt : Real.sqrt (T t) = t/Real.sqrt u := by
      unfold T
      rw [Real.sqrt_div (sq_nonneg t),Real.sqrt_sq ht₀.le]
    have hExp : Real.exp (-u*T t)*Real.exp (-b^2/T t) =
        Real.exp (-t^2-(b*Real.sqrt u)^2/t^2) := by
      rw [← Real.exp_add]
      apply congrArg Real.exp
      unfold T
      rw [mul_pow,Real.sq_sqrt hu.le]
      field_simp [hu.ne',ht₀.ne']
      ring
    have hFactor : T' t*(Real.sqrt Real.pi*Real.sqrt (T t))⁻¹ =
        2/(Real.sqrt Real.pi*Real.sqrt u) := by
      rw [hSqrt]
      unfold T'
      field_simp [hu.ne',ht₀.ne',(Real.sqrt_pos.mpr hu).ne',(Real.sqrt_pos.mpr Real.pi_pos).ne']
      nlinarith [Real.sq_sqrt hu.le]
    unfold G reciprocalGaussianHalfPowerKernel F
    rw [ite_eq_left (hR t ht),abs_of_nonneg hT',smul_eq_mul]
    calc
      _ = (T' t*(Real.sqrt Real.pi*Real.sqrt (T t))⁻¹)*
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
      unfold G reciprocalGaussianHalfPowerKernel
      rw [ite_eq_right (show ¬0 < x from hx),mul_zero]
  refine ⟨?_,?_⟩
  · have h := hGI.integrable_indicator hS
    rwa [hInd] at h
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
      rw [show -2*(b*Real.sqrt u) = -2*b*Real.sqrt u by ring]
      field_simp [(Real.sqrt_pos.mpr hu).ne',(Real.sqrt_pos.mpr Real.pi_pos).ne']

theorem lintegral_realLaplaceWeight_mul_reciprocalGaussianHalfPowerKernel {b u : ℝ}
    (hb : 0 < b) (hu : 0 < u) :
    (∫⁻ x, realLaplaceWeight u x*ENNReal.ofReal (reciprocalGaussianHalfPowerKernel b x)) =
      ENNReal.ofReal (Real.exp (-2*b*Real.sqrt u)/Real.sqrt u) := by
  obtain ⟨hI,h⟩ := integrable_and_integral_reciprocalGaussianHalfPowerKernel_laplace hb hu
  have he (x : ℝ) : realLaplaceWeight u x*ENNReal.ofReal (reciprocalGaussianHalfPowerKernel b x) =
      ENNReal.ofReal (Real.exp (-u*x)*reciprocalGaussianHalfPowerKernel b x) :=
    (ENNReal.ofReal_mul (Real.exp_nonneg _)).symm
  simp_rw [he]
  rw [← ofReal_integral_eq_lintegral_ofReal hI (ae_of_all _ fun x ↦
    mul_nonneg (Real.exp_nonneg _) (reciprocalGaussianHalfPowerKernel_nonneg b x)),h]

end NHBandPoisson
