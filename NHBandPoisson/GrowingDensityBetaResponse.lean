module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! The exact conditional radial response for the two-component v64
pin weight. The remaining asymptotic calculation concerns its two
tilted Beta moments. -/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped Interval

namespace NHBandPoisson

def growingDensityPinBeta (n : ℕ) (u : ℝ) : ℝ :=
  ((n:ℝ)+1)*(1-u)^n

def growingDensityPinBetaMoment (n a : ℕ) (t : ℝ) : ℝ :=
  ∫ u in (0:ℝ)..1,growingDensityPinBeta n u*u^a*Real.exp (((n:ℝ)+2)*t*u)

private theorem integral_growingDensity_one_sub_pow (n : ℕ) :
    (∫ u in (0:ℝ)..1,(1-u)^n)=1/((n:ℝ)+1) := by
  have h := intervalIntegral.integral_comp_sub_left (a:=(0:ℝ)) (b:=1) (fun u : ℝ ↦ u^n) 1
  simp only [sub_self,sub_zero] at h
  rw [h,integral_pow,one_pow,zero_pow (Nat.succ_ne_zero _),sub_zero]

theorem integral_growingDensityPinBeta (n : ℕ) :
    (∫ u in (0:ℝ)..1,growingDensityPinBeta n u)=1 := by
  unfold growingDensityPinBeta
  rw [intervalIntegral.integral_const_mul,integral_growingDensity_one_sub_pow]
  field_simp

theorem integral_growingDensityPinBeta_mul (n : ℕ) :
    (∫ u in (0:ℝ)..1,growingDensityPinBeta n u*u)=1/((n:ℝ)+2) := by
  have hEq (u : ℝ) : growingDensityPinBeta n u*u=
      ((n:ℝ)+1)*((1-u)^n-(1-u)^(n+1)) := by
    rw [growingDensityPinBeta,pow_succ]
    ring
  have hC (m : ℕ) : Continuous (fun u : ℝ ↦ (1-u)^m) := (continuous_const.sub continuous_id).pow m
  simp_rw [hEq]
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_sub
      ((hC n).intervalIntegrable 0 1) ((hC (n+1)).intervalIntegrable 0 1),
    integral_growingDensity_one_sub_pow,integral_growingDensity_one_sub_pow]
  push_cast
  field_simp
  ring

private theorem integral_growingDensityPinBeta_linear (n : ℕ) (v : ℝ) :
    (∫ u in (0:ℝ)..1,growingDensityPinBeta n u*(1+v*u))=1+v/((n:ℝ)+2) := by
  have hB : Continuous (growingDensityPinBeta n) := continuous_const.mul ((continuous_const.sub continuous_id).pow n)
  simp_rw [mul_add,mul_one,show ∀ u : ℝ,growingDensityPinBeta n u*(v*u)=v*(growingDensityPinBeta n u*u) by
    intro u; ring]
  have hT : Continuous (fun u : ℝ ↦ v*(growingDensityPinBeta n u*u)) :=
    continuous_const.mul (hB.mul continuous_id)
  rw [intervalIntegral.integral_add (hB.intervalIntegrable 0 1) (hT.intervalIntegrable 0 1),
    intervalIntegral.integral_const_mul,integral_growingDensityPinBeta,integral_growingDensityPinBeta_mul,
    mul_one_div]

theorem growingDensityPinBeta_weight_normalizer (n : ℕ) (v t : ℝ) :
    (∫ u in (0:ℝ)..1,growingDensityPinBeta n u*(1+v*u)*Real.exp (((n:ℝ)+2)*t*u))=
      growingDensityPinBetaMoment n 0 t+v*growingDensityPinBetaMoment n 1 t := by
  let a (u : ℝ) := growingDensityPinBeta n u*Real.exp (((n:ℝ)+2)*t*u)
  let b (u : ℝ) := growingDensityPinBeta n u*u*Real.exp (((n:ℝ)+2)*t*u)
  have hA : Continuous a := by unfold a growingDensityPinBeta; fun_prop
  have hB : Continuous b := by unfold b growingDensityPinBeta; fun_prop
  have hEq (u : ℝ) : growingDensityPinBeta n u*(1+v*u)*Real.exp (((n:ℝ)+2)*t*u)=a u+v*b u := by
    unfold a b
    ring
  simp_rw [hEq]
  rw [intervalIntegral.integral_add (hA.intervalIntegrable 0 1) ((hB.const_mul v).intervalIntegrable 0 1),
    intervalIntegral.integral_const_mul]
  simp only [growingDensityPinBetaMoment,pow_zero,pow_one,mul_one,a,b]

theorem growingDensityPinBeta_weight_normalizer_pos (n : ℕ) {v t : ℝ} (hv : -1≤v) :
    0<growingDensityPinBetaMoment n 0 t+v*growingDensityPinBetaMoment n 1 t := by
  rw [← growingDensityPinBeta_weight_normalizer]
  apply intervalIntegral.integral_pos zero_lt_one
  · apply Continuous.continuousOn
    unfold growingDensityPinBeta
    fun_prop
  · intro u hu
    have hu₁ : 0≤u := hu.1.le
    have hu₂ : u≤1 := hu.2
    have h : 0≤1+v*u := by nlinarith [mul_le_mul_of_nonneg_right hv hu₁]
    unfold growingDensityPinBeta
    exact mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (pow_nonneg (sub_nonneg.mpr hu₂) _)) h)
      (Real.exp_nonneg _)
  · refine ⟨0,⟨le_rfl,zero_le_one⟩,?_⟩
    simp [growingDensityPinBeta]
    positivity

theorem growingDensityPinBeta_tilted_response (n : ℕ) (v t : ℝ) :
    ((∫ u in (0:ℝ)..1,growingDensityPinBeta n u*(1+v*u)*Real.exp (((n:ℝ)+2)*t*u)*
      Real.exp (-(((n:ℝ)+2)*t*u)))/
      (∫ u in (0:ℝ)..1,growingDensityPinBeta n u*(1+v*u)*Real.exp (((n:ℝ)+2)*t*u)))=
      (1+v/((n:ℝ)+2))/(growingDensityPinBetaMoment n 0 t+v*growingDensityPinBetaMoment n 1 t) := by
  have hEq (u : ℝ) : growingDensityPinBeta n u*(1+v*u)*Real.exp (((n:ℝ)+2)*t*u)*
      Real.exp (-(((n:ℝ)+2)*t*u))=growingDensityPinBeta n u*(1+v*u) := by
    rw [mul_assoc,← Real.exp_add,add_neg_cancel,Real.exp_zero,mul_one]
  simp_rw [hEq,integral_growingDensityPinBeta_linear,growingDensityPinBeta_weight_normalizer]

end NHBandPoisson
