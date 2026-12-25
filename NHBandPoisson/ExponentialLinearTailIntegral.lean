module

public import Mathlib.MeasureTheory.Integral.Gamma
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! The signed exponential term in the squared range tail has an
explicit integral and an integrable absolute upper bound. -/

@[expose] public noncomputable section

open MeasureTheory Set

namespace NHBandPoisson

def exponentialLinearTailTerm (b t : ℝ) : ℝ :=
  (2*b*t-1)*Real.exp (-b*t)

theorem integrableOn_exp_neg_linear {b : ℝ} (hb : 0 < b) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-b*t)) (Ioi 0) :=
  integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hb) 0

private theorem integrableOn_mul_exp_neg_linear {b : ℝ} (hb : 0 < b) :
    IntegrableOn (fun t : ℝ ↦ t*Real.exp (-b*t)) (Ioi 0) := by
  simpa only [Real.rpow_one] using
    integrableOn_rpow_mul_exp_neg_mul_rpow (s:=1) (p:=1) (by norm_num) one_pos hb

private theorem integral_exp_neg_linear {b : ℝ} (hb : 0 < b) :
    (∫ t in Ioi (0:ℝ), Real.exp (-b*t)) = b⁻¹ := by
  rw [integral_exp_mul_Ioi (neg_lt_zero.mpr hb),mul_zero,Real.exp_zero]
  field_simp [hb.ne']

private theorem integral_mul_exp_neg_linear {b : ℝ} (hb : 0 < b) :
    (∫ t in Ioi (0:ℝ), t*Real.exp (-b*t)) = b⁻¹^2 := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a:=2) (by norm_num) hb
  have hGamma : Real.Gamma 2 = 1 := by
    rw [show (2:ℝ) = 1+1 by norm_num,Real.Gamma_add_one one_ne_zero,Real.Gamma_one,mul_one]
  simpa only [show (2:ℝ)-1 = 1 by norm_num,Real.rpow_one,neg_mul,one_div,Real.rpow_two,hGamma,mul_one] using h

private theorem integrableOn_exponentialLinearTailTerm_decomposition {b : ℝ} (hb : 0 < b) :
    IntegrableOn (fun t : ℝ ↦ 2*b*(t*Real.exp (-b*t))) (Ioi 0) ∧
      IntegrableOn (fun t : ℝ ↦ Real.exp (-b*t)) (Ioi 0) :=
  ⟨(integrableOn_mul_exp_neg_linear hb).const_mul _,integrableOn_exp_neg_linear hb⟩

private theorem exponentialLinearTailTerm_eq (b : ℝ) : exponentialLinearTailTerm b =
    fun t ↦ 2*b*(t*Real.exp (-b*t))-Real.exp (-b*t) := by
  funext t
  unfold exponentialLinearTailTerm
  ring

theorem integrableOn_exponentialLinearTailTerm {b : ℝ} (hb : 0 < b) :
    IntegrableOn (exponentialLinearTailTerm b) (Ioi 0) := by
  obtain ⟨h₁,h₂⟩ := integrableOn_exponentialLinearTailTerm_decomposition hb
  rw [exponentialLinearTailTerm_eq]
  exact h₁.sub h₂

theorem integral_exponentialLinearTailTerm {b : ℝ} (hb : 0 < b) :
    (∫ t in Ioi (0:ℝ), exponentialLinearTailTerm b t) = b⁻¹ := by
  obtain ⟨h₁,h₂⟩ := integrableOn_exponentialLinearTailTerm_decomposition hb
  rw [exponentialLinearTailTerm_eq]
  rw [integral_sub h₁ h₂,integral_const_mul,integral_mul_exp_neg_linear hb,integral_exp_neg_linear hb]
  field_simp [hb.ne']
  norm_num

theorem integral_norm_exponentialLinearTailTerm_le {b : ℝ} (hb : 0 < b) :
    (∫ t in Ioi (0:ℝ), ‖exponentialLinearTailTerm b t‖) ≤ 3*b⁻¹ := by
  obtain ⟨h₁,h₂⟩ := integrableOn_exponentialLinearTailTerm_decomposition hb
  have h := integral_mono_ae (integrableOn_exponentialLinearTailTerm hb).norm (h₁.add h₂) (by
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi : MeasurableSet (Ioi (0:ℝ)))] with t ht
    have hPos := mem_Ioi.mp ht
    change ‖exponentialLinearTailTerm b t‖ ≤ 2*b*(t*Real.exp (-b*t))+Real.exp (-b*t)
    rw [Real.norm_eq_abs,exponentialLinearTailTerm,abs_mul,abs_of_nonneg (Real.exp_nonneg _)]
    have hAbs : |2*b*t-1| ≤ 2*b*t+1 := by
      have hp : 0 ≤ 2*b*t := by positivity
      exact abs_le.mpr ⟨by linarith,by linarith⟩
    calc
      _ ≤ (2*b*t+1)*Real.exp (-b*t) := mul_le_mul_of_nonneg_right hAbs (Real.exp_nonneg _)
      _ = _ := by ring)
  refine h.trans_eq ?_
  change (∫ t in Ioi (0:ℝ), 2*b*(t*Real.exp (-b*t))+Real.exp (-b*t)) = _
  rw [integral_add h₁ h₂,integral_const_mul,integral_mul_exp_neg_linear hb,integral_exp_neg_linear hb]
  field_simp [hb.ne']
  norm_num

end NHBandPoisson
