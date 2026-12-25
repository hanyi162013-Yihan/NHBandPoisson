module

public import NHBandPoisson.UnitExponentialScoreCLT
public import NHBandPoisson.ExponentialPowerScoreCovariance
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.NumberTheory.Harmonic.GammaDeriv

/-! The entropy deficit of normalized exponential shares has a
square-integrable first-order score. Its centering is Euler's constant
subtracted from one. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace NHBandPoisson

theorem abs_mul_log_le_one_add_sq {x : ℝ} (hx : 0 ≤ x) :
    |x * Real.log x| ≤ 1 + x ^ 2 := by
  apply abs_le.mpr
  constructor
  · have h := Real.self_sub_one_le_mul_log hx
    linarith [sq_nonneg x]
  · by_cases h : x = 0
    · simp [h]
    · have hlog := Real.log_le_sub_one_of_pos (lt_of_le_of_ne hx (Ne.symm h))
      nlinarith [mul_le_mul_of_nonneg_left hlog hx]

theorem memLp_unitExp_mul_log_two : MemLp (fun x : ℝ ↦ x * Real.log x) 2 (expMeasure 1) := by
  have h : MemLp (fun x : ℝ ↦ 1 + x ^ 2) 2 (expMeasure 1) :=
    (memLp_const 1).add (memLp_unitExp_pow_two 2)
  exact h.mono' Real.continuous_mul_log.aestronglyMeasurable
    (ae_unitExp_nonneg.mono fun x hx ↦ by rw [Real.norm_eq_abs]; exact abs_mul_log_le_one_add_sq hx)

theorem integral_unitExp_mul_log_eq_integral :
    (∫ x : ℝ, x * Real.log x ∂expMeasure 1) =
      ∫ x : ℝ in Ioi 0, x * (Real.log x * Real.exp (-x)) := by
  have hPDF : Measurable (exponentialPDF 1) := ENNReal.measurable_ofReal.comp (measurable_exponentialPDFReal 1)
  have hTop : ∀ᵐ x : ℝ ∂volume, exponentialPDF 1 x < ⊤ := ae_of_all _ fun x ↦ by
    rw [exponentialPDF_eq]
    exact ENNReal.ofReal_lt_top
  change (∫ x, x * Real.log x ∂(volume : Measure ℝ).withDensity (exponentialPDF 1)) = _
  rw [integral_withDensity_eq_integral_toReal_smul hPDF hTop, ← integral_indicator measurableSet_Ioi]
  apply integral_congr_ae
  filter_upwards with x
  rcases lt_trichotomy x 0 with hx | hx | hx
  · have hNo : x ∉ Ioi (0 : ℝ) := not_lt_of_ge hx.le
    simp [exponentialPDF_of_neg hx, indicator_of_notMem hNo]
  · subst x
    simp
  · have hIn : x ∈ Ioi (0 : ℝ) := hx
    rw [indicator_of_mem hIn, exponentialPDF_of_nonneg hx.le, one_mul,
      ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul]
    ring

def sphericalEntropyDeficitLimit : ℝ := 1 - Real.eulerMascheroniConstant

theorem integral_unitExp_mul_log :
    (∫ x : ℝ, x * Real.log x ∂expMeasure 1) = sphericalEntropyDeficitLimit := by
  have h₁ : HasDerivAt (fun s : ℝ ↦ s * Real.Gamma s) sphericalEntropyDeficitLimit 1 := by
    have hId : HasDerivAt (fun s : ℝ ↦ s) 1 1 := hasDerivAt_id _
    have hM := hId.mul Real.hasDerivAt_Gamma_one
    change HasDerivAt (fun s : ℝ ↦ s * Real.Gamma s)
      (1 * Real.Gamma 1 + 1 * (-Real.eulerMascheroniConstant)) 1 at hM
    simpa [sphericalEntropyDeficitLimit, Real.Gamma_one, sub_eq_add_neg] using hM
  have h₂ : HasDerivAt (fun s : ℝ ↦ Real.Gamma (s + 1)) sphericalEntropyDeficitLimit 1 := by
    refine h₁.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds (show (0 : ℝ) < 1 from zero_lt_one)] with s hs
    exact Real.Gamma_add_one (ne_of_gt hs)
  let F (s : ℝ) := s + 1
  have hF : HasDerivAt F 1 1 := (hasDerivAt_id (1 : ℝ)).add_const 1
  have hΓ := Real.hasDerivAt_Gamma_of_pos (s := F 1) (by norm_num [F])
  have h₃ := hΓ.comp 1 hF
  have h := h₃.deriv.symm.trans h₂.deriv
  rw [integral_unitExp_mul_log_eq_integral]
  norm_num [F, Function.comp_def, Real.rpow_one] at h
  exact h

def exponentialEntropyScore (x : ℝ) : ℝ :=
  x * Real.log x - sphericalEntropyDeficitLimit - (sphericalEntropyDeficitLimit + 1) * (x - 1)

theorem continuous_exponentialEntropyScore : Continuous exponentialEntropyScore :=
  (Real.continuous_mul_log.sub continuous_const).sub ((continuous_id.sub continuous_const).const_mul _)

theorem memLp_exponentialEntropyScore_two : MemLp exponentialEntropyScore 2 (expMeasure 1) := by
  exact (memLp_unitExp_mul_log_two.sub (memLp_const _)).sub
    ((memLp_unitExp_two.sub (memLp_const 1)).const_mul _)

theorem integral_exponentialEntropyScore :
    (∫ x, exponentialEntropyScore x ∂expMeasure 1) = 0 := by
  have hx : Integrable (fun x : ℝ ↦ x) (expMeasure 1) := by simpa using integrable_unitExp_pow 1
  have hg := memLp_unitExp_mul_log_two.integrable one_le_two
  have h₁ := integral_sub (hg.sub (integrable_const sphericalEntropyDeficitLimit))
    ((hx.sub (integrable_const 1)).const_mul (sphericalEntropyDeficitLimit + 1))
  have h₂ := integral_sub hg (integrable_const sphericalEntropyDeficitLimit)
  have h₃ := integral_sub hx (integrable_const (1 : ℝ))
  simp only [Pi.sub_apply] at h₁ h₂ h₃
  unfold exponentialEntropyScore
  rw [h₁, h₂, integral_const_mul, h₃, integral_unitExp_mul_log,
    show (∫ x : ℝ, x ∂expMeasure 1) = 1 by simpa using integral_unitExp_pow 1]
  simp

def sphericalEntropyGaussianLaw : ProbabilityMeasure ℝ :=
  unitExpScoreGaussianLaw exponentialEntropyScore

theorem tendsto_exponentialEntropyLinearFluctuationLaw :
    Tendsto (unitExpScoreLinearFluctuationLaw continuous_exponentialEntropyScore) atTop
      (𝓝 sphericalEntropyGaussianLaw) :=
  tendsto_unitExpScoreLinearFluctuationLaw exponentialEntropyScore continuous_exponentialEntropyScore
    memLp_exponentialEntropyScore_two integral_exponentialEntropyScore

end NHBandPoisson
