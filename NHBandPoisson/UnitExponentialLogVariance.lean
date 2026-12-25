module

public import NHBandPoisson.UnitExponentialLogRatio
public import NHBandPoisson.LogisticTailIntegral
public import Mathlib.MeasureTheory.Integral.Layercake
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Probability.Independence.Integration

/-! Integrating the exact logistic tail gives the log-exponential
variance pi squared divided by six. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal ProbabilityTheory

namespace NHBandPoisson

theorem lintegral_unitExpProd_logDifference_sq :
    (∫⁻ p, ENNReal.ofReal (unitExpLogDifference p ^ 2) ∂((expMeasure 1).prod (expMeasure 1))) =
      ENNReal.ofReal (Real.pi ^ 2 / 3) := by
  let μ := (expMeasure 1).prod (expMeasure 1)
  let ν := (volume : Measure ℝ).restrict (Ioi 0)
  let D (p : ℝ × ℝ) := |unitExpLogDifference p|
  let g (t : ℝ) := 2 * t
  have hD : Measurable D := continuous_abs.measurable.comp measurable_unitExpLogDifference
  have hg : Continuous g := continuous_id.const_mul _
  have hgI (t : ℝ) (_ : 0 < t) : IntervalIntegrable g volume 0 t := hg.intervalIntegrable _ _
  have hgN : ∀ᵐ t ∂ν, 0 ≤ g t :=
    (ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi).mono fun t ht ↦
      mul_nonneg (by norm_num) (show 0 ≤ t from (mem_Ioi.mp ht).le)
  have h := lintegral_comp_eq_lintegral_meas_lt_mul μ (ae_of_all _ (fun p ↦ abs_nonneg (unitExpLogDifference p)))
    hD.aemeasurable hgI hgN
  have hG (s : ℝ) : (∫ t in (0 : ℝ)..s, g t) = s ^ 2 := by
    unfold g
    rw [intervalIntegral.integral_const_mul, integral_id]
    ring
  simp only [hG, sq_abs] at h
  change (∫⁻ p, ENNReal.ofReal (unitExpLogDifference p ^ 2) ∂μ) = _
  rw [h]
  have hK : (fun t ↦ μ {p | t < D p} * ENNReal.ofReal (g t)) =ᵐ[ν]
      fun t ↦ ENNReal.ofReal (4 * (t / (1 + Real.exp t))) := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with t ht
    change 0 < t at ht
    change μ {p | t < |unitExpLogDifference p|} * ENNReal.ofReal (2 * t) = _
    rw [measure_unitExpProd_abs_logDifference_tail ht.le, ← ENNReal.ofReal_mul
      (show 0 ≤ 2 / (1 + Real.exp t) by positivity)]
    congr 1
    ring
  rw [lintegral_congr_ae hK, ← ofReal_integral_eq_lintegral_ofReal (logisticTailIntegral.1.const_mul 4)
    ((ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi).mono fun t ht ↦
      mul_nonneg (by norm_num) (div_nonneg (show 0 ≤ t from (mem_Ioi.mp ht).le) (by positivity))),
    integral_const_mul, logisticTailIntegral.2]
  congr 1
  ring

theorem integrable_unitExpProd_logDifference_sq :
    Integrable (fun p ↦ unitExpLogDifference p ^ 2) ((expMeasure 1).prod (expMeasure 1)) := by
  refine ⟨(measurable_unitExpLogDifference.pow_const 2).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ (fun p ↦ sq_nonneg (unitExpLogDifference p))),
    lintegral_unitExpProd_logDifference_sq]
  exact ENNReal.ofReal_lt_top

theorem integral_unitExpProd_logDifference_sq :
    (∫ p, unitExpLogDifference p ^ 2 ∂((expMeasure 1).prod (expMeasure 1))) = Real.pi ^ 2 / 3 := by
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (fun p ↦ sq_nonneg (unitExpLogDifference p)))
    (measurable_unitExpLogDifference.pow_const 2).aestronglyMeasurable,
    lintegral_unitExpProd_logDifference_sq, ENNReal.toReal_ofReal (by positivity)]

theorem memLp_unitExp_log_two : MemLp Real.log 2 (expMeasure 1) := by
  obtain ⟨y, hy⟩ := integrable_unitExpProd_logDifference_sq.prod_left_ae.exists
  have hM : Measurable (fun x : ℝ ↦ Real.log x - Real.log y) := Real.measurable_log.sub_const _
  have hL := (memLp_two_iff_integrable_sq hM.aestronglyMeasurable).mpr hy
  convert hL.add (memLp_const (Real.log y)) using 1
  funext x
  rw [Pi.add_apply, sub_add_cancel]

theorem variance_unitExp_log : variance Real.log (expMeasure 1) = Real.pi ^ 2 / 6 := by
  let μ := expMeasure 1
  let ν := μ.prod μ
  let F (p : ℝ × ℝ) := Real.log p.1
  let G (p : ℝ × ℝ) := Real.log p.2
  have hF : MeasurePreserving (Prod.fst : ℝ × ℝ → ℝ) ν μ := measurePreserving_fst
  have hG : MeasurePreserving (Prod.snd : ℝ × ℝ → ℝ) ν μ := measurePreserving_snd
  have hL₁ : MemLp F 2 ν := memLp_unitExp_log_two.comp_measurePreserving hF
  have hL₂ : MemLp G 2 ν := memLp_unitExp_log_two.comp_measurePreserving hG
  have hI : IndepFun (Prod.fst : ℝ × ℝ → ℝ) Prod.snd ν := by
    apply (indepFun_iff_map_prod_eq_prod_map_map hF.aemeasurable hG.aemeasurable).mpr
    change ν.map id = (ν.map Prod.fst).prod (ν.map Prod.snd)
    rw [Measure.map_id, hF.map_eq, hG.map_eq]
  have hInd : IndepFun F G ν := hI.comp Real.measurable_log Real.measurable_log
  have hMean : (∫ p, unitExpLogDifference p ∂ν) = 0 := by
    change (∫ p, F p - G p ∂ν) = 0
    rw [integral_sub (hL₁.integrable one_le_two) (hL₂.integrable one_le_two)]
    have e₁ := integral_map hF.aemeasurable Real.measurable_log.aestronglyMeasurable
    have e₂ := integral_map hG.aemeasurable Real.measurable_log.aestronglyMeasurable
    rw [hF.map_eq] at e₁
    rw [hG.map_eq] at e₂
    exact sub_eq_zero.mpr (e₁.symm.trans e₂)
  have h₂ := variance_eq_sub (hL₁.sub hL₂)
  change variance unitExpLogDifference ν = (∫ p, unitExpLogDifference p ^ 2 ∂ν) -
    (∫ p, unitExpLogDifference p ∂ν) ^ 2 at h₂
  rw [hMean, zero_pow (by decide : (2 : ℕ) ≠ 0), sub_zero, integral_unitExpProd_logDifference_sq] at h₂
  have hCov := hInd.covariance_eq_zero hL₁ hL₂
  have hV := variance_sub hL₁ hL₂
  change variance unitExpLogDifference ν = variance F ν - 2 * cov[F, G; ν] + variance G ν at hV
  have hV₁ : variance F ν = variance Real.log μ := by
    change variance (Real.log ∘ Prod.fst) ν = _
    rw [← variance_map Real.measurable_log.aemeasurable hF.aemeasurable, hF.map_eq]
  have hV₂ : variance G ν = variance Real.log μ := by
    change variance (Real.log ∘ Prod.snd) ν = _
    rw [← variance_map Real.measurable_log.aemeasurable hG.aemeasurable, hG.map_eq]
  rw [h₂, hCov, hV₁, hV₂, mul_zero, sub_zero] at hV
  linarith

end NHBandPoisson
