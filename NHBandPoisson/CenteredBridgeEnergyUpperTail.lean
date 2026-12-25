module

public import NHBandPoisson.CenteredBridgeEnergyLeadingExponential
public import NHBandPoisson.IndependentExponentialSumTail

/-! The centered bridge energy has an exponential upper tail
with exact prefactor two. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace NHBandPoisson

theorem tendsto_exp_mul_measureReal_quadraticRingCenteredBridgeEnergyLaw_Ioi
    {q : ℝ} (hq : 0 ≤ q) (hq' : q < 1) :
    let β := quadraticRingCenteredBridgeEnergyTailRate q
    Tendsto (fun t ↦ Real.exp (β*t) *
      (quadraticRingCenteredBridgeEnergyLaw q hq hq' : Measure ℝ).real (Ioi t)) atTop (𝓝 2) := by
  intro β
  obtain ⟨hI,hMean⟩ :=
    integrable_and_integral_exp_tailRate_mul_quadraticRingCenteredBridgeEnergyRemainderLaw hq'
  have h := tendsto_exp_mul_measureReal_independentExponentialSum_Ioi
    (quadraticRingCenteredBridgeEnergyTailRate_pos hq') (quadraticRingCenteredBridgeEnergyRemainderLaw q) hI
  rw [hMean] at h
  simp_rw [quadraticRingCenteredBridgeEnergyLaw_eq_exponential_add_remainder hq hq']
  exact h

theorem tendsto_log_measureReal_quadraticRingCenteredBridgeEnergyLaw_Ioi_add_linear
    {q : ℝ} (hq : 0 ≤ q) (hq' : q < 1) :
    let β := quadraticRingCenteredBridgeEnergyTailRate q
    Tendsto (fun t ↦ Real.log ((quadraticRingCenteredBridgeEnergyLaw q hq hq' : Measure ℝ).real
      (Ioi t)) + β*t) atTop (𝓝 (Real.log 2)) := by
  intro β
  let P (t : ℝ) := (quadraticRingCenteredBridgeEnergyLaw q hq hq' : Measure ℝ).real (Ioi t)
  let F (t : ℝ) := Real.exp (β*t)*P t
  have hF : Tendsto F atTop (𝓝 2) :=
    tendsto_exp_mul_measureReal_quadraticRingCenteredBridgeEnergyLaw_Ioi hq hq'
  have h := (Real.continuousAt_log (by norm_num : (2:ℝ) ≠ 0)).tendsto.comp hF
  refine h.congr' ?_
  filter_upwards [hF.eventually (lt_mem_nhds (by norm_num : (0:ℝ) < 2))] with t ht
  have hP : 0 < P t := by
    by_contra! hle
    exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos (Real.exp_nonneg _) hle)) ht
  change Real.log (Real.exp (β*t)*P t) = Real.log (P t)+β*t
  rw [Real.log_mul (Real.exp_ne_zero _) hP.ne',Real.log_exp,add_comm]

theorem tendsto_exp_mul_measureReal_quadraticRingCenteredBridgeEnergyLaw_origin_Ioi :
    Tendsto (fun t ↦ Real.exp ((4*Real.pi^2/3)*t) *
      (quadraticRingCenteredBridgeEnergyLaw 0 le_rfl zero_lt_one : Measure ℝ).real (Ioi t))
      atTop (𝓝 2) := by
  simpa only [quadraticRingCenteredBridgeEnergyTailRate,sub_zero,mul_one]
    using tendsto_exp_mul_measureReal_quadraticRingCenteredBridgeEnergyLaw_Ioi le_rfl zero_lt_one

end NHBandPoisson
