module

public import NHBandPoisson.PoissonSwitchBridgeEnergyExponentialMoment
public import NHBandPoisson.CountNormalizedSwitchBridgeEnergyTruncatedLaw

/-! The count-normalized energy law has a sharp exponential
integrability cutoff and an explicit Chernoff bound. -/

@[expose] public noncomputable section

open Function MeasureTheory Set
open scoped ProbabilityTheory

namespace NHBandPoisson.PlanarPoissonSample

def poissonCountNormalizedSwitchBridgeEnergyCriticalExponent : ℝ :=
  poissonSwitchBridgeEnergyCriticalExponent*(4/Real.pi)

theorem integrable_exp_mul_poissonCountNormalizedSwitchBridgeEnergyLimitLaw_iff (a : ℝ) :
    Integrable (fun x ↦ Real.exp (a*x)) (poissonCountNormalizedSwitchBridgeEnergyLimitLaw:Measure ℝ) ↔
      a < poissonCountNormalizedSwitchBridgeEnergyCriticalExponent := by
  let μ := (poissonSwitchBrownianBridgePathLaw:Measure C(unitInterval, ℝ))
  let c := 4/Real.pi
  have hc : 0 < c := by unfold c; positivity
  let S (f : C(unitInterval, ℝ)) := c⁻¹*unitIntervalPathEnergy f
  let F (x : ℝ) := Real.exp (a*x)
  have hS : Measurable S := continuous_unitIntervalPathEnergy.measurable.const_mul _
  have hF : Measurable F := Real.continuous_exp.measurable.comp (measurable_id.const_mul _)
  have he : F ∘ S = fun f ↦ Real.exp ((a/c)*unitIntervalPathEnergy f) := by
    funext f
    simp only [Function.comp_apply,F,S,div_eq_mul_inv,mul_assoc]
  have hMap : (poissonCountNormalizedSwitchBridgeEnergyLimitLaw:Measure ℝ) = μ.map S :=
    congrArg ProbabilityMeasure.toMeasure poissonCountNormalizedSwitchBridgeEnergyLimitLaw_eq_scaledPathEnergy
  change Integrable F _ ↔ _
  rw [hMap,integrable_map_measure hF.aestronglyMeasurable hS.aemeasurable,he,
    integrable_exp_mul_poissonSwitchBrownianBridgeEnergy_iff,div_lt_iff₀ hc]
  rfl

theorem integral_exp_mul_poissonCountNormalizedSwitchBridgeEnergyLimitLaw {a : ℝ}
    (ha : 0 < a) (hcrit : a < poissonCountNormalizedSwitchBridgeEnergyCriticalExponent) :
    (∫ x, Real.exp (a*x) ∂(poissonCountNormalizedSwitchBridgeEnergyLimitLaw:Measure ℝ)) =
      let x := Real.sqrt (2*(a/(4/Real.pi))*poissonSwitchVarianceRate)
      Real.sqrt (x/Real.sin x) := by
  let μ := (poissonSwitchBrownianBridgePathLaw:Measure C(unitInterval, ℝ))
  let c := 4/Real.pi
  have hc : 0 < c := by unfold c; positivity
  let S (f : C(unitInterval, ℝ)) := c⁻¹*unitIntervalPathEnergy f
  let F (x : ℝ) := Real.exp (a*x)
  have hS : Measurable S := continuous_unitIntervalPathEnergy.measurable.const_mul _
  have hF : Measurable F := Real.continuous_exp.measurable.comp (measurable_id.const_mul _)
  have he : F ∘ S = fun f ↦ Real.exp ((a/c)*unitIntervalPathEnergy f) := by
    funext f
    simp only [Function.comp_apply,F,S,div_eq_mul_inv,mul_assoc]
  have hMap : (poissonCountNormalizedSwitchBridgeEnergyLimitLaw:Measure ℝ) = μ.map S :=
    congrArg ProbabilityMeasure.toMeasure poissonCountNormalizedSwitchBridgeEnergyLimitLaw_eq_scaledPathEnergy
  change (∫ x, F x ∂(poissonCountNormalizedSwitchBridgeEnergyLimitLaw:Measure ℝ)) = _
  rw [hMap,integral_map hS.aemeasurable hF.aestronglyMeasurable]
  change (∫ f, (F ∘ S) f ∂μ) = _
  rw [he]
  exact integral_exp_mul_poissonSwitchBrownianBridgeEnergy (div_pos ha hc) ((div_lt_iff₀ hc).mpr hcrit)

theorem measureReal_poissonCountNormalizedSwitchBridgeEnergyLimitLaw_chernoff
    {a : ℝ} (ha : 0 < a) (hcrit : a < poissonCountNormalizedSwitchBridgeEnergyCriticalExponent) (t : ℝ) :
    (poissonCountNormalizedSwitchBridgeEnergyLimitLaw:Measure ℝ).real (Ioi t) ≤
      let x := Real.sqrt (2*(a/(4/Real.pi))*poissonSwitchVarianceRate)
      Real.sqrt (x/Real.sin x)*Real.exp (-a*t) := by
  let μ := (poissonCountNormalizedSwitchBridgeEnergyLimitLaw:Measure ℝ)
  let G (x : ℝ) := Real.exp (a*x)
  have hI : Integrable G μ := (integrable_exp_mul_poissonCountNormalizedSwitchBridgeEnergyLimitLaw_iff a).mpr hcrit
  have h₀ : 0 ≤ᵐ[μ] G := ae_of_all _ fun _ ↦ (Real.exp_pos _).le
  have hMarkov := mul_meas_ge_le_integral_of_nonneg h₀ hI (Real.exp (a*t))
  have hSub : Ioi t ⊆ {x | Real.exp (a*t) ≤ G x} := fun x hx ↦
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (show t < x from hx).le ha.le)
  have h := (mul_le_mul_of_nonneg_left (measureReal_mono (μ:=μ) hSub) (Real.exp_pos _).le).trans hMarkov
  have hEq := integral_exp_mul_poissonCountNormalizedSwitchBridgeEnergyLimitLaw ha hcrit
  change (∫ x, G x ∂μ) = _ at hEq
  rw [hEq] at h
  have hExp : Real.exp (-a*t) = (Real.exp (a*t))⁻¹ := by rw [neg_mul,Real.exp_neg]
  dsimp only
  rw [hExp,← div_eq_mul_inv]
  exact (le_div_iff₀ (Real.exp_pos (a*t))).mpr (by simpa only [mul_comm (Real.exp (a*t))] using h)

end NHBandPoisson.PlanarPoissonSample
