module

public import NHBandPoisson.PoissonSwitchBridgeEnergyExponentialMoment
public import NHBandPoisson.UnitIntervalShiftedSineProduct

/-! Once the first sine coordinate is removed, exponential moments
remain finite up to four times the first-mode critical exponent. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory Topology BigOperators ENNReal

namespace NHBandPoisson.PlanarPoissonSample

def poissonSwitchBridgeEnergyLeadingModeRemainder (f : C(unitInterval, ℝ)) : ℝ :=
  unitIntervalPathEnergy f-poissonSwitchBridgeEnergyPartialSum 1 f

def unitIntervalShiftedSineProductValue (x : ℝ) : ℝ :=
  if x = Real.pi then 1/2 else (Real.sin x/x)/(1-x^2/Real.pi^2)

theorem unitIntervalShiftedSineProductValue_pos {x : ℝ} (hx : 0 < x) (hx₂ : x < 2*Real.pi) :
    0 < unitIntervalShiftedSineProductValue x := by
  rcases lt_trichotomy x Real.pi with h | h | h
  · rw [unitIntervalShiftedSineProductValue,ite_eq_right h.ne]
    exact div_pos (div_pos (Real.sin_pos_of_pos_of_lt_pi hx h) hx)
      (sub_pos.mpr ((div_lt_one (pow_pos Real.pi_pos 2)).mpr ((sq_lt_sq₀ hx.le Real.pi_pos.le).mpr h)))
  · rw [unitIntervalShiftedSineProductValue,if_pos h]
    norm_num
  · rw [unitIntervalShiftedSineProductValue,ite_eq_right h.ne']
    have hSin : Real.sin x < 0 := by
      have hS := Real.sin_pos_of_pos_of_lt_pi (show 0 < x-Real.pi by linarith) (show x-Real.pi < Real.pi by linarith)
      rw [Real.sin_sub_pi] at hS
      linarith
    exact div_pos_of_neg_of_neg (div_neg_of_neg_of_pos hSin hx)
      (sub_neg.mpr ((one_lt_div (pow_pos Real.pi_pos 2)).mpr ((sq_lt_sq₀ Real.pi_pos.le hx.le).mpr h)))

set_option maxHeartbeats 2000000 in
theorem integrable_and_integral_exp_mul_poissonSwitchBridgeEnergyLeadingModeRemainder {a : ℝ}
    (ha : 0 < a) (hcrit : a < 4*poissonSwitchBridgeEnergyCriticalExponent) :
    let μ := (poissonSwitchBrownianBridgePathLaw:Measure C(unitInterval, ℝ))
    let x := Real.sqrt (2*a*poissonSwitchVarianceRate)
    let G (f : C(unitInterval, ℝ)) := Real.exp (a*poissonSwitchBridgeEnergyLeadingModeRemainder f)
    Integrable G μ ∧ (∫ f, G f ∂μ) = (Real.sqrt (unitIntervalShiftedSineProductValue x))⁻¹ := by
  intro μ x G
  have hσ : 0 < 2*poissonSwitchVarianceRate := by positivity [poissonSwitchVarianceRate_pos]
  have hx : 0 < x := Real.sqrt_pos_of_pos (by positivity [poissonSwitchVarianceRate_pos])
  have hx₂ : x^2 = 2*a*poissonSwitchVarianceRate := Real.sq_sqrt (by positivity [poissonSwitchVarianceRate_pos])
  have h2π : x < 2*Real.pi := by
    apply (sq_lt_sq₀ hx.le (by positivity : 0 ≤ 2*Real.pi)).mp
    rw [hx₂]
    have hP : a < (4*Real.pi^2)/(2*poissonSwitchVarianceRate) := by
      simpa only [poissonSwitchBridgeEnergyCriticalExponent,mul_div_assoc] using hcrit
    have h := (lt_div_iff₀ hσ).mp hP
    nlinarith
  have hTerm (k : ℕ) : 1-2*a*poissonSwitchBridgeSineVariance (k+1) =
      1-x^2/(unitIntervalSineFrequency (k+1))^2 := by
    rw [hx₂,poissonSwitchBridgeSineVariance]
    ring
  have hPrec (k : ℕ) : 0 < 1-2*a*poissonSwitchBridgeSineVariance (k+1) := by
    rw [hTerm]
    have hFreq : 2*Real.pi ≤ unitIntervalSineFrequency (k+1) := by
      unfold unitIntervalSineFrequency
      push_cast
      nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) k) Real.pi_pos.le]
    exact sub_pos.mpr ((div_lt_one (pow_pos (unitIntervalSineFrequency_pos _) 2)).mpr
      ((sq_lt_sq₀ hx.le (unitIntervalSineFrequency_pos _).le).mpr (h2π.trans_le hFreq)))
  have hProd : Tendsto (fun n : ℕ ↦ ∏ k ∈ Finset.range n, (1-2*a*poissonSwitchBridgeSineVariance (k+1)))
      atTop (𝓝 (unitIntervalShiftedSineProductValue x)) := by
    simp_rw [hTerm]
    by_cases he : x = Real.pi
    · rw [unitIntervalShiftedSineProductValue,if_pos he,he]
      exact tendsto_unitIntervalSineFrequency_shiftedProduct_at_pi
    · rw [unitIntervalShiftedSineProductValue,ite_eq_right he]
      exact tendsto_unitIntervalSineFrequency_shiftedReal_product hx he
  have hLin := lintegral_exp_mul_poissonSwitchBridgeEnergyRemainder_of_product 1 ha.le
    (unitIntervalShiftedSineProductValue_pos hx h2π) hPrec hProd
  have hG : Measurable G := Real.continuous_exp.measurable.comp
    ((continuous_unitIntervalPathEnergy.sub (continuous_poissonSwitchBridgeEnergyPartialSum 1)).measurable.const_mul a)
  have hG₀ (f : C(unitInterval, ℝ)) : 0 ≤ G f := (Real.exp_pos _).le
  have hI : Integrable G μ :=
    (lintegral_ofReal_ne_top_iff_integrable hG.aestronglyMeasurable (ae_of_all _ hG₀)).mp
      (hLin.trans_ne ENNReal.ofReal_ne_top)
  refine ⟨hI,?_⟩
  change (∫⁻ f, ENNReal.ofReal (G f) ∂μ) = _ at hLin
  rw [← ofReal_integral_eq_lintegral_ofReal hI (ae_of_all _ hG₀)] at hLin
  exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg hG₀) (inv_nonneg.mpr (Real.sqrt_nonneg _))).mp hLin

theorem integral_exp_critical_mul_poissonSwitchBridgeEnergyLeadingModeRemainder :
    (∫ f, Real.exp (poissonSwitchBridgeEnergyCriticalExponent*poissonSwitchBridgeEnergyLeadingModeRemainder f)
      ∂(poissonSwitchBrownianBridgePathLaw:Measure _)) = Real.sqrt 2 := by
  have hb := poissonSwitchBridgeEnergyCriticalExponent_pos
  have h := (integrable_and_integral_exp_mul_poissonSwitchBridgeEnergyLeadingModeRemainder hb
    (show poissonSwitchBridgeEnergyCriticalExponent < 4*poissonSwitchBridgeEnergyCriticalExponent by linarith)).2
  have he : Real.sqrt (2*poissonSwitchBridgeEnergyCriticalExponent*poissonSwitchVarianceRate) = Real.pi := by
    rw [show 2*poissonSwitchBridgeEnergyCriticalExponent*poissonSwitchVarianceRate = Real.pi^2 by
      unfold poissonSwitchBridgeEnergyCriticalExponent
      field_simp [poissonSwitchVarianceRate_pos.ne'],Real.sqrt_sq Real.pi_pos.le]
  rw [he,unitIntervalShiftedSineProductValue,if_pos rfl,← Real.sqrt_inv] at h
  norm_num at h
  exact h

end NHBandPoisson.PlanarPoissonSample
