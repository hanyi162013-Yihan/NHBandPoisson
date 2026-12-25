module

public import NHBandPoisson.CenteredBridgeEnergyConvolution
public import NHBandPoisson.PoissonSwitchBridgeEnergyLeadingModeRemainderMoment
public import NHBandPoisson.RealShapeGammaMoments
public import Mathlib.Probability.Distributions.Exponential

/-! The two lowest Gaussian modes of the centered energy combine
to give an exponential variable independent of all higher modes. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ProbabilityTheory

namespace NHBandPoisson

open PlanarPoissonSample

def quadraticRingCenteredBridgeEnergyTailRate (q : ℝ) : ℝ :=
  4*(1-q)*Real.pi^2/3

theorem quadraticRingCenteredBridgeEnergyTailRate_pos {q : ℝ} (hq : q < 1) :
    0 < quadraticRingCenteredBridgeEnergyTailRate q := by
  unfold quadraticRingCenteredBridgeEnergyTailRate
  positivity [sub_pos.mpr hq,Real.pi_pos]

def centeredBridgeEnergyComponentScale (q : ℝ) : ℝ :=
  (1 / (2 * (1-q) / 3))/(4*poissonSwitchVarianceRate)

private theorem centeredBridgeEnergyComponentScale_pos {q : ℝ} (hq : q < 1) :
    0 < centeredBridgeEnergyComponentScale q := by
  unfold centeredBridgeEnergyComponentScale
  positivity [sub_pos.mpr hq,poissonSwitchVarianceRate_pos]

private theorem tailRate_mul_componentScale {q : ℝ} (hq : q < 1) :
    quadraticRingCenteredBridgeEnergyTailRate q * centeredBridgeEnergyComponentScale q =
      poissonSwitchBridgeEnergyCriticalExponent := by
  unfold quadraticRingCenteredBridgeEnergyTailRate centeredBridgeEnergyComponentScale
    poissonSwitchBridgeEnergyCriticalExponent
  field_simp [(sub_pos.mpr hq).ne',poissonSwitchVarianceRate_pos.ne']

def scaledBridgeLeadingRemainderLaw (q : ℝ) : ProbabilityMeasure ℝ :=
  poissonSwitchBrownianBridgePathLaw.map
    (fun f ↦ centeredBridgeEnergyComponentScale q * poissonSwitchBridgeEnergyLeadingModeRemainder f)

private theorem continuous_poissonSwitchBridgeEnergyLeadingModeRemainder :
    Continuous poissonSwitchBridgeEnergyLeadingModeRemainder :=
  continuous_unitIntervalPathEnergy.sub (continuous_poissonSwitchBridgeEnergyPartialSum 1)

private theorem ae_scaledBridgeLeadingRemainderLaw_nonneg {q : ℝ} (hq : q < 1) :
    ∀ᵐ x ∂(scaledBridgeLeadingRemainderLaw q : Measure ℝ), 0 ≤ x := by
  let μ := (poissonSwitchBrownianBridgePathLaw : Measure C(unitInterval, ℝ))
  let c := centeredBridgeEnergyComponentScale q
  let S (f : C(unitInterval, ℝ)) := c * poissonSwitchBridgeEnergyLeadingModeRemainder f
  have hS : Measurable S :=
    (continuous_poissonSwitchBridgeEnergyLeadingModeRemainder.const_mul c).measurable
  change ∀ᵐ x ∂μ.map S, 0 ≤ x
  apply (ae_map_iff hS.aemeasurable measurableSet_Ici).mpr
  exact ae_of_all _ fun f ↦ mul_nonneg (centeredBridgeEnergyComponentScale_pos hq).le
    (sub_nonneg.mpr (poissonSwitchBridgeEnergyPartialSum_le 1 f))

def quadraticRingCenteredBridgeEnergyRemainderLaw (q : ℝ) : ProbabilityMeasure ℝ :=
  independentRealSumWithShiftLaw 0 (scaledBridgeLeadingRemainderLaw q) (scaledBridgeLeadingRemainderLaw q)

private theorem realProbabilityLaplace_poissonSwitchBridgeEnergyRawLaw_split {q a : ℝ}
    (hq : q < 1) (ha : 0 ≤ a) :
    let c := centeredBridgeEnergyComponentScale q
    let V := poissonSwitchBridgeSineVariance 0
    realProbabilityLaplace poissonSwitchBridgeEnergyRawLaw (a*c) =
      (Real.sqrt (1+2*(a*c)*V))⁻¹ * realProbabilityLaplace (scaledBridgeLeadingRemainderLaw q) a := by
  intro c V
  let μ := (poissonSwitchBrownianBridgePathLaw : Measure C(unitInterval, ℝ))
  let Y := poissonSwitchBridgeEnergyPartialSum 1
  let R := poissonSwitchBridgeEnergyLeadingModeRemainder
  let F (x : ℝ) := Real.exp (-(a*c)*x)
  let G (x : ℝ) := Real.exp (-a*x)
  let S (f : C(unitInterval, ℝ)) := c*R f
  have hY : Measurable Y := (continuous_poissonSwitchBridgeEnergyPartialSum 1).measurable
  have hR : Measurable R := continuous_poissonSwitchBridgeEnergyLeadingModeRemainder.measurable
  have hS : Measurable S := hR.const_mul _
  have hF : Measurable F := Real.continuous_exp.measurable.comp (measurable_id.const_mul _)
  have hG : Measurable G := Real.continuous_exp.measurable.comp (measurable_id.const_mul _)
  have hRaw : realProbabilityLaplace poissonSwitchBridgeEnergyRawLaw (a*c) =
      ∫ f, F (unitIntervalPathEnergy f) ∂μ := by
    exact integral_map continuous_unitIntervalPathEnergy.measurable.aemeasurable hF.aestronglyMeasurable
  have hRem : realProbabilityLaplace (scaledBridgeLeadingRemainderLaw q) a = ∫ f, F (R f) ∂μ := by
    change (∫ x, G x ∂μ.map S) = _
    rw [integral_map hS.aemeasurable hG.aestronglyMeasurable]
    apply integral_congr_ae
    filter_upwards with f
    change Real.exp (-a*(c*R f)) = Real.exp (-(a*c)*R f)
    congr 1
    ring
  have hFirst : (∫ f, F (Y f) ∂μ) = (Real.sqrt (1+2*(a*c)*V))⁻¹ := by
    have h := integral_exp_neg_mul_poissonSwitchBridgeEnergyPartialSum 1
      (mul_nonneg ha (centeredBridgeEnergyComponentScale_pos hq).le)
    exact h.trans (by simp [V,c])
  have he (f : C(unitInterval, ℝ)) : F (unitIntervalPathEnergy f) = F (Y f)*F (R f) := by
    have hAdd : unitIntervalPathEnergy f = Y f+R f := by
      dsimp [Y,R,poissonSwitchBridgeEnergyLeadingModeRemainder]
      ring
    rw [hAdd]
    unfold F
    rw [mul_add,Real.exp_add]
  have hInd : IndepFun (F ∘ Y) (F ∘ R) μ :=
    (indepFun_poissonSwitchBridgeEnergyPartialSum_remainder 1).comp hF hF
  rw [hRaw,hRem,← hFirst]
  simp_rw [he]
  exact hInd.integral_fun_mul_eq_mul_integral (hF.comp hY).aestronglyMeasurable
    (hF.comp hR).aestronglyMeasurable

set_option maxHeartbeats 9000000 in
theorem quadraticRingCenteredBridgeEnergyLaw_eq_exponential_add_remainder
    {q : ℝ} (hq : 0 ≤ q) (hq' : q < 1) :
    let β := quadraticRingCenteredBridgeEnergyTailRate q
    let E : ProbabilityMeasure ℝ := ⟨expMeasure β,
      isProbabilityMeasure_expMeasure (quadraticRingCenteredBridgeEnergyTailRate_pos hq')⟩
    quadraticRingCenteredBridgeEnergyLaw q hq hq' =
      independentRealSumWithShiftLaw 0 E (quadraticRingCenteredBridgeEnergyRemainderLaw q) := by
  intro β E
  let c := centeredBridgeEnergyComponentScale q
  let R := scaledBridgeLeadingRemainderLaw q
  let V := poissonSwitchBridgeSineVariance 0
  have hβ : 0 < β := quadraticRingCenteredBridgeEnergyTailRate_pos hq'
  have hc : 0 < c := centeredBridgeEnergyComponentScale_pos hq'
  have hV : 0 < V := poissonSwitchBridgeSineVariance_pos 0
  have hCrit : β*c = poissonSwitchBridgeEnergyCriticalExponent := tailRate_mul_componentScale hq'
  have hOne : 2*(β*c)*V = 1 := by
    rw [hCrit]
    simp only [V,poissonSwitchBridgeSineVariance,unitIntervalSineFrequency,Nat.cast_zero,zero_add,one_mul,
      poissonSwitchBridgeEnergyCriticalExponent]
    field_simp [poissonSwitchVarianceRate_pos.ne',Real.pi_ne_zero]
  have hR := ae_scaledBridgeLeadingRemainderLaw_nonneg hq'
  have hRem := ae_independentRealSumWithShiftLaw_nonneg le_rfl hR hR
  have hE : ∀ᵐ x ∂(E : Measure ℝ), 0 ≤ x := ae_realShapeGamma_nonneg 1 β
  apply ProbabilityMeasure.toMeasure_injective
  apply measure_eq_of_nonnegative_laplace
    (ae_quadraticRingCenteredBridgeEnergyLaw_nonneg hq hq')
    (ae_independentRealSumWithShiftLaw_nonneg le_rfl hE hRem)
  intro a ha
  let K := 1+2*(a*c)*V
  have hK : 0 < K := by dsimp [K]; positivity
  have hExp : (∫ x, Real.exp (-a*x) ∂(E : Measure ℝ)) = K⁻¹ := by
    change (∫ x, Real.exp (-a*x) ∂gammaMeasure 1 β) = _
    rw [integral_exp_neg_mul_realShapeGamma zero_lt_one hβ ha,Real.rpow_one]
    have he : β*K = β+a := by
      have he' : β*K = β+a*(2*(β*c)*V) := by dsimp [K]; ring
      rw [he',hOne,mul_one]
    rw [← he]
    field_simp [hβ.ne',hK.ne']
  have hRing := realProbabilityLaplace_quadraticRingCenteredBridgeEnergyLaw_eq_sq hq hq' ha
  change (∫ x, Real.exp (-a*x) ∂(quadraticRingCenteredBridgeEnergyLaw q hq hq' : Measure ℝ)) =
    (realProbabilityLaplace poissonSwitchBridgeEnergyRawLaw (a*c))^2 at hRing
  rw [hRing]
  have hSplit := realProbabilityLaplace_poissonSwitchBridgeEnergyRawLaw_split hq' ha
  change realProbabilityLaplace poissonSwitchBridgeEnergyRawLaw (a*c) =
    (Real.sqrt K)⁻¹*realProbabilityLaplace R a at hSplit
  rw [hSplit,mul_pow,inv_pow,Real.sq_sqrt hK.le]
  change K⁻¹*(∫ x, Real.exp (-a*x) ∂(R : Measure ℝ))^2 =
    ∫ x, Real.exp (-a*x) ∂(independentRealSumWithShiftLaw 0 E (independentRealSumWithShiftLaw 0 R R) : Measure ℝ)
  simp only [integral_exp_neg_mul_independentRealSumWithShiftLaw,mul_zero,Real.exp_zero,one_mul,hExp,pow_two]

theorem integrable_and_integral_exp_tailRate_mul_quadraticRingCenteredBridgeEnergyRemainderLaw
    {q : ℝ} (hq : q < 1) :
    let β := quadraticRingCenteredBridgeEnergyTailRate q
    let P := (quadraticRingCenteredBridgeEnergyRemainderLaw q : Measure ℝ)
    Integrable (fun x ↦ Real.exp (β*x)) P ∧ (∫ x, Real.exp (β*x) ∂P) = 2 := by
  intro β P
  let X := C(unitInterval, ℝ)
  let μ := (poissonSwitchBrownianBridgePathLaw : Measure X)
  let c := centeredBridgeEnergyComponentScale q
  let R := scaledBridgeLeadingRemainderLaw q
  let S (f : X) := c*poissonSwitchBridgeEnergyLeadingModeRemainder f
  let G (x : ℝ) := Real.exp (β*x)
  let F (p : ℝ × ℝ) := 0+p.1+p.2
  have hS : Measurable S :=
    (continuous_poissonSwitchBridgeEnergyLeadingModeRemainder.const_mul _).measurable
  have hG : Measurable G := Real.continuous_exp.measurable.comp (measurable_id.const_mul _)
  have hF : Measurable F := (measurable_fst.const_add _).add measurable_snd
  have hCrit : β*c = poissonSwitchBridgeEnergyCriticalExponent := tailRate_mul_componentScale hq
  have hC (f : X) : G (S f) = Real.exp
      (poissonSwitchBridgeEnergyCriticalExponent*poissonSwitchBridgeEnergyLeadingModeRemainder f) := by
    change Real.exp (β*(c*poissonSwitchBridgeEnergyLeadingModeRemainder f)) = _
    rw [← mul_assoc,hCrit]
  have hβ₀ := poissonSwitchBridgeEnergyCriticalExponent_pos
  have hRaw := (integrable_and_integral_exp_mul_poissonSwitchBridgeEnergyLeadingModeRemainder hβ₀
    (show poissonSwitchBridgeEnergyCriticalExponent < 4*poissonSwitchBridgeEnergyCriticalExponent by linarith)).1
  have hI : Integrable G (R : Measure ℝ) := by
    change Integrable G (μ.map S)
    rw [integrable_map_measure hG.aestronglyMeasurable hS.aemeasurable]
    change Integrable (fun f ↦ G (S f)) μ
    simpa only [hC] using hRaw
  have hMean : (∫ x, G x ∂(R : Measure ℝ)) = Real.sqrt 2 := by
    change (∫ x, G x ∂μ.map S) = _
    rw [integral_map hS.aemeasurable hG.aestronglyMeasurable]
    exact (integral_congr_ae (ae_of_all _ hC)).trans
      integral_exp_critical_mul_poissonSwitchBridgeEnergyLeadingModeRemainder
  have he (p : ℝ × ℝ) : G (F p) = G p.1*G p.2 := by
    unfold G F
    rw [zero_add,mul_add,Real.exp_add]
  change Integrable G (((R : Measure ℝ).prod (R : Measure ℝ)).map F) ∧ _
  constructor
  · rw [integrable_map_measure hG.aestronglyMeasurable hF.aemeasurable]
    change Integrable (fun p ↦ G (F p)) ((R : Measure ℝ).prod (R : Measure ℝ))
    simpa only [he] using hI.mul_prod hI
  · change (∫ x, G x ∂((R : Measure ℝ).prod (R : Measure ℝ)).map F) = _
    rw [integral_map hF.aemeasurable hG.aestronglyMeasurable]
    change (∫ p, G (F p) ∂(R : Measure ℝ).prod (R : Measure ℝ)) = _
    simp_rw [he]
    rw [integral_prod_mul,hMean,← pow_two,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]

end NHBandPoisson
