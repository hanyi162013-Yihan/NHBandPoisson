module

public import NHBandPoisson.BridgeEnergyGaussianAndDiracRemainderFifth
public import NHBandPoisson.PoissonSwitchBridgeEnergyRemainderExponentialBound
public import NHBandPoisson.PoissonSwitchBridgeEnergyRemainderFourthDifference

/-! Moment data used to compare the mean-corrected, Gaussian and
shifted-gamma references in a common integrated expansion. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory
open scoped NNReal ProbabilityTheory

namespace NHBandPoisson.PlanarPoissonSample

def bridgeEnergyRemainderFifthBound : ℝ :=
  (240*Real.exp 1)*4^5+standardGaussianAbsoluteFifthMoment

theorem bridgeEnergyRemainderFifthBound_nonneg : 0 ≤ bridgeEnergyRemainderFifthBound := by
  unfold bridgeEnergyRemainderFifthBound
  have := standardGaussianAbsoluteFifthMoment_nonneg
  positivity

structure BridgeEnergyReferenceMomentBounds (N : ℕ) (R : ProbabilityMeasure ℝ) (V C W : ℝ) : Prop where
  fourthIntegrable : Integrable (fun y ↦ (y-poissonSwitchBridgeEnergyOmittedMean N)^4) (R : Measure ℝ)
  fifthIntegrable : Integrable (fun y ↦ |y-poissonSwitchBridgeEnergyOmittedMean N|^5) (R : Measure ℝ)
  centeredMean : (∫ y, y-poissonSwitchBridgeEnergyOmittedMean N ∂(R : Measure ℝ)) = 0
  centeredSecond : (∫ y, (y-poissonSwitchBridgeEnergyOmittedMean N)^2 ∂(R : Measure ℝ)) = V
  centeredThird : (∫ y, (y-poissonSwitchBridgeEnergyOmittedMean N)^3 ∂(R : Measure ℝ)) = C
  centeredFourth : (∫ y, (y-poissonSwitchBridgeEnergyOmittedMean N)^4 ∂(R : Measure ℝ)) = W
  fifthBound : (∫ y, |y-poissonSwitchBridgeEnergyOmittedMean N|^5 ∂(R : Measure ℝ)) ≤
    bridgeEnergyRemainderFifthBound*(Real.sqrt (poissonSwitchBridgeEnergyOmittedVariance N))^5

theorem bridgeEnergyReferenceMomentBounds_dirac (N : ℕ) :
    BridgeEnergyReferenceMomentBounds N (poissonSwitchBridgeEnergyDiracRemainderLaw N) 0 0 0 := by
  have hB := bridgeEnergyRemainderFifthBound_nonneg
  constructor
  · exact integrable_dirac (by simp)
  · exact integrable_dirac (by simp)
  all_goals
    simp only [poissonSwitchBridgeEnergyDiracRemainderLaw,ProbabilityMeasure.coe_mk,
      integral_dirac,sub_self,abs_zero,zero_pow (by decide : (2:ℕ) ≠ 0),
      zero_pow (by decide : (3:ℕ) ≠ 0),zero_pow (by decide : (4:ℕ) ≠ 0),
      zero_pow (by decide : (5:ℕ) ≠ 0)]
  positivity

theorem bridgeEnergyReferenceMomentBounds_gaussian (N : ℕ) :
    let V := poissonSwitchBridgeEnergyOmittedVariance N
    BridgeEnergyReferenceMomentBounds N (poissonSwitchBridgeEnergyGaussianRemainderLaw N) V 0 (3*V^2) := by
  intro V
  let m := poissonSwitchBridgeEnergyOmittedMean N
  have hV : 0 ≤ V := poissonSwitchBridgeEnergyOmittedVariance_nonneg N
  have h := gaussianReal_centered_ordinary_moments m V.toNNReal
  simp only [Real.coe_toNNReal _ hV] at h
  obtain ⟨h₄,hm,h₂,h₃,hW⟩ := h
  obtain ⟨h₅,hWB⟩ := integrable_and_integral_abs_fifth_gaussian_remainder N
  refine ⟨h₄,h₅,hm,h₂,h₃,hW,hWB.le.trans ?_⟩
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  unfold bridgeEnergyRemainderFifthBound
  have : 0 ≤ (240*Real.exp 1)*4^5 := by positivity
  linarith

theorem bridgeEnergyReferenceMomentBounds_shiftedGamma (N : ℕ) :
    let V := poissonSwitchBridgeEnergyOmittedVariance N
    let W := 3*V^2+48*poissonSwitchBridgeSineVariancePowerTail 4 N-
      poissonSwitchBridgeEnergyRemainderFourthDifference N
    BridgeEnergyReferenceMomentBounds N (poissonSwitchBridgeEnergyShiftedGammaRemainderLaw N)
      V (8*poissonSwitchBridgeSineVariancePowerTail 3 N) W := by
  intro V W
  let m := poissonSwitchBridgeEnergyOmittedMean N
  let R := (poissonSwitchBridgeEnergyShiftedGammaRemainderLaw N : Measure ℝ)
  let Y (y : ℝ) := y-m
  obtain ⟨hm,h₂,h₃,_⟩ := poissonSwitchBridgeEnergyShiftedGammaRemainderLaw_moments N
  have hY : Integrable Y R := by
    simpa only [pow_one] using
      integrable_poissonSwitchBridgeEnergyShiftedGammaRemainderLaw_centered_pow N 1
  have hId : Integrable (fun y : ℝ ↦ y) R := by
    have he (y : ℝ) : y = Y y+m := by unfold Y; ring
    exact (hY.add (integrable_const m)).congr (ae_of_all _ fun y ↦ (he y).symm)
  have hm₀ : (∫ y, Y y ∂R) = 0 := by
    unfold Y
    rw [integral_sub hId (integrable_const m),hm]
    simp [m]
  have hW : (∫ y, (Y y)^4 ∂R) = W := by
    have h := integral_fourth_poissonSwitchBridgeEnergy_remainder_sub_shiftedGamma N
    dsimp only at h
    rw [integral_fourth_poissonSwitchBridgeEnergy_centered_remainder] at h
    unfold W Y
    linarith
  obtain ⟨_,_,h₅,hB⟩ := integrable_and_abs_fifth_poissonSwitchBridgeEnergy_remainders_le N
  refine ⟨integrable_poissonSwitchBridgeEnergyShiftedGammaRemainderLaw_centered_pow N 4,
    h₅,hm₀,h₂,h₃,hW,hB.trans ?_⟩
  change (240*Real.exp 1)*(4*Real.sqrt V)^5 ≤ _
  rw [mul_pow,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  unfold bridgeEnergyRemainderFifthBound
  have := standardGaussianAbsoluteFifthMoment_nonneg
  linarith

end NHBandPoisson.PlanarPoissonSample
