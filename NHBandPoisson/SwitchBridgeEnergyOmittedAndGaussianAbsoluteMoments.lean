module

public import NHBandPoisson.PoissonSwitchBridgeEnergyCenteredRemainderMoments
public import NHBandPoisson.CountNormalizedSwitchBridgeEnergyMomentMatchedLaw
public import NHBandPoisson.CenteredAbsoluteThirdMoment

/-! The omitted centered energy and its matched Gaussian replacement
have absolute third moments of order variance to the power three halves. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators ProbabilityTheory

namespace NHBandPoisson.PlanarPoissonSample

theorem poissonSwitchBridgeEnergyOmittedVariance_pos (N : ℕ) :
    0 < poissonSwitchBridgeEnergyOmittedVariance N := by
  have h := (summable_twice_squared_poissonSwitchBridgeSineVariance_tail N).sum_le_tsum
    (Finset.range 1) (fun _ _ ↦ by positivity)
  rw [← poissonSwitchBridgeEnergyOmittedVariance_eq_tsum] at h
  simp only [Finset.sum_range_one, add_zero] at h
  exact (mul_pos (by norm_num) (sq_pos_of_pos (poissonSwitchBridgeSineVariance_pos N))).trans_le h

theorem integrable_and_integral_abs_cube_poissonSwitchBridgeEnergy_centered_remainder_le (N : ℕ) :
    let μ := (poissonSwitchBrownianBridgePathLaw : Measure C(unitInterval, ℝ))
    let D (f : C(unitInterval, ℝ)) := unitIntervalPathEnergy f - poissonSwitchBridgeEnergyPartialSum N f -
      poissonSwitchBridgeEnergyOmittedMean N
    let V := poissonSwitchBridgeEnergyOmittedVariance N
    Integrable (fun f ↦ |D f|^3) μ ∧
      (∫ f, |D f|^3 ∂μ) ≤ ((poissonSwitchBridgeEnergyRemainderFourthMomentBound+1)/2)*V*Real.sqrt V := by
  intro μ D V
  let R (f : C(unitInterval, ℝ)) := unitIntervalPathEnergy f - poissonSwitchBridgeEnergyPartialSum N f
  let m := poissonSwitchBridgeEnergyOmittedMean N
  have hR : Measurable R := continuous_unitIntervalPathEnergy.measurable.sub
    (continuous_poissonSwitchBridgeEnergyPartialSum N).measurable
  have hD : Measurable D := hR.sub_const m
  obtain ⟨hR₂,hVar⟩ := memLp_two_and_variance_poissonSwitchBridgeEnergy_remainder N
  have hM : (∫ f, R f ∂μ) = m := integral_poissonSwitchBridgeEnergy_remainder_eq_omittedMean N
  have h₂ : Integrable (fun f ↦ (D f)^2) μ := (hR₂.sub (memLp_const m)).integrable_sq
  have hV : (∫ f, (D f)^2 ∂μ) = V := by
    rw [variance_eq_integral hR.aemeasurable,hM] at hVar
    exact hVar
  obtain ⟨h₄,hB⟩ := integrable_and_integral_fourth_poissonSwitchBridgeEnergy_centered_remainder_le N
  exact integrable_abs_cube_and_le_of_second_fourth_moments hD h₂ h₄
    (poissonSwitchBridgeEnergyOmittedVariance_pos N) hV hB

theorem integrable_and_integral_abs_cube_gaussianReal_centered_le
    (m : ℝ) {V : ℝ} (hV : 0 < V) :
    let μ := gaussianReal m V.toNNReal
    Integrable (fun x ↦ |x-m|^3) μ ∧ (∫ x, |x-m|^3 ∂μ) ≤ 2*V*Real.sqrt V := by
  intro μ
  let ν := gaussianReal 0 V.toNNReal
  let D (x : ℝ) := x-m
  have hD : Measurable D := measurable_id.sub_const m
  have hMap : μ.map D = ν := by
    change (gaussianReal m V.toNNReal).map (fun x ↦ x-m) = _
    rw [gaussianReal_map_sub_const,sub_self]
  have hM : (∫ x, id x ∂ν) = 0 := integral_id_gaussianReal
  have h₂ : Integrable (fun x ↦ x^2) ν := (memLp_id_gaussianReal 2 : MemLp id 2 ν).integrable_sq
  have h₄ : Integrable (fun x ↦ x^4) ν :=
    integrable_pow_of_memLp_four (memLp_id_gaussianReal 4) (le_refl _)
  have hI : (∫ x, x^2 ∂ν) = V := by
    have h := variance_id_gaussianReal (μ := 0) (v := V.toNNReal)
    rw [variance_eq_integral measurable_id.aemeasurable,hM,Real.coe_toNNReal _ hV.le] at h
    simpa only [id_eq,sub_zero] using h
  have hJ : (∫ x, x^4 ∂ν) ≤ 3*V^2 := by
    unfold ν
    rw [integral_four_gaussianReal_zero,Real.coe_toNNReal _ hV.le]
  obtain ⟨hi,hb⟩ := integrable_abs_cube_and_le_of_second_fourth_moments
    (μ := ν) (X := id) measurable_id h₂ h₄ hV hI hJ
  let G (x : ℝ) := |x|^3
  have hG : Measurable G := continuous_abs.measurable.pow_const _
  have hMP : MeasurePreserving D μ ν := ⟨hD,hMap⟩
  refine ⟨hMP.integrable_comp_of_integrable hi, ?_⟩
  change (∫ x, G (D x) ∂μ) ≤ _
  rw [← integral_map hD.aemeasurable hG.aestronglyMeasurable,hMap]
  norm_num at hb
  exact hb

theorem integrable_and_integral_abs_cube_poissonSwitchBridgeEnergy_centred_gaussian_le (N : ℕ) :
    let μ := (poissonSwitchBridgeEnergyGaussianRemainderLaw N : Measure ℝ)
    let m := poissonSwitchBridgeEnergyOmittedMean N
    let V := poissonSwitchBridgeEnergyOmittedVariance N
    Integrable (fun x ↦ |x-m|^3) μ ∧ (∫ x, |x-m|^3 ∂μ) ≤ 2*V*Real.sqrt V :=
  integrable_and_integral_abs_cube_gaussianReal_centered_le _
    (poissonSwitchBridgeEnergyOmittedVariance_pos N)

end NHBandPoisson.PlanarPoissonSample
