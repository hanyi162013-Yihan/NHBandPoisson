module

public import NHBandPoisson.CountNormalizedSwitchBridgeEnergyShiftedGammaLaplaceLimit
public import NHBandPoisson.PoissonSwitchBridgeEnergyCenteredCubicMoment

/-! The shifted gamma matches the ordinary first three moments of the omitted
sine squares. Its fourth central moment is controlled by the squared variance. -/

@[expose] public noncomputable section

open Function MeasureTheory ProbabilityTheory

namespace NHBandPoisson.PlanarPoissonSample

theorem poissonSwitchBridgeEnergyShiftedGammaRemainderLaw_moments (N : ℕ) :
    let R := (poissonSwitchBridgeEnergyShiftedGammaRemainderLaw N : Measure ℝ)
    let m := poissonSwitchBridgeEnergyOmittedMean N
    let V := poissonSwitchBridgeEnergyOmittedVariance N
    (∫ x, x ∂R) = m ∧
      (∫ x, (x-m)^2 ∂R) = V ∧
      (∫ x, (x-m)^3 ∂R) = 8*poissonSwitchBridgeSineVariancePowerTail 3 N ∧
      (∫ x, (x-m)^4 ∂R) = 3*V^2+6*V*(poissonSwitchBridgeEnergyGammaScale N)^2 := by
  intro R m V
  let a := poissonSwitchBridgeEnergyGammaShape N
  let θ := poissonSwitchBridgeEnergyGammaScale N
  let δ := poissonSwitchBridgeEnergyGammaShift N
  let ν := gammaMeasure a θ⁻¹
  have ha : 0 < a := poissonSwitchBridgeEnergyGammaShape_pos N
  have hθ : 0 < θ := poissonSwitchBridgeEnergyGammaScale_pos N
  letI : IsProbabilityMeasure ν := isProbabilityMeasure_gammaMeasure ha (inv_pos.mpr hθ)
  have hP := poissonSwitchBridgeEnergyGamma_parameters N
  change δ+a*θ = m ∧ a*θ^2 = V ∧
    a*θ^3 = 4*poissonSwitchBridgeSineVariancePowerTail 3 N ∧ _ at hP
  obtain ⟨hm,hV,hC,_⟩ := hP
  obtain ⟨h₁,h₂,_⟩ := integral_realShapeGamma_one_two_three ha hθ
  obtain ⟨h₃,h₄⟩ := integral_realShapeGamma_centered_cube_and_fourth ha hθ
  have hX : Integrable (fun x : ℝ ↦ x) ν := by
    simpa only [pow_one] using integrable_realShapeGamma_pow ha (inv_pos.mpr hθ) 1
  have hX₂ : Integrable (fun x : ℝ ↦ x^2) ν :=
    integrable_realShapeGamma_pow ha (inv_pos.mpr hθ) 2
  have hδ : Measurable (fun x : ℝ ↦ δ+x) := measurable_id.const_add _
  have hMap {g : ℝ → ℝ} (hg : Measurable g) :
      (∫ x, g x ∂R) = ∫ x, g (δ+x) ∂ν :=
    integral_map hδ.aemeasurable hg.aestronglyMeasurable
  have hCenter (k : ℕ) : (∫ x, (x-m)^k ∂R) = ∫ x, (x-a*θ)^k ∂ν := by
    rw [hMap (g := fun x ↦ (x-m)^k) ((measurable_id.sub_const _).pow_const _)]
    have he (x : ℝ) : δ+x-m = x-a*θ := by rw [← hm]; ring
    simp_rw [he]
  refine ⟨?_,?_,?_,?_⟩
  · rw [hMap (g := fun x : ℝ ↦ x) measurable_id]
    change (∫ x, δ+x ∂ν) = m
    rw [integral_add (integrable_const δ) hX, integral_const, probReal_univ, one_smul,h₁,hm]
  · rw [hCenter 2]
    have he (x : ℝ) : (x-a*θ)^2 = x^2-2*(a*θ)*x+(a*θ)^2 := by ring
    have hSub := integral_sub hX₂ (hX.const_mul (2*(a*θ)))
    have hAdd := integral_add (hX₂.sub (hX.const_mul (2*(a*θ)))) (integrable_const ((a*θ)^2))
    simp only [Pi.sub_apply,Pi.add_apply] at hSub hAdd
    simp_rw [he]
    rw [hAdd,hSub,integral_const_mul,integral_const,probReal_univ,one_smul,h₂,h₁,← hV]
    ring
  · rw [hCenter 3,h₃]
    linarith
  · rw [hCenter 4,h₄,← hV]
    change (3*a^2+6*a)*θ^4 = 3*(a*θ^2)^2+6*(a*θ^2)*θ^2
    ring

theorem integrable_poissonSwitchBridgeEnergyShiftedGammaRemainderLaw_centered_pow
    (N k : ℕ) :
    Integrable (fun x ↦ (x-poissonSwitchBridgeEnergyOmittedMean N)^k)
      (poissonSwitchBridgeEnergyShiftedGammaRemainderLaw N : Measure ℝ) := by
  let a := poissonSwitchBridgeEnergyGammaShape N
  let θ := poissonSwitchBridgeEnergyGammaScale N
  let δ := poissonSwitchBridgeEnergyGammaShift N
  let m := poissonSwitchBridgeEnergyOmittedMean N
  let ν := gammaMeasure a θ⁻¹
  have ha : 0 < a := poissonSwitchBridgeEnergyGammaShape_pos N
  have hθ : 0 < θ := poissonSwitchBridgeEnergyGammaScale_pos N
  letI : IsProbabilityMeasure ν := isProbabilityMeasure_gammaMeasure ha (inv_pos.mpr hθ)
  have hφ : Measurable (fun x : ℝ ↦ δ+x) := measurable_id.const_add _
  have hG : Measurable (fun x : ℝ ↦ (x-m)^k) := (measurable_id.sub_const _).pow_const _
  change Integrable (fun x ↦ (x-m)^k) (ν.map (fun x ↦ δ+x))
  rw [integrable_map_measure hG.aestronglyMeasurable hφ.aemeasurable]
  change Integrable (fun x : ℝ ↦ (δ+x-m)^k) ν
  have ht (x : ℝ) : δ+x-m = x+(δ-m) := by ring
  simp_rw [ht, add_pow]
  refine integrable_finsetSum _ fun i _ ↦ ?_
  have hI := (integrable_realShapeGamma_pow ha (inv_pos.mpr hθ) i).mul_const
    ((δ-m)^(k-i)*(k.choose i:ℝ))
  simpa only [mul_assoc] using hI

theorem integral_shiftedGamma_remainder_centered_fourth_le (N : ℕ) :
    (∫ x, (x-poissonSwitchBridgeEnergyOmittedMean N)^4
      ∂(poissonSwitchBridgeEnergyShiftedGammaRemainderLaw N : Measure ℝ)) ≤
      15*(poissonSwitchBridgeEnergyOmittedVariance N)^2 := by
  rw [(poissonSwitchBridgeEnergyShiftedGammaRemainderLaw_moments N).2.2.2]
  let V := poissonSwitchBridgeEnergyOmittedVariance N
  let θ := poissonSwitchBridgeEnergyGammaScale N
  let v := poissonSwitchBridgeSineVariance N
  have hv := (summable_poissonSwitchBridgeSineVariance_pow_tail (q:=2) (by decide) N).sum_le_tsum
    (Finset.range 1) (fun k _ ↦ sq_nonneg (poissonSwitchBridgeSineVariance (N+k)))
  simp only [Finset.sum_range_one, add_zero] at hv
  change v^2 ≤ poissonSwitchBridgeSineVariancePowerTail 2 N at hv
  have hθ : θ^2 ≤ 4*v^2 := by
    have hp := pow_le_pow_left₀ (poissonSwitchBridgeEnergyGammaScale_pos N).le
      (poissonSwitchBridgeEnergyGammaScale_le_two_sineVariance N) 2
    nlinarith
  have hB : θ^2 ≤ 2*V := by
    unfold V
    rw [poissonSwitchBridgeEnergyOmittedVariance_eq_twice_second_powerTail]
    change θ^2 ≤ 2*(2*poissonSwitchBridgeSineVariancePowerTail 2 N)
    linarith
  have h := mul_le_mul_of_nonneg_left hB (poissonSwitchBridgeEnergyOmittedVariance_nonneg N)
  change 3*V^2+6*V*θ^2 ≤ 15*V^2
  nlinarith

end NHBandPoisson.PlanarPoissonSample
