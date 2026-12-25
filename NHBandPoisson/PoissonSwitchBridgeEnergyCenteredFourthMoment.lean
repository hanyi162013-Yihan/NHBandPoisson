module

public import NHBandPoisson.PoissonSwitchBridgeEnergyCenteredCubicMoment

/-! The normal-square fourth cumulants add across the independent modes.
The fourth central moment separates them from the squared-variance term. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory ProbabilityTheory
open scoped Topology BigOperators ENNReal

namespace NHBandPoisson.PlanarPoissonSample

theorem integral_fourth_poissonSwitchBridgeCenteredEnergyBlock (N M : ℕ) :
    (∫ f, (poissonSwitchBridgeCenteredEnergyBlock N M f)^4
      ∂(poissonSwitchBrownianBridgePathLaw : Measure C(unitInterval, ℝ))) =
      3*(2*∑ k ∈ Finset.range M, (poissonSwitchBridgeSineVariance (N+k))^2)^2 +
        48*∑ k ∈ Finset.range M, (poissonSwitchBridgeSineVariance (N+k))^4 := by
  let μ := (poissonSwitchBrownianBridgePathLaw : Measure C(unitInterval, ℝ))
  let v (k : ℕ) := poissonSwitchBridgeSineVariance (N+k)
  let X (k : ℕ) := poissonSwitchBridgeCenteredSineSquare (N+k)
  let B := poissonSwitchBridgeCenteredEnergyBlock N
  let U (M : ℕ) := 2*∑ k ∈ Finset.range M, (v k)^2
  have hInd : iIndepFun X μ := by
    have h := iIndepFun_poissonSwitchBrownianBridge_sineCoordinates.precomp
      (show Injective (fun k : ℕ ↦ N+k) from fun _ _ h ↦ Nat.add_left_cancel h)
    exact h.comp (fun k x ↦ x^2-v k) (fun _ ↦ (measurable_id.pow_const 2).sub_const _)
  have hX (k : ℕ) : Measurable (X k) :=
    measurable_poissonSwitchBridgeCenteredSineSquare (N+k)
  have hM (k : ℕ) := memLp_four_and_centered_sine_moments (N+k)
  have hX₄ (k : ℕ) : (∫ f, (X k f)^4 ∂μ) = 60*(v k)^4 := by
    have h : (∫ f, (X k f)^4 ∂μ) = standardGaussianCenteredSquareFourthMoment*(v k)^4 :=
      (hM k).2.2.2
    rw [h,standardGaussianCenteredSquareFourthMoment_eq]
  have hB (M : ℕ) : MemLp (B M) 4 μ ∧ (∫ f, B M f ∂μ) = 0 ∧ (∫ f, (B M f)^2 ∂μ) = U M := by
    have h := memLp_four_and_moments_sum_centered_independent hInd hX
      (fun k ↦ (hM k).1) (fun k ↦ (hM k).2.1) (v := fun k ↦ (v k)^2)
      (fun _ ↦ sq_nonneg _) (fun k ↦ (hM k).2.2.1) (K := 60) (by norm_num) (fun k ↦ ?_) M
    · exact ⟨h.1,h.2.1,h.2.2.1⟩
    · rw [hX₄]
      ring_nf
      exact le_rfl
  induction M with
  | zero => simp [poissonSwitchBridgeCenteredEnergyBlock]
  | succ M ih =>
    have he (f : C(unitInterval, ℝ)) : B (M+1) f = B M f+X M f := by
      unfold B X poissonSwitchBridgeCenteredEnergyBlock
      rw [Finset.sum_range_succ]
    obtain ⟨hB₄,hB₀,hB₂⟩ := hB M
    change (∫ f, (B (M+1) f)^4 ∂μ) = _
    simp_rw [he]
    rw [integral_four_add_of_indepFun_zero_mean (measurable_poissonSwitchBridgeCenteredEnergyBlock N M)
      (hX M) (indepFun_poissonSwitchBridgeCenteredEnergyBlock_next N M) hB₄ (hM M).1 hB₀ (hM M).2.1]
    change (∫ f, (poissonSwitchBridgeCenteredEnergyBlock N M f)^4 ∂μ)+
      6*(∫ f, (B M f)^2 ∂μ)*(∫ f, (X M f)^2 ∂μ)+(∫ f, (X M f)^4 ∂μ) = _
    have hX₂ : (∫ f, (X M f)^2 ∂μ) = 2*(v M)^2 := (hM M).2.2.1
    rw [ih,hB₂,hX₂,hX₄,Finset.sum_range_succ,Finset.sum_range_succ]
    unfold U v
    ring

theorem integral_fourth_poissonSwitchBridgeEnergy_centered_remainder (N : ℕ) :
    let μ := (poissonSwitchBrownianBridgePathLaw : Measure C(unitInterval, ℝ))
    let D (f : C(unitInterval, ℝ)) := unitIntervalPathEnergy f-poissonSwitchBridgeEnergyPartialSum N f-
      poissonSwitchBridgeEnergyOmittedMean N
    (∫ f, (D f)^4 ∂μ) =
      3*(poissonSwitchBridgeEnergyOmittedVariance N)^2+48*poissonSwitchBridgeSineVariancePowerTail 4 N := by
  intro μ D
  let B := poissonSwitchBridgeCenteredEnergyBlock N
  let b := poissonSwitchVarianceRate/6
  let E := unitIntervalPathEnergy
  have hb : 0 ≤ b := div_nonneg poissonSwitchVarianceRate_pos.le (by norm_num)
  have hI : Integrable (fun f ↦ (E f+b)^4) μ :=
    integrable_poissonSwitchBridgeEnergy_add_const_fourth b hb
  have hDom (M : ℕ) (f : C(unitInterval, ℝ)) : ‖(B M f)^4‖ ≤ (E f+b)^4 := by
    rw [norm_pow,Real.norm_eq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_poissonSwitchBridgeCenteredEnergyBlock_le N M f) _
  have hT : Tendsto (fun M ↦ ∫ f, (B M f)^4 ∂μ) atTop (𝓝 (∫ f, (D f)^4 ∂μ)) :=
    tendsto_integral_of_dominated_convergence _ (fun M ↦
      ((measurable_poissonSwitchBridgeCenteredEnergyBlock N M).pow_const 4).aestronglyMeasurable)
      hI (fun M ↦ ae_of_all _ (hDom M))
      (ae_of_all _ fun f ↦ (tendsto_poissonSwitchBridgeCenteredEnergyBlock N f).pow 4)
  have h₂ := (summable_poissonSwitchBridgeSineVariance_pow_tail (q:=2) (by decide) N).hasSum.tendsto_sum_nat.const_mul (2:ℝ)
  have h₄ := (summable_poissonSwitchBridgeSineVariance_pow_tail (q:=4) (by decide) N).hasSum.tendsto_sum_nat.const_mul (48:ℝ)
  rw [poissonSwitchBridgeEnergyOmittedVariance_eq_twice_second_powerTail]
  apply tendsto_nhds_unique hT
  exact (((h₂.pow 2).const_mul (3:ℝ)).add h₄).congr fun M ↦
    (integral_fourth_poissonSwitchBridgeCenteredEnergyBlock N M).symm

end NHBandPoisson.PlanarPoissonSample
