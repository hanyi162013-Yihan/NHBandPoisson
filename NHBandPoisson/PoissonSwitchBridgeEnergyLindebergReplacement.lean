module

public import NHBandPoisson.PoissonSwitchBridgeEnergyCenteredBlocks
public import NHBandPoisson.ConvolutionTestReplacement

/-! Replace centered omitted squares one at a time, keeping the
unprocessed variance in an independent Gaussian remainder. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped Topology MeasureTheory BigOperators

namespace NHBandPoisson.PlanarPoissonSample

set_option maxHeartbeats 2800000 in
theorem abs_integral_centered_remainder_sub_gaussian_le_of_mode_replacement
    (N : ℕ) {F : ℝ → ℝ} (hF : Continuous F) (hB : ∀ x, ‖F x‖ ≤ 1)
    {e : ℕ → ℝ} (hE : Summable e) (he : ∀ k, 0 ≤ e k) :
    let μ := (poissonSwitchBrownianBridgePathLaw : Measure C(unitInterval, ℝ))
    let D (f : C(unitInterval, ℝ)) := unitIntervalPathEnergy f-poissonSwitchBridgeEnergyPartialSum N f-
      poissonSwitchBridgeEnergyOmittedMean N
    let G := gaussianReal 0 (poissonSwitchBridgeEnergyOmittedVariance N).toNNReal
    (∀ (k : ℕ) (s : ℝ),
      |(∫ f, F (s+poissonSwitchBridgeCenteredSineSquare (N+k) f) ∂μ) -
        (∫ y, F (s+y) ∂gaussianReal 0 (2*poissonSwitchBridgeSineVariance (N+k)^2).toNNReal)| ≤ e k) →
    |(∫ f, F (D f) ∂μ) - (∫ y, F y ∂G)| ≤ ∑' k, e k := by
  intro μ D G hMode'
  let X (M : ℕ) := poissonSwitchBridgeCenteredEnergyBlock N M
  let U (M : ℕ) := μ.map (X M)
  let P (M : ℕ) := μ.map (poissonSwitchBridgeCenteredSineSquare (N+M))
  let C (M : ℕ) := gaussianReal 0 (poissonSwitchBridgeEnergyOmittedVariance (N+M)).toNNReal
  let H (M : ℕ) := gaussianReal 0 (2*poissonSwitchBridgeSineVariance (N+M)^2).toNNReal
  let B (M : ℕ) := U M ∗ C (M+1)
  let S (M : ℕ) := ∫ x, F x ∂(U M ∗ C M)
  let ν := gaussianReal 0 1
  let σ (M : ℕ) := Real.sqrt (poissonSwitchBridgeEnergyOmittedVariance (N+M))
  let Z (M : ℕ) (x : ℝ) := σ M*x
  have hX (M : ℕ) : Measurable (X M) := measurable_poissonSwitchBridgeCenteredEnergyBlock N M
  have hD₁ (M : ℕ) : Measurable (poissonSwitchBridgeCenteredSineSquare (N+M)) :=
    measurable_poissonSwitchBridgeCenteredSineSquare (N+M)
  have hUprob (M : ℕ) : IsProbabilityMeasure (U M) :=
    ⟨by unfold U; rw [Measure.map_apply (hX M) MeasurableSet.univ,preimage_univ,measure_univ]⟩
  have hPprob (M : ℕ) : IsProbabilityMeasure (P M) :=
    ⟨by unfold P; rw [Measure.map_apply (hD₁ M) MeasurableSet.univ,preimage_univ,measure_univ]⟩
  have hCprob (M : ℕ) : IsProbabilityMeasure (C M) := by unfold C; infer_instance
  have hHprob (M : ℕ) : IsProbabilityMeasure (H M) := by unfold H; infer_instance
  have hZ (M : ℕ) : Measurable (Z M) := measurable_id.const_mul _
  have hU (M : ℕ) : U (M+1) = U M ∗ P M := by
    have he : X (M+1) = X M + poissonSwitchBridgeCenteredSineSquare (N+M) := by
      funext f
      unfold X poissonSwitchBridgeCenteredEnergyBlock
      rw [Finset.sum_range_succ]
      rfl
    unfold U P
    rw [he]
    exact (indepFun_poissonSwitchBridgeCenteredEnergyBlock_next N M).map_add_eq_map_conv_map₀
      (hX M).aemeasurable (hD₁ M).aemeasurable
  have hC (M : ℕ) : C M = H M ∗ C (M+1) := by
    unfold C H
    rw [gaussianReal_conv_gaussianReal, zero_add]
    congr 1
    apply NNReal.eq
    rw [NNReal.coe_add, Real.coe_toNNReal _ (poissonSwitchBridgeEnergyOmittedVariance_nonneg _),
      Real.coe_toNNReal _ (by positivity), Real.coe_toNNReal _ (poissonSwitchBridgeEnergyOmittedVariance_nonneg _)]
    rw [poissonSwitchBridgeEnergyOmittedVariance_eq_mode_add_succ (N+M), Nat.add_assoc]
  have hStep (M : ℕ) : |S (M+1)-S M| ≤ e M := by
    letI := hUprob M
    letI := hPprob M
    letI := hCprob (M+1)
    letI := hHprob M
    have hBprob : IsProbabilityMeasure (B M) := by
      unfold B
      exact ⟨by rw [Measure.conv, Measure.map_apply (show Measurable (fun x : ℝ × ℝ ↦ x.1+x.2) from measurable_fst.add measurable_snd)
        MeasurableSet.univ, preimage_univ, measure_univ]⟩
    have hp : U (M+1) ∗ C (M+1) = B M ∗ P M := by
      rw [hU, Measure.conv_assoc, Measure.conv_comm (P M) (C (M+1)), ← Measure.conv_assoc]
    have hq : U M ∗ C M = B M ∗ H M := by
      rw [hC, Measure.conv_comm (H M) (C (M+1)), ← Measure.conv_assoc]
    unfold S
    rw [hp,hq]
    refine abs_integral_conv_sub_le_of_shifted_tests (B M) (P M) (H M) hF.measurable hB fun s ↦ ?_
    have hm : Measurable (fun x ↦ F (s+x)) := hF.measurable.comp (measurable_id.const_add _)
    unfold P H
    rw [integral_map (hD₁ M).aemeasurable hm.aestronglyMeasurable]
    exact hMode' M s
  have hS (M : ℕ) : S M = ∫ p, F (X M p.1+Z M p.2) ∂μ.prod ν := by
    have hMap : ν.map (Z M) = C M :=
      gaussianReal_map_sqrt_mul_standard (poissonSwitchBridgeEnergyOmittedVariance_nonneg (N+M))
    unfold S U
    rw [← hMap]
    exact integral_conv_map_map μ ν (hX M) (hZ M) hF.measurable
  have hσ : Tendsto σ atTop (𝓝 0) := by
    have h := (tendsto_poissonSwitchBridgeEnergyOmittedVariance.comp (tendsto_add_atTop_nat N)).sqrt
    rw [Real.sqrt_zero] at h
    exact h.congr fun M ↦ by simp only [Function.comp_apply,σ,Nat.add_comm]
  have hT : Tendsto S atTop (𝓝 (∫ f, F (D f) ∂μ)) := by
    have hT' :
        Tendsto (fun M ↦ ∫ p : C(unitInterval, ℝ) × ℝ, F (X M p.1+Z M p.2) ∂μ.prod ν)
          atTop (𝓝 (∫ p : C(unitInterval, ℝ) × ℝ, F (D p.1) ∂μ.prod ν)) := by
      refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1:ℝ))
        (fun M ↦ (hF.measurable.comp (((hX M).comp measurable_fst).add ((hZ M).comp measurable_snd))).aestronglyMeasurable)
        (integrable_const _) (fun M ↦ ae_of_all _ fun p ↦ hB _) (ae_of_all _ fun p ↦ ?_)
      have h := (tendsto_poissonSwitchBridgeCenteredEnergyBlock N p.1).add (hσ.mul_const p.2)
      rw [zero_mul,add_zero] at h
      exact (hF.tendsto _).comp h
    rw [integral_fun_fst (μ := μ) (ν := ν) (fun f ↦ F (D f)),probReal_univ,one_smul] at hT'
    exact hT'.congr fun M ↦ (hS M).symm
  have h0 : S 0 = ∫ y, F y ∂G := by
    have hDirac : U 0 = Measure.dirac 0 := by
      unfold U X poissonSwitchBridgeCenteredEnergyBlock
      simp only [Finset.range_zero,Finset.sum_empty,Measure.map_const,measure_univ,one_smul]
    unfold S
    rw [hDirac, Measure.dirac_zero_conv]
    simp [C,G]
  have hh := abs_sub_limit_le_tsum_step_bounds hT hE he hStep
  rwa [h0] at hh

end NHBandPoisson.PlanarPoissonSample
