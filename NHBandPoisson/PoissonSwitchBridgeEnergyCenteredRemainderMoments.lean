module

public import NHBandPoisson.PoissonSwitchBridgeEnergyCenteredSineMoments
public import NHBandPoisson.PoissonSwitchBridgeEnergyCenteredBlocks
public import NHBandPoisson.PoissonSwitchBridgeEnergyExponentialMoment

/-! Centered square blocks have fourth moments controlled by the
square of their variance, uniformly in the number of modes. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory ProbabilityTheory
open scoped BigOperators Topology ENNReal

namespace NHBandPoisson.PlanarPoissonSample

def poissonSwitchBridgeEnergyRemainderFourthMomentBound : ℝ :=
  max 12 standardGaussianCenteredSquareFourthMoment

theorem integrable_poissonSwitchBridgeEnergy_add_const_fourth (b : ℝ) (hb : 0 ≤ b) :
    Integrable (fun f ↦ (unitIntervalPathEnergy f+b)^4)
      (poissonSwitchBrownianBridgePathLaw : Measure C(unitInterval, ℝ)) := by
  let θ := poissonSwitchBridgeEnergyCriticalExponent/2
  have hθ : 0 < θ := half_pos poissonSwitchBridgeEnergyCriticalExponent_pos
  have hθ' : θ < poissonSwitchBridgeEnergyCriticalExponent :=
    half_lt_self poissonSwitchBridgeEnergyCriticalExponent_pos
  have hI := (integrable_exp_mul_poissonSwitchBrownianBridgeEnergy_iff θ).mpr hθ'
  refine (hI.const_mul (24/θ^4*Real.exp (θ*b))).mono'
    ((continuous_unitIntervalPathEnergy.add_const b).pow 4).aestronglyMeasurable (ae_of_all _ fun f ↦ ?_)
  let x := unitIntervalPathEnergy f
  have hx : 0 ≤ x := integral_nonneg fun _ ↦ sq_nonneg _
  have h := Real.pow_div_factorial_le_exp (θ*(x+b)) (show 0 ≤ θ*(x+b) by positivity) 4
  rw [mul_pow] at h
  norm_num at h
  rw [Real.norm_of_nonneg (by positivity : 0 ≤ (x+b)^4)]
  change (x+b)^4 ≤ (24/θ^4*Real.exp (θ*b))*Real.exp (θ*x)
  have he : (24/θ^4*Real.exp (θ*b))*Real.exp (θ*x) = Real.exp (θ*(x+b))*(24/θ^4) := by
    rw [mul_add, Real.exp_add]
    ring
  rw [he, ← mul_div_assoc]
  apply (le_div_iff₀ (pow_pos hθ 4)).2
  nlinarith

set_option maxHeartbeats 2500000 in
theorem integrable_and_integral_fourth_poissonSwitchBridgeEnergy_centered_remainder_le (N : ℕ) :
    let μ := (poissonSwitchBrownianBridgePathLaw : Measure C(unitInterval, ℝ))
    let D (f : C(unitInterval, ℝ)) := unitIntervalPathEnergy f - poissonSwitchBridgeEnergyPartialSum N f -
      poissonSwitchBridgeEnergyOmittedMean N
    Integrable (fun f ↦ (D f)^4) μ ∧
      (∫ f, (D f)^4 ∂μ) ≤ poissonSwitchBridgeEnergyRemainderFourthMomentBound *
        (poissonSwitchBridgeEnergyOmittedVariance N)^2 := by
  intro μ D
  let v := poissonSwitchBridgeSineVariance
  let X (k : ℕ) (f : C(unitInterval, ℝ)) := (unitIntervalSineCoordinate (N+k) f)^2-v (N+k)
  let B := poissonSwitchBridgeCenteredEnergyBlock N
  let E := unitIntervalPathEnergy
  let b := poissonSwitchVarianceRate/6
  let K := poissonSwitchBridgeEnergyRemainderFourthMomentBound
  let U := poissonSwitchBridgeEnergyOmittedVariance N
  have hb : 0 ≤ b := div_nonneg poissonSwitchVarianceRate_pos.le (by norm_num)
  have hK : 12 ≤ K := le_max_left _ _
  have hK₀ : 0 ≤ K := (by norm_num : (0:ℝ) ≤ 12).trans hK
  have hX (k : ℕ) : Measurable (X k) :=
    ((unitIntervalSineCoordinate (N+k)).continuous.measurable.pow_const 2).sub_const _
  have hInd : iIndepFun X μ := by
    have h := iIndepFun_poissonSwitchBrownianBridge_sineCoordinates.precomp
      (show Function.Injective (fun k : ℕ ↦ N+k) from fun _ _ h ↦ Nat.add_left_cancel h)
    exact h.comp (fun k x ↦ x^2-v (N+k)) (fun k ↦ (measurable_id.pow_const 2).sub_const _)
  have hM (k : ℕ) := memLp_four_and_centered_sine_moments (N+k)
  have hBound (M : ℕ) : (∫ f, (B M f)^4 ∂μ) ≤ K*U^2 := by
    have h := memLp_four_and_moments_sum_centered_independent hInd hX
      (fun k ↦ (hM k).1) (fun k ↦ (hM k).2.1) (v := fun k ↦ (v (N+k))^2)
      (fun _ ↦ sq_nonneg _) (fun k ↦ (hM k).2.2.1) hK (fun k ↦ ?_) M
    · refine h.2.2.2.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) ?_ 2) hK₀)
      have hs := (summable_twice_squared_poissonSwitchBridgeSineVariance_tail N).sum_le_tsum
        (Finset.range M) (fun _ _ ↦ by positivity)
      rw [← poissonSwitchBridgeEnergyOmittedVariance_eq_tsum, ← Finset.mul_sum] at hs
      have hs₀ : 0 ≤ ∑ k ∈ Finset.range M, (v (N+k))^2 :=
        Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      change 2*(∑ k ∈ Finset.range M, (v (N+k))^2) ≤ U at hs
      linarith
    · rw [(hM k).2.2.2]
      simp only [← pow_mul, Nat.reduceMul]
      exact mul_le_mul_of_nonneg_right (le_max_right (12:ℝ) _) (by positivity)
  have hBdom (M : ℕ) (f : C(unitInterval, ℝ)) : |B M f| ≤ E f+b :=
    abs_poissonSwitchBridgeCenteredEnergyBlock_le N M f
  have hBT (f : C(unitInterval, ℝ)) : Tendsto (fun M ↦ B M f) atTop (𝓝 (D f)) :=
    tendsto_poissonSwitchBridgeCenteredEnergyBlock N f
  have hBm (M : ℕ) : Measurable (B M) := measurable_poissonSwitchBridgeCenteredEnergyBlock N M
  have hD : Continuous D := (continuous_unitIntervalPathEnergy.sub
    (continuous_poissonSwitchBridgeEnergyPartialSum N)).sub continuous_const
  have hEnv := integrable_poissonSwitchBridgeEnergy_add_const_fourth b hb
  have hDb (f : C(unitInterval, ℝ)) : |D f| ≤ E f+b :=
    le_of_tendsto ((hBT f).abs) (Eventually.of_forall fun M ↦ hBdom M f)
  have hDom (x : C(unitInterval, ℝ) → ℝ) (h : ∀ p, |x p| ≤ E p+b) :
      ∀ᵐ p ∂μ, ‖(x p)^4‖ ≤ (E p+b)^4 := by
    apply ae_of_all
    intro p
    rw [norm_pow, Real.norm_eq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (h p) _
  have hI : Integrable (fun f ↦ (D f)^4) μ :=
    hEnv.mono' (hD.pow 4).aestronglyMeasurable (hDom D hDb)
  have hT : Tendsto (fun M ↦ ∫ f, (B M f)^4 ∂μ) atTop (𝓝 (∫ f, (D f)^4 ∂μ)) :=
    tendsto_integral_of_dominated_convergence (fun f ↦ (E f+b)^4)
      (fun M ↦ ((hBm M).pow_const 4).aestronglyMeasurable) hEnv
      (fun M ↦ hDom (B M) (hBdom M)) (ae_of_all _ fun f ↦ (hBT f).pow 4)
  exact ⟨hI, le_of_tendsto hT (Eventually.of_forall hBound)⟩

end NHBandPoisson.PlanarPoissonSample
