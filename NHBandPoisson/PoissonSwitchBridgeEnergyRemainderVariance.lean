module

public import NHBandPoisson.PoissonSwitchBridgeEnergyIndependentTail
public import NHBandPoisson.PoissonSwitchBridgeEnergySecondMoment
public import NHBandPoisson.GaussianFourthMoment
public import NHBandPoisson.ReciprocalFourthTail

/-! The variance of the omitted energy is the sum of the omitted
Gaussian square variances, and is bounded by a cubic inverse power. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory ProbabilityTheory
open scoped BigOperators Topology ProbabilityTheory

namespace NHBandPoisson.PlanarPoissonSample

theorem memLp_two_and_variance_poissonSwitchBridgeSineCoordinate_sq (k : ℕ) :
    let μ := (poissonSwitchBrownianBridgePathLaw : Measure C(unitInterval, ℝ))
    let X (f : C(unitInterval, ℝ)) := (unitIntervalSineCoordinate k f)^2
    MemLp X 2 μ ∧ variance X μ = 2 * poissonSwitchBridgeSineVariance k ^ 2 := by
  intro μ X
  let L := unitIntervalSineCoordinate k
  have hG : IsGaussian μ := isGaussian_poissonSwitchBrownianBridgePathLaw
  have hL : HasGaussianLaw (fun f ↦ L f) μ := (IsGaussian.hasGaussianLaw_id (μ := μ)).map_fun L
  have hM := integral_bridge_continuousLinearMap_zero L
  have hMean := (integrable_sq_and_integral_poissonSwitchBridgeSineCoordinate k).2
  have hV : variance (fun f ↦ L f) μ = poissonSwitchBridgeSineVariance k := by
    rw [variance_eq_integral hL.aemeasurable, hM]
    simpa only [sub_zero] using hMean
  have hI : MemLp X 2 μ := by
    refine (memLp_two_iff_integrable_sq (L.continuous.pow 2).aestronglyMeasurable).2 ?_
    change Integrable (fun f ↦ (L f ^ 2)^2) μ
    simpa only [← pow_mul, Nat.reduceMul] using integrable_four_of_hasGaussianLaw hL
  refine ⟨hI, ?_⟩
  rw [variance_eq_sub hI]
  change (∫ f, (L f ^ 2)^2 ∂μ) - (∫ f, L f ^ 2 ∂μ)^2 = _
  simp_rw [← pow_mul, show 2 * 2 = (4 : ℕ) by decide]
  rw [integral_four_of_hasGaussianLaw_mean_zero hL hM, hV, hMean]
  ring

def poissonSwitchBridgeEnergyOmittedVariance (N : ℕ) : ℝ :=
  2 * (poissonSwitchVarianceRate/Real.pi^2)^2 *
    ∑' k : ℕ, 1/(((N+k:ℕ):ℝ)+1)^4

theorem poissonSwitchBridgeEnergyOmittedVariance_nonneg (N : ℕ) :
    0 ≤ poissonSwitchBridgeEnergyOmittedVariance N := by
  unfold poissonSwitchBridgeEnergyOmittedVariance
  exact mul_nonneg (by positivity) (tsum_nonneg fun _ ↦ by positivity)

theorem poissonSwitchBridgeSineVariance_eq_div_sq (k : ℕ) :
    poissonSwitchBridgeSineVariance k =
      (poissonSwitchVarianceRate/Real.pi^2)/((k:ℝ)+1)^2 := by
  rw [poissonSwitchBridgeSineVariance, unitIntervalSineFrequency, mul_pow, div_mul_eq_div_div]
  ring

private theorem twice_squared_poissonSwitchBridgeSineVariance (N k : ℕ) :
    2*poissonSwitchBridgeSineVariance (N+k)^2 =
      (2*(poissonSwitchVarianceRate/Real.pi^2)^2) * (1/(((N+k:ℕ):ℝ)+1)^4) := by
  rw [poissonSwitchBridgeSineVariance_eq_div_sq]
  simp only [div_pow, ← pow_mul, Nat.reduceMul]
  ring

theorem summable_twice_squared_poissonSwitchBridgeSineVariance_tail (N : ℕ) :
    Summable (fun k : ℕ ↦ 2*poissonSwitchBridgeSineVariance (N+k)^2) := by
  simp_rw [twice_squared_poissonSwitchBridgeSineVariance]
  exact (summable_reciprocal_fourth_succ_tail N).mul_left _

theorem poissonSwitchBridgeEnergyOmittedVariance_eq_tsum (N : ℕ) :
    poissonSwitchBridgeEnergyOmittedVariance N =
      ∑' k : ℕ, 2*poissonSwitchBridgeSineVariance (N+k)^2 := by
  simp_rw [twice_squared_poissonSwitchBridgeSineVariance, tsum_mul_left, poissonSwitchBridgeEnergyOmittedVariance]

set_option maxHeartbeats 2000000 in
theorem memLp_two_and_variance_poissonSwitchBridgeEnergy_remainder (N : ℕ) :
    let μ := (poissonSwitchBrownianBridgePathLaw : Measure C(unitInterval, ℝ))
    let R (f : C(unitInterval, ℝ)) := unitIntervalPathEnergy f -
      poissonSwitchBridgeEnergyPartialSum N f
    MemLp R 2 μ ∧ variance R μ = poissonSwitchBridgeEnergyOmittedVariance N := by
  intro μ R
  let E := unitIntervalPathEnergy
  let P := poissonSwitchBridgeEnergyPartialSum
  let B (M : ℕ) (f : C(unitInterval, ℝ)) := P (N+M) f - P N f
  let X (k : ℕ) (f : C(unitInterval, ℝ)) := (unitIntervalSineCoordinate (N+k) f)^2
  have hB (M : ℕ) (f : C(unitInterval, ℝ)) : B M f = ∑ k ∈ Finset.range M, X k f := by
    unfold B P poissonSwitchBridgeEnergyPartialSum
    rw [Finset.sum_range_add, add_sub_cancel_left]
  have hB₀ (M : ℕ) (f : C(unitInterval, ℝ)) : 0 ≤ B M f := by
    rw [hB]
    exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hR₀ (f : C(unitInterval, ℝ)) : 0 ≤ R f :=
    sub_nonneg.mpr (poissonSwitchBridgeEnergyPartialSum_le N f)
  have hRle (f : C(unitInterval, ℝ)) : R f ≤ E f :=
    sub_le_self _ (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hBle (M : ℕ) (f : C(unitInterval, ℝ)) : B M f ≤ E f :=
    (sub_le_sub_right (poissonSwitchBridgeEnergyPartialSum_le (N+M) f) _).trans (hRle f)
  have hEI : Integrable E μ :=
    integrable_unitIntervalPathEnergy_and_integral_poissonSwitchBrownianBridgePathLaw.1
  have hEI₂ : Integrable (fun f ↦ (E f)^2) μ :=
    integrable_energy_sq_and_integral_poissonSwitchBrownianBridgePathLaw.1
  have hBm (M : ℕ) : Continuous (B M) :=
    (continuous_poissonSwitchBridgeEnergyPartialSum _).sub
      (continuous_poissonSwitchBridgeEnergyPartialSum _)
  have hRm : Continuous R := continuous_unitIntervalPathEnergy.sub
    (continuous_poissonSwitchBridgeEnergyPartialSum _)
  have hRp : MemLp R 2 μ := by
    refine (memLp_two_iff_integrable_sq hRm.aestronglyMeasurable).2
      (hEI₂.mono' (hRm.pow 2).aestronglyMeasurable ?_)
    exact ae_of_all _ fun f ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (hR₀ f) (hRle f) 2
  have hBp (M : ℕ) : MemLp (B M) 2 μ := by
    refine (memLp_two_iff_integrable_sq (hBm M).aestronglyMeasurable).2
      (hEI₂.mono' ((hBm M).pow 2).aestronglyMeasurable ?_)
    exact ae_of_all _ fun f ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (hB₀ M f) (hBle M f) 2
  have hT (f : C(unitInterval, ℝ)) : Tendsto (fun M ↦ B M f) atTop (𝓝 (R f)) := by
    have h := (((hasSum_unitIntervalSineCoordinate_sq f).tendsto_sum_nat).comp
      (tendsto_add_atTop_nat N)).sub_const (P N f)
    refine h.congr fun M ↦ ?_
    change P (M+N) f - P N f = P (N+M) f - P N f
    rw [Nat.add_comm M N]
  have hI₁ : Tendsto (fun M ↦ ∫ f, B M f ∂μ) atTop (𝓝 (∫ f, R f ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence E
      (fun M ↦ (hBm M).aestronglyMeasurable) hEI (fun M ↦ ?_) (ae_of_all _ hT)
    exact ae_of_all _ fun f ↦ by rw [Real.norm_of_nonneg (hB₀ M f)]; exact hBle M f
  have hI₂ : Tendsto (fun M ↦ ∫ f, (B M f)^2 ∂μ) atTop (𝓝 (∫ f, (R f)^2 ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun f ↦ (E f)^2)
      (fun M ↦ ((hBm M).pow 2).aestronglyMeasurable) hEI₂ (fun M ↦ ?_)
      (ae_of_all _ fun f ↦ (hT f).pow 2)
    exact ae_of_all _ fun f ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (hB₀ M f) (hBle M f) 2
  have hVar : Tendsto (fun M ↦ variance (B M) μ) atTop (𝓝 (variance R μ)) := by
    rw [variance_eq_sub hRp]
    simpa only [variance_eq_sub (hBp _), Pi.pow_apply] using hI₂.sub (hI₁.pow 2)
  have hInd : iIndepFun X μ := by
    have h := iIndepFun_poissonSwitchBrownianBridge_sineCoordinates.precomp
      (show Function.Injective (fun k : ℕ ↦ N+k) from fun _ _ h ↦ Nat.add_left_cancel h)
    exact h.comp (fun _ x ↦ x^2) (fun _ ↦ measurable_id.pow_const 2)
  have hFinite (M : ℕ) : variance (B M) μ =
      ∑ k ∈ Finset.range M, 2 * poissonSwitchBridgeSineVariance (N+k)^2 := by
    have he : B M = ∑ k ∈ Finset.range M, X k := by
      funext f
      simpa only [Finset.sum_apply] using hB M f
    rw [he, IndepFun.variance_sum
      (fun k _ ↦ (memLp_two_and_variance_poissonSwitchBridgeSineCoordinate_sq (N+k)).1)
      (fun _ _ _ _ h ↦ hInd.indepFun h)]
    exact Finset.sum_congr rfl fun k _ ↦
      (memLp_two_and_variance_poissonSwitchBridgeSineCoordinate_sq (N+k)).2
  refine ⟨hRp, tendsto_nhds_unique hVar ?_⟩
  have h := (summable_reciprocal_fourth_succ_tail N).hasSum.tendsto_sum_nat.const_mul
    (2*(poissonSwitchVarianceRate/Real.pi^2)^2)
  refine h.congr fun M ↦ ?_
  rw [hFinite]
  simp_rw [twice_squared_poissonSwitchBridgeSineVariance, ← Finset.mul_sum]

theorem memLp_two_and_variance_poissonSwitchBridgeEnergy_remainder_le {N : ℕ} (hN : 0 < N) :
    let μ := (poissonSwitchBrownianBridgePathLaw : Measure C(unitInterval, ℝ))
    let R (f : C(unitInterval, ℝ)) := unitIntervalPathEnergy f -
      poissonSwitchBridgeEnergyPartialSum N f
    MemLp R 2 μ ∧ variance R μ ≤
      2*(poissonSwitchVarianceRate/Real.pi^2)^2/(3*(N:ℝ)^3) := by
  intro μ R
  obtain ⟨hI,hVar⟩ := memLp_two_and_variance_poissonSwitchBridgeEnergy_remainder N
  refine ⟨hI, hVar.le.trans ?_⟩
  unfold poissonSwitchBridgeEnergyOmittedVariance
  exact (mul_le_mul_of_nonneg_left (tsum_reciprocal_fourth_succ_tail_le N hN) (by positivity)).trans_eq
    (by rw [← mul_div_assoc, mul_one])

theorem tendsto_cube_mul_poissonSwitchBridgeEnergyOmittedVariance :
    Tendsto (fun N : ℕ ↦ (N:ℝ)^3*poissonSwitchBridgeEnergyOmittedVariance N) atTop
      (𝓝 (2*(poissonSwitchVarianceRate/Real.pi^2)^2/3)) := by
  let a := 2*(poissonSwitchVarianceRate/Real.pi^2)^2
  have h := tendsto_cube_mul_tsum_reciprocal_fourth_succ_tail.const_mul a
  rw [mul_one_div] at h
  refine h.congr fun N ↦ ?_
  unfold poissonSwitchBridgeEnergyOmittedVariance a
  ring

end NHBandPoisson.PlanarPoissonSample
