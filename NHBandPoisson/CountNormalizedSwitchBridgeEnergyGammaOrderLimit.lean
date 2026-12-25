module

public import NHBandPoisson.PoissonSwitchBridgeEnergyGammaQuadratureGeometric
public import NHBandPoisson.PoissonSwitchBridgeEnergyGammaQuadratureLaplaceLimit
public import NHBandPoisson.CountNormalizedSwitchBridgeEnergyTwoGammaExactTail
public import NHBandPoisson.NonnegativeLaplaceTailConvergence
public import NHBandPoisson.NonnegativeTailTransportConvergence
public import NHBandPoisson.PoissonCountNormalizedSwitchBridgeEnergyMean
public import NHBandPoisson.UniformRealDistributionConvergence

/-! With any fixed number of retained sine modes, increasing the gamma
order gives uniform threshold convergence and Wasserstein-1 convergence. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped Topology ENNReal

namespace NHBandPoisson.PlanarPoissonSample

theorem integrable_id_and_mean_poissonCountNormalizedSwitchBridgeEnergyGammaQuadratureLaw
    (N : ℕ) {d : ℕ} (hd : 0 < d) :
    let Q := (poissonCountNormalizedSwitchBridgeEnergyGammaQuadratureLaw N hd : Measure ℝ)
    Integrable id Q ∧ (∫ x, x ∂Q) = poissonSwitchVarianceRate/(6*(4/Real.pi)) := by
  let R := poissonSwitchBridgeEnergyGammaQuadratureRemainderLaw N hd
  let S := (poissonSwitchBridgeEnergyRawLawWithRemainder N R : Measure ℝ)
  let μ := (poissonSwitchBrownianBridgePathLaw : Measure C(unitInterval, ℝ))
  let c := (4/Real.pi)⁻¹
  let G (x : ℝ) := c*x
  have hG : Measurable G := measurable_id.const_mul c
  have hPartial :
      (∫ t, t ∂(poissonSwitchBridgeEnergyPartialRawLaw N : Measure ℝ)) =
        ∑ k ∈ Finset.range N, poissonSwitchBridgeSineVariance k := by
    change (∫ t, id t ∂μ.map (poissonSwitchBridgeEnergyPartialSum N)) = _
    rw [integral_map (continuous_poissonSwitchBridgeEnergyPartialSum N).measurable.aemeasurable
      measurable_id.aestronglyMeasurable]
    exact (integrable_and_integral_poissonSwitchBridgeEnergyPartialSum N).2
  obtain ⟨hIR,hMR⟩ := integrable_id_and_mean_poissonSwitchBridgeEnergyGammaQuadratureRemainderLaw N hd
  obtain ⟨hIS,hMS⟩ := integrable_id_and_mean_independentRealSumWithShiftLaw 0
    (integrable_id_poissonSwitchBridgeEnergyPartialRawLaw N) hIR
  change Integrable id S at hIS
  change (∫ t, t ∂S) =
    0+(∫ t, t ∂(poissonSwitchBridgeEnergyPartialRawLaw N : Measure ℝ))+(∫ t, t ∂(R : Measure ℝ)) at hMS
  rw [zero_add,hPartial,hMR,poissonSwitchBridgeEnergyOmittedMean,add_sub_cancel] at hMS
  change Integrable id (poissonCountNormalizedSwitchBridgeEnergyWithRemainderLaw N R : Measure ℝ) ∧
    (∫ x, x ∂(poissonCountNormalizedSwitchBridgeEnergyWithRemainderLaw N R : Measure ℝ)) = _
  rw [toMeasure_poissonCountNormalizedSwitchBridgeEnergyWithRemainderLaw_eq_map_raw N R]
  change Integrable id (S.map G) ∧ (∫ x, id x ∂S.map G) = _
  refine ⟨(integrable_map_measure measurable_id.aestronglyMeasurable hG.aemeasurable).mpr (hIS.const_mul c),?_⟩
  rw [integral_map hG.aemeasurable measurable_id.aestronglyMeasurable]
  change (∫ x, c*x ∂S) = _
  rw [integral_const_mul,hMS]
  unfold c
  ring

theorem tendsto_measureReal_Ioi_poissonCountNormalizedSwitchBridgeEnergyGammaQuadrature_in_order
    (N : ℕ) (t : ℝ) :
    Tendsto (fun d : ℕ ↦
      (poissonCountNormalizedSwitchBridgeEnergyGammaQuadratureLaw N (Nat.succ_pos d) : Measure ℝ).real (Ioi t))
      atTop (𝓝 ((poissonCountNormalizedSwitchBridgeEnergyLimitLaw : Measure ℝ).real (Ioi t))) := by
  apply tendsto_measureReal_Ioi_of_nonnegative_laplace
    ae_poissonCountNormalizedSwitchBridgeEnergyLimitLaw_nonneg
    (fun d ↦ ae_poissonCountNormalizedSwitchBridgeEnergyGammaQuadratureLaw_nonneg N (Nat.succ_pos d))
    _ (measure_poissonCountNormalizedSwitchBridgeEnergyLimitLaw_singleton t)
  intro k
  have hk : 0 ≤ (k:ℝ) := Nat.cast_nonneg k
  simp_rw [integral_exp_neg_mul_poissonCountNormalizedSwitchBridgeEnergyGammaQuadratureLaw _ _ hk,
    integral_exp_neg_mul_poissonCountNormalizedSwitchBridgeEnergyLimitLaw hk]
  exact tendsto_poissonSwitchBridgeEnergyGammaQuadratureLaplace_in_order N (by positivity)

theorem tendstoUniformly_poissonCountNormalizedSwitchBridgeEnergyGammaQuadrature_tails_in_order
    (N : ℕ) :
    TendstoUniformly (fun (d : ℕ) t ↦
      (poissonCountNormalizedSwitchBridgeEnergyGammaQuadratureLaw N (Nat.succ_pos d) : Measure ℝ).real (Ioi t))
      (fun t ↦ (poissonCountNormalizedSwitchBridgeEnergyLimitLaw : Measure ℝ).real (Ioi t)) atTop :=
  tendstoUniformly_measureReal_Ioi_of_pointwise_of_singletons_null
    (tendsto_measureReal_Ioi_poissonCountNormalizedSwitchBridgeEnergyGammaQuadrature_in_order N)
    measure_poissonCountNormalizedSwitchBridgeEnergyLimitLaw_singleton

theorem tendsto_realWassersteinOne_poissonCountNormalizedSwitchBridgeEnergyGammaQuadrature_in_order
    (N : ℕ) :
    Tendsto (fun d : ℕ ↦ realWassersteinOne poissonCountNormalizedSwitchBridgeEnergyLimitLaw
      (poissonCountNormalizedSwitchBridgeEnergyGammaQuadratureLaw N (Nat.succ_pos d))) atTop (𝓝 0) := by
  let P := poissonCountNormalizedSwitchBridgeEnergyLimitLaw
  let Q (d : ℕ) := poissonCountNormalizedSwitchBridgeEnergyGammaQuadratureLaw N (Nat.succ_pos d)
  have hP := integrable_id_and_integral_poissonCountNormalizedSwitchBridgeEnergyLimitLaw
  have hQ (d : ℕ) := integrable_id_and_mean_poissonCountNormalizedSwitchBridgeEnergyGammaQuadratureLaw N (Nat.succ_pos d)
  apply tendsto_realWassersteinOne_of_nonnegative_tails_and_means P Q
    ae_poissonCountNormalizedSwitchBridgeEnergyLimitLaw_nonneg
    (fun d ↦ ae_poissonCountNormalizedSwitchBridgeEnergyGammaQuadratureLaw_nonneg N (Nat.succ_pos d))
    hP.1 (fun d ↦ (hQ d).1)
    (tendsto_measureReal_Ioi_poissonCountNormalizedSwitchBridgeEnergyGammaQuadrature_in_order N)
  change Tendsto (fun d ↦ ∫ x, x ∂(Q d : Measure ℝ)) atTop (𝓝 (∫ x, x ∂(P : Measure ℝ)))
  have hMP : (∫ x, x ∂(P : Measure ℝ)) = _ := hP.2
  have hMQ (d : ℕ) : (∫ x, x ∂(Q d : Measure ℝ)) = _ := (hQ d).2
  simp_rw [hMP,hMQ]
  exact tendsto_const_nhds

end NHBandPoisson.PlanarPoissonSample
