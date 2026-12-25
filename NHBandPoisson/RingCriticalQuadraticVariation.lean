module

public import NHBandPoisson.DyadicBrownianQuadraticVariation
public import NHBandPoisson.CriticalRingMassPathLaw

/-! Absolute continuity transfers the deterministic dyadic quadratic
variation of the Gaussian bridge to critical eigenline profile limits. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators Topology

namespace NHBandPoisson

open PlanarPoissonSample

theorem unitDyadicQuadraticVariation_smul (m : ℕ) (a : ℝ) (f : C(unitInterval, ℝ)) :
    unitDyadicQuadraticVariation m (a • f) = a ^ 2 * unitDyadicQuadraticVariation m f := by
  have he (i : Fin (2 ^ m)) : unitDyadicPathIncrements m (a • f) i =
      a * unitDyadicPathIncrements m f i := by
    unfold unitDyadicPathIncrements
    simp only [ContinuousMap.smul_apply, smul_eq_mul, mul_sub]
  simp only [unitDyadicQuadraticVariation, he, mul_pow, Finset.mul_sum]

theorem ae_tendsto_quadraticRingBrownianBridge_dyadicQuadraticVariation {q : ℝ}
    (hq : 0 ≤ q) (hq' : q < 1) :
    ∀ᵐ f ∂(quadraticRingBrownianBridgePathLaw q hq hq' : Measure C(unitInterval, ℝ)),
      Tendsto (fun m ↦ unitDyadicQuadraticVariation m f) atTop (𝓝 (1 / (2 * (1 - q) / 3))) := by
  rw [quadraticRingBrownianBridgePathLaw_eq_scaled_switchBridge, ProbabilityMeasure.toMeasure_map]
  apply (ae_map_iff (continuous_id.const_smul (quadraticRingBridgeScale q)).measurable.aemeasurable
    (measurableSet_tendsto (𝓝 (1 / (2 * (1 - q) / 3)))
      (fun m ↦ (continuous_unitDyadicQuadraticVariation m).measurable))).mpr
  filter_upwards [ae_tendsto_poissonSwitchBrownianBridge_dyadicQuadraticVariation] with f hf
  change Tendsto (fun m ↦ unitDyadicQuadraticVariation m (quadraticRingBridgeScale q • f)) atTop _
  have h := hf.const_mul ((quadraticRingBridgeScale q) ^ 2)
  have hScale := sq_quadraticRingBridgeScale_mul_varianceRate hq'
  rw [hScale] at h
  simpa only [unitDyadicQuadraticVariation_smul] using h

theorem ae_tendsto_dyadicQuadraticVariation_of_absolutelyContinuous_bridge
    {q : ℝ} (hq : 0 ≤ q) (hq' : q < 1) {μ : Measure C(unitInterval, ℝ)}
    (hμ : μ ≪ (quadraticRingBrownianBridgePathLaw q hq hq' : Measure C(unitInterval, ℝ))) :
    ∀ᵐ f ∂μ, Tendsto (fun m ↦ unitDyadicQuadraticVariation m f) atTop
      (𝓝 (1 / (2 * (1 - q) / 3))) :=
  hμ.ae_le (ae_tendsto_quadraticRingBrownianBridge_dyadicQuadraticVariation hq hq')

def unitDyadicLogQuadraticVariation (m : ℕ) (f : C(unitInterval, ℝ)) : ℝ :=
  ∑ i : Fin (2 ^ m), (Real.log (f (unitDyadicGrid m i.succ)) -
    Real.log (f (unitDyadicGrid m i.castSucc))) ^ 2

theorem measurable_unitDyadicLogQuadraticVariation (m : ℕ) :
    Measurable (unitDyadicLogQuadraticVariation m) := by
  unfold unitDyadicLogQuadraticVariation
  apply Finset.measurable_sum
  intro i _
  have h₁ : Measurable (fun f : C(unitInterval, ℝ) ↦ Real.log (f (unitDyadicGrid m i.succ))) :=
    Real.measurable_log.comp (continuous_eval_const _).measurable
  have h₂ : Measurable (fun f : C(unitInterval, ℝ) ↦ Real.log (f (unitDyadicGrid m i.castSucc))) :=
    Real.measurable_log.comp (continuous_eval_const _).measurable
  exact (h₁.sub h₂).pow_const 2

theorem unitDyadicLogQuadraticVariation_normalizedExponentialPath
    (m : ℕ) (a : ℝ) (f : C(unitInterval, ℝ)) :
    unitDyadicLogQuadraticVariation m (unitIntervalNormalizedExponentialPath a f) =
      a ^ 2 * unitDyadicQuadraticVariation m f := by
  let M := unitIntervalPathMean (exponentialPath a f)
  have hM : 0 < M := unitIntervalPathMean_exponentialPath_pos a f
  have h (t : unitInterval) :
      Real.log (unitIntervalNormalizedExponentialPath a f t) = a * f t - Real.log M := by
    change Real.log (M⁻¹ * Real.exp (a * f t)) = _
    rw [Real.log_mul (inv_pos.mpr hM).ne' (Real.exp_pos _).ne',
      Real.log_inv, Real.log_exp]
    ring
  have he (i : Fin (2 ^ m)) :
      Real.log (unitIntervalNormalizedExponentialPath a f (unitDyadicGrid m i.succ)) -
        Real.log (unitIntervalNormalizedExponentialPath a f (unitDyadicGrid m i.castSucc)) =
        a * unitDyadicPathIncrements m f i := by
    rw [h, h]
    unfold unitDyadicPathIncrements
    ring
  simp only [unitDyadicLogQuadraticVariation, unitDyadicQuadraticVariation, he, mul_pow, Finset.mul_sum]

theorem ae_tendsto_logQuadraticVariation_of_absolutelyContinuous_normalizedBridge
    {q : ℝ} (hq : 0 ≤ q) (hq' : q < 1) (a : ℝ) {μ : Measure C(unitInterval, ℝ)}
    (hμ : μ ≪ ((quadraticRingBrownianBridgePathLaw q hq hq').map
      (unitIntervalNormalizedExponentialPath a) : Measure C(unitInterval, ℝ))) :
    ∀ᵐ f ∂μ, Tendsto (fun m ↦ unitDyadicLogQuadraticVariation m f) atTop
      (𝓝 (a ^ 2 * (1 / (2 * (1 - q) / 3)))) := by
  apply hμ.ae_le
  rw [ProbabilityMeasure.toMeasure_map]
  apply (ae_map_iff (continuous_unitIntervalNormalizedExponentialPath a).measurable.aemeasurable
    (measurableSet_tendsto (𝓝 (a ^ 2 * (1 / (2 * (1 - q) / 3))))
      (fun m ↦ measurable_unitDyadicLogQuadraticVariation m))).mpr
  filter_upwards [ae_tendsto_quadraticRingBrownianBridge_dyadicQuadraticVariation hq hq'] with f hf
  simpa only [unitDyadicLogQuadraticVariation_normalizedExponentialPath] using hf.const_mul (a ^ 2)

theorem mutuallySingular_massPathLimits_of_distinct_lengthWidthRatios
    {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) (hrs : r ≠ s)
    {μ ν : Measure C(unitInterval, ℝ)}
    (hμ : μ ≪ ((quadraticRingBrownianBridgePathLaw 0 le_rfl zero_lt_one).map
      (unitIntervalNormalizedExponentialPath (Real.sqrt r)) : Measure C(unitInterval, ℝ)))
    (hν : ν ≪ ((quadraticRingBrownianBridgePathLaw 0 le_rfl zero_lt_one).map
      (unitIntervalNormalizedExponentialPath (Real.sqrt s)) : Measure C(unitInterval, ℝ))) :
    μ ⟂ₘ ν := by
  let A := {f : C(unitInterval, ℝ) |
    Tendsto (fun m ↦ unitDyadicLogQuadraticVariation m f) atTop (𝓝 (s * (3 / 2)))}
  have hA : MeasurableSet A := measurableSet_tendsto _ measurable_unitDyadicLogQuadraticVariation
  have hνQ : ∀ᵐ f ∂ν, f ∈ A := by
    have h := ae_tendsto_logQuadraticVariation_of_absolutelyContinuous_normalizedBridge
      le_rfl zero_lt_one (Real.sqrt s) hν
    simpa only [A, mem_ofPred_eq, Real.sq_sqrt hs, sub_zero, mul_one, div_div_eq_mul_div, one_mul] using h
  have hμQ : ∀ᵐ f ∂μ, Tendsto (fun m ↦ unitDyadicLogQuadraticVariation m f) atTop (𝓝 (r * (3 / 2))) := by
    have h := ae_tendsto_logQuadraticVariation_of_absolutelyContinuous_normalizedBridge
      le_rfl zero_lt_one (Real.sqrt r) hμ
    simpa only [Real.sq_sqrt hr, sub_zero, mul_one, div_div_eq_mul_div, one_mul] using h
  have hμA : ∀ᵐ f ∂μ, f ∉ A := hμQ.mono fun _ hf hfA ↦
    hrs (mul_right_cancel₀ (by norm_num : (3 / 2 : ℝ) ≠ 0) (tendsto_nhds_unique hf hfA))
  exact ⟨A, hA, by simpa only [not_not, ofPred_mem_eq] using ae_iff.mp hμA, ae_iff.mp hνQ⟩

end NHBandPoisson
