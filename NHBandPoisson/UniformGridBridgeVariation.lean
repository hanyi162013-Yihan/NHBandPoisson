module

public import NHBandPoisson.UniformGridBrownianVariation
public import NHBandPoisson.DyadicBridgeWeightedQuadraticVariation

/-! The linear bridge drift contributes a vanishing error to the
weighted variation along a sparse sequence of regular grids. -/

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace NHBandPoisson

open PlanarPoissonSample

theorem tendsto_weightedUniformGridVariation_bridge_sub_zero
    (N : ℕ → ℕ) (hN : ∀ m, 0 < N m) (hLen : Tendsto N atTop atTop)
    (g f : C(unitInterval, ℝ)) {v : ℝ}
    (hQ : Tendsto (fun m ↦ unitUniformGridVariation (N m) f) atTop (𝓝 v)) :
    Tendsto (fun m ↦ unitUniformGridWeightedVariation (N m) g (unitIntervalBridge f) -
      unitUniformGridWeightedVariation (N m) g f) atTop (𝓝 0) := by
  let r (m : ℕ) := ((N m:ℕ):ℝ)⁻¹
  have hR : Tendsto r atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hLen)
  have hP := hQ.mul hR
  rw [mul_zero] at hP
  have hS := (Real.continuous_sqrt.tendsto 0).comp hP
  rw [Real.sqrt_zero] at hS
  have h := ((hS.const_mul (2*|f 1|)).add (hR.const_mul ((f 1)^2))).const_mul ‖g‖
  simp only [mul_zero,add_zero] at h
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero (fun _ ↦ dist_nonneg) (fun m ↦ ?_) h
  rw [Real.dist_eq,sub_zero]
  simpa only [Function.comp_apply,r,div_eq_mul_inv,unitUniformGridWeightedVariation,
    unitUniformGridVariation,unitUniformGridIncrements] using
    abs_weightedGridQuadraticVariation_bridge_sub_le (hN m) (unitUniformGrid (N m))
      (unitUniformGrid_adjacent_sub (N m)) g f

theorem ae_tendsto_poissonSwitchBrownianBridge_weightedUniformGridVariation
    (N : ℕ → ℕ) (hN : ∀ m, 2^m ≤ N m) (g : C(unitInterval, ℝ)) :
    ∀ᵐ f ∂(poissonSwitchBrownianBridgePathLaw : Measure C(unitInterval, ℝ)),
      Tendsto (fun m ↦ unitUniformGridWeightedVariation (N m) g f) atTop
        (𝓝 (poissonSwitchVarianceRate*unitIntervalPathMean g)) := by
  unfold poissonSwitchBrownianBridgePathLaw
  rw [ProbabilityMeasure.toMeasure_map]
  apply (ae_map_iff continuous_unitIntervalBridge.measurable.aemeasurable
    (measurableSet_tendsto _ (fun m ↦ (continuous_unitUniformGridWeightedVariation (N m) g).measurable))).mpr
  have hN₀ : ∀ m, 0 < N m := fun m ↦ (pow_pos (by decide : 0 < (2:ℕ)) m).trans_le (hN m)
  have hLen : Tendsto N atTop atTop :=
    tendsto_atTop_mono hN (tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (2:ℕ)))
  filter_upwards [ae_tendsto_poissonSwitchBrownian_all_weightedUniformGridVariation N hN] with f hf
  have hQ : Tendsto (fun m ↦ unitUniformGridVariation (N m) f) atTop (𝓝 poissonSwitchVarianceRate) := by
    simpa only [unitUniformGridVariation_eq_weighted_one,unitIntervalPathMean_one,mul_one] using hf 1
  have h := (tendsto_weightedUniformGridVariation_bridge_sub_zero N hN₀ hLen g f hQ).add (hf g)
  simpa only [sub_add_cancel,zero_add] using h

theorem unitUniformGridWeightedVariation_smul (N : ℕ) (a : ℝ) (g f : C(unitInterval, ℝ)) :
    unitUniformGridWeightedVariation N g (a • f) = a^2*unitUniformGridWeightedVariation N g f := by
  unfold unitUniformGridWeightedVariation
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [unitUniformGridIncrements,ContinuousMap.smul_apply,smul_eq_mul,← mul_sub,mul_pow]
  ring

theorem ae_tendsto_quadraticRingBridge_weightedUniformGridVariation {q : ℝ}
    (hq : 0 ≤ q) (hq' : q < 1) (N : ℕ → ℕ) (hN : ∀ m, 2^m ≤ N m) (g : C(unitInterval, ℝ)) :
    ∀ᵐ f ∂(quadraticRingBrownianBridgePathLaw q hq hq' : Measure C(unitInterval, ℝ)),
      Tendsto (fun m ↦ unitUniformGridWeightedVariation (N m) g f) atTop
        (𝓝 ((1/(2*(1-q)/3))*unitIntervalPathMean g)) := by
  rw [quadraticRingBrownianBridgePathLaw_eq_scaled_switchBridge,ProbabilityMeasure.toMeasure_map]
  apply (ae_map_iff (continuous_id.const_smul (quadraticRingBridgeScale q)).measurable.aemeasurable
    (measurableSet_tendsto _ (fun m ↦ (continuous_unitUniformGridWeightedVariation (N m) g).measurable))).mpr
  filter_upwards [ae_tendsto_poissonSwitchBrownianBridge_weightedUniformGridVariation N hN g] with f hf
  change Tendsto (fun m ↦ unitUniformGridWeightedVariation (N m) g (quadraticRingBridgeScale q • f)) atTop _
  simp only [unitUniformGridWeightedVariation_smul]
  have h := hf.const_mul ((quadraticRingBridgeScale q)^2)
  rw [← mul_assoc,sq_quadraticRingBridgeScale_mul_varianceRate hq'] at h
  exact h

theorem ae_tendsto_quadraticRingBridge_all_weightedUniformGridVariation {q : ℝ}
    (hq : 0 ≤ q) (hq' : q < 1) (N : ℕ → ℕ) (hN : ∀ m, 2^m ≤ N m) :
    ∀ᵐ f ∂(quadraticRingBrownianBridgePathLaw q hq hq' : Measure C(unitInterval, ℝ)), ∀ g : C(unitInterval, ℝ),
      Tendsto (fun m ↦ unitUniformGridWeightedVariation (N m) g f) atTop
        (𝓝 ((1/(2*(1-q)/3))*unitIntervalPathMean g)) := by
  apply ae_tendsto_all_weightedQuadraticVariation_of_each _ (by positivity)
    (fun m ↦ unitUniformGridWeightedVariation (N m))
    (fun m ↦ unitUniformGridVariation (N m))
    (fun m ↦ abs_unitUniformGridWeightedVariation_sub_le (N m))
    (ae_tendsto_quadraticRingBridge_weightedUniformGridVariation hq hq' N hN)
  simpa only [unitUniformGridVariation_eq_weighted_one,unitIntervalPathMean_one,mul_one] using
    ae_tendsto_quadraticRingBridge_weightedUniformGridVariation hq hq' N hN 1

end NHBandPoisson
