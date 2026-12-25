module

public import NHBandPoisson.GaussianProductSquareSumBound
public import NHBandPoisson.PoissonSwitchBrownianUpperMaximum
public import NHBandPoisson.FiniteSwitchWalkReflection
public import NHBandPoisson.QuadraticRingBrownianBridgeScaling
public import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

/-! The dyadic quadratic variation of the Brownian path and its
endpoint-centered bridge equals their variance rate almost surely. -/

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Function
open scoped BigOperators Topology ENNReal NNReal

namespace NHBandPoisson

open PlanarPoissonSample

def unitDyadicPathIncrements (m : ℕ) (f : C(unitInterval, ℝ)) (i : Fin (2 ^ m)) : ℝ :=
  f (unitDyadicGrid m i.succ) - f (unitDyadicGrid m i.castSucc)

theorem continuous_unitDyadicPathIncrements (m : ℕ) : Continuous (unitDyadicPathIncrements m) := by
  apply continuous_pi
  intro i
  exact (continuous_eval_const _).sub (continuous_eval_const _)

def unitDyadicQuadraticVariation (m : ℕ) (f : C(unitInterval, ℝ)) : ℝ :=
  ∑ i, unitDyadicPathIncrements m f i ^ 2

theorem continuous_unitDyadicQuadraticVariation (m : ℕ) : Continuous (unitDyadicQuadraticVariation m) :=
  continuous_finsetSum _ (fun _ _ ↦ ((continuous_apply _).comp (continuous_unitDyadicPathIncrements m)).pow 2)

theorem unitDyadicGrid_adjacent_sub (m : ℕ) (i : Fin (2 ^ m)) :
    (unitDyadicGrid m i.succ : ℝ) - (unitDyadicGrid m i.castSucc : ℝ) = ((2 ^ m : ℕ) : ℝ)⁻¹ := by
  rw [unitDyadicGrid_val, unitDyadicGrid_val, Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one, ← sub_div]
  rw [show (i.val : ℝ) + 1 - (i.val : ℝ) = 1 by ring, one_div, Nat.cast_pow, Nat.cast_ofNat]

theorem poissonSwitchBrownianPathLaw_map_unitDyadicPathIncrements (m : ℕ) :
    (poissonSwitchBrownianPathLaw : Measure C(unitInterval, ℝ)).map (unitDyadicPathIncrements m) =
      Measure.pi (fun _ : Fin (2 ^ m) ↦ gaussianReal 0
        (poissonSwitchVarianceRate / ((2 ^ m : ℕ) : ℝ)).toNNReal) := by
  let N := 2 ^ m
  let t := unitDyadicGrid m
  let S := poissonInterpolatedSwitchPathEval t
  let D (x : Fin (N + 1) → ℝ) (i : Fin N) := x i.succ - x i.castSucc
  let P := poissonJointSwitchIncrementGaussianLimitLaw (fun i : Fin N ↦ (t i.castSucc : ℝ)) (fun i ↦ (t i.succ : ℝ))
  have hS := (continuous_poissonInterpolatedSwitchPathEval t).measurable
  have hD : Measurable D := Measurable.of_eval (fun _ ↦ (measurable_pi_apply _).sub (measurable_pi_apply _))
  have he := poissonSwitchBrownianPathLaw_eval t (monotone_unitDyadicGrid m) (unitDyadicGrid_zero m)
  rw [← poissonCumulativeSwitchGaussianLimitLaw_eq_Brownian _
    (fun _ _ hij ↦ (monotone_unitDyadicGrid m hij : (t _) ≤ t _)) (by simp)] at he
  have hLaw : (poissonSwitchBrownianPathLaw : Measure C(unitInterval, ℝ)).map S =
      (P : Measure (Fin N → ℝ)).map switchIncrementPrefixSum := by
    exact (congrArg (fun Q : ProbabilityMeasure (Fin (N + 1) → ℝ) ↦ (Q : Measure (Fin (N + 1) → ℝ))) he)
  change (poissonSwitchBrownianPathLaw : Measure C(unitInterval, ℝ)).map (D ∘ S) = _
  rw [← Measure.map_map hD hS, hLaw, Measure.map_map hD (continuous_switchIncrementPrefixSum N).measurable]
  have hId : D ∘ switchIncrementPrefixSum = id := by
    funext x i
    change switchIncrementPrefixSum x i.succ - switchIncrementPrefixSum x i.castSucc = x i
    rw [switchIncrementPrefixSum_succ]
    ring
  rw [hId, Measure.map_id]
  change Measure.pi (fun i : Fin N ↦ gaussianReal 0
    (((t i.succ : ℝ) - (t i.castSucc : ℝ)) * poissonSwitchVarianceRate).toNNReal) = _
  congr 1
  funext i
  have ht : (t i.succ : ℝ) - (t i.castSucc : ℝ) = (N : ℝ)⁻¹ :=
    unitDyadicGrid_adjacent_sub m i
  rw [ht, div_eq_mul_inv, mul_comm]

private theorem measure_poissonSwitchBrownian_dyadicQuadraticVariation_deviation_le
    (m : ℕ) {ε : ℝ} (hε : 0 < ε) :
    (poissonSwitchBrownianPathLaw : Measure C(unitInterval, ℝ))
      {f | ε ≤ |unitDyadicQuadraticVariation m f - poissonSwitchVarianceRate|} ≤
        ENNReal.ofReal (gaussianStandardFourthMoment * poissonSwitchVarianceRate ^ 2 / ε ^ 2) *
          (2⁻¹ : ℝ≥0∞) ^ m := by
  let N := 2 ^ m
  let v : ℝ≥0 := (poissonSwitchVarianceRate / (N : ℝ)).toNNReal
  have hN : 0 < (N : ℝ) := by unfold N; positivity
  have hv : (v : ℝ) = poissonSwitchVarianceRate / (N : ℝ) :=
    Real.coe_toNNReal _ (div_nonneg poissonSwitchVarianceRate_nonneg hN.le)
  have hNv : (N : ℝ) * v = poissonSwitchVarianceRate := by
    rw [hv]
    field_simp [hN.ne']
  have h := measure_squareSum_gaussianPi_deviation_le N v hε
  dsimp only at h
  rw [hNv, ← poissonSwitchBrownianPathLaw_map_unitDyadicPathIncrements,
    Measure.map_apply (continuous_unitDyadicPathIncrements m).measurable
      (measurableSet_le measurable_const (by fun_prop))] at h
  refine h.trans_eq ?_
  rw [hv]
  have he : (N : ℝ) * gaussianStandardFourthMoment * (poissonSwitchVarianceRate / (N : ℝ)) ^ 2 / ε ^ 2 =
      (gaussianStandardFourthMoment * poissonSwitchVarianceRate ^ 2 / ε ^ 2) * (N : ℝ)⁻¹ := by
    field_simp [hN.ne']
  rw [he, ENNReal.ofReal_mul (by positivity [gaussianStandardFourthMoment_nonneg])]
  unfold N
  rw [Nat.cast_pow, Nat.cast_ofNat, ← inv_pow, ENNReal.ofReal_pow (by norm_num),
    ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat]

theorem ae_tendsto_poissonSwitchBrownian_dyadicQuadraticVariation :
    ∀ᵐ f ∂(poissonSwitchBrownianPathLaw : Measure C(unitInterval, ℝ)),
      Tendsto (fun m ↦ unitDyadicQuadraticVariation m f) atTop (𝓝 poissonSwitchVarianceRate) := by
  let μ := (poissonSwitchBrownianPathLaw : Measure C(unitInterval, ℝ))
  let ε (j : ℕ) := ((j + 1 : ℕ) : ℝ)⁻¹
  have hε (j : ℕ) : 0 < ε j := by unfold ε; positivity
  have hεL : Tendsto ε atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_atTop_mono (fun j ↦ Nat.le_succ j) tendsto_id))
  have hAE (j : ℕ) : ∀ᵐ f ∂μ, ∀ᶠ m in atTop,
      |unitDyadicQuadraticVariation m f - poissonSwitchVarianceRate| < ε j := by
    let A (m : ℕ) := {f | ε j ≤ |unitDyadicQuadraticVariation m f - poissonSwitchVarianceRate|}
    let K := ENNReal.ofReal (gaussianStandardFourthMoment * poissonSwitchVarianceRate ^ 2 / ε j ^ 2)
    have hS : (∑' m, μ (A m)) ≠ ∞ := by
      refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum (fun m ↦
        measure_poissonSwitchBrownian_dyadicQuadraticVariation_deviation_le m (hε j)))
      rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (by norm_num)
    have h := ae_eventually_notMem (μ := μ) hS
    exact h.mono fun _ hf ↦ hf.mono fun _ hm ↦ lt_of_not_ge hm
  filter_upwards [ae_all_iff.mpr hAE] with f hf
  apply Metric.tendsto_nhds.mpr
  intro d hd
  obtain ⟨j, hj⟩ := (hεL.eventually (Iio_mem_nhds hd)).exists
  exact (hf j).mono fun _ hm ↦ hm.trans hj

theorem unitDyadicQuadraticVariation_bridge (m : ℕ) (f : C(unitInterval, ℝ)) (h₀ : f 0 = 0) :
    unitDyadicQuadraticVariation m (unitIntervalBridge f) =
      unitDyadicQuadraticVariation m f - f 1 ^ 2 / ((2 ^ m : ℕ) : ℝ) := by
  let N := 2 ^ m
  let a := ((N : ℝ)⁻¹) * f 1
  let X (i : Fin (N + 1)) := f (unitDyadicGrid m i)
  have hN : 0 < (N : ℝ) := by unfold N; positivity
  have hSum : (∑ i : Fin N, unitDyadicPathIncrements m f i) = f 1 := by
    change (∑ i : Fin N, (X i.succ - X i.castSucc)) = f 1
    have h := switchIncrementPrefixSum_adjacent X (Fin.last N)
    change (∑ i : Fin N, (X i.succ - X i.castSucc)) = X (Fin.last N) - X 0 at h
    simpa only [X, N, unitDyadicGrid_last, unitDyadicGrid_zero, h₀, sub_zero] using h
  have hD (i : Fin N) : unitDyadicPathIncrements m (unitIntervalBridge f) i =
      unitDyadicPathIncrements m f i - a := by
    unfold unitDyadicPathIncrements a
    simp only [unitIntervalBridge_apply]
    rw [← show ((unitDyadicGrid m i.succ : ℝ) - (unitDyadicGrid m i.castSucc : ℝ)) = _ from unitDyadicGrid_adjacent_sub m i]
    ring
  have he (i : Fin N) : (unitDyadicPathIncrements m f i - a) ^ 2 =
      unitDyadicPathIncrements m f i ^ 2 - (2 * a) * unitDyadicPathIncrements m f i + a ^ 2 := by ring
  unfold unitDyadicQuadraticVariation
  simp only [hD, he, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hSum]
  simp only [a, N]
  field_simp [show (((2 ^ m : ℕ) : ℝ)) ≠ 0 by positivity]
  ring

theorem ae_tendsto_poissonSwitchBrownianBridge_dyadicQuadraticVariation :
    ∀ᵐ f ∂(poissonSwitchBrownianBridgePathLaw : Measure C(unitInterval, ℝ)),
      Tendsto (fun m ↦ unitDyadicQuadraticVariation m f) atTop (𝓝 poissonSwitchVarianceRate) := by
  rw [poissonSwitchBrownianBridgePathLaw, ProbabilityMeasure.toMeasure_map]
  apply (ae_map_iff continuous_unitIntervalBridge.measurable.aemeasurable
    (measurableSet_tendsto (𝓝 poissonSwitchVarianceRate) (fun m ↦ (continuous_unitDyadicQuadraticVariation m).measurable))).mpr
  filter_upwards [ae_tendsto_poissonSwitchBrownian_dyadicQuadraticVariation, ae_poissonSwitchBrownianPathLaw_eval_zero] with f hf h₀
  simp_rw [unitDyadicQuadraticVariation_bridge _ f h₀]
  have hN : Tendsto (fun m : ℕ ↦ ((2 ^ m : ℕ) : ℝ)) atTop atTop := by
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)
  have hD : Tendsto (fun m : ℕ ↦ f 1 ^ 2 / ((2 ^ m : ℕ) : ℝ)) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, Function.comp_apply, mul_zero] using (tendsto_inv_atTop_zero.comp hN).const_mul (f 1 ^ 2)
  simpa only [sub_zero] using hf.sub hD

end NHBandPoisson
