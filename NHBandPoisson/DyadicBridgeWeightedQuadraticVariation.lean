module

public import NHBandPoisson.DyadicBrownianWeightedQuadraticVariation
public import NHBandPoisson.RingCriticalQuadraticVariation

/-! Weighted quadratic variation is preserved by subtracting the
linear endpoint drift, and scales by the square of the amplitude. -/

@[expose] public noncomputable section

open Filter MeasureTheory Metric ProbabilityTheory Set
open scoped Topology

namespace NHBandPoisson

open PlanarPoissonSample

theorem abs_weightedGridQuadraticVariation_bridge_sub_le
    {N : ℕ} (hN : 0 < N) (t : Fin (N+1) → unitInterval)
    (hGrid : ∀ i : Fin N, (t i.succ:ℝ)-(t i.castSucc:ℝ) = (N:ℝ)⁻¹)
    (g f : C(unitInterval, ℝ)) :
    let I (i : Fin N) := f (t i.succ)-f (t i.castSucc)
    let J (i : Fin N) := unitIntervalBridge f (t i.succ)-unitIntervalBridge f (t i.castSucc)
    let Q := ∑ i : Fin N, (I i)^2
    |(∑ i : Fin N, g (t i.castSucc)*(J i)^2) -
      (∑ i : Fin N, g (t i.castSucc)*(I i)^2)| ≤
      ‖g‖*(2*|f 1| *Real.sqrt (Q/(N:ℝ))+(f 1)^2/(N:ℝ)) := by
  intro I J Q
  let n := (N:ℝ)
  let d := (f 1)/n
  let G (i : Fin N) := g (t i.castSucc)
  have hn : 0 < n := Nat.cast_pos.mpr hN
  have hQ : 0 ≤ Q := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hD (i : Fin N) : J i = I i-d := by
    dsimp [I,J]
    simp only [unitIntervalBridge_apply]
    have he := hGrid i
    have ht : (t i.succ:ℝ) = t i.castSucc + n⁻¹ := by linarith only [he]
    rw [ht]
    simp only [d,div_eq_mul_inv]
    ring
  have hSum : (∑ i : Fin N, |I i|) ≤ Real.sqrt (n*Q) := by
    have h := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin N))) (f := fun i ↦ |I i|)
    simp only [sq_abs,Finset.card_univ,Fintype.card_fin] at h
    apply (sq_le_sq₀ (Finset.sum_nonneg fun i _ ↦ abs_nonneg (I i)) (Real.sqrt_nonneg _)).mp
    rw [Real.sq_sqrt (mul_nonneg hn.le hQ)]
    exact h
  have hAbs (i : Fin N) : |(I i-d)^2-(I i)^2| ≤ 2*|d| *|I i|+d^2 := by
    rw [show (I i-d)^2-(I i)^2 = -(2*d*I i)+d^2 by ring]
    exact (abs_add_le _ _).trans_eq (by simp [abs_mul,abs_of_nonneg (sq_nonneg d)])
  have hG (i : Fin N) : |G i| ≤ ‖g‖ := by
    rw [← Real.norm_eq_abs]
    exact g.norm_coe_le_norm _
  have he : Real.sqrt (n*Q)/n = Real.sqrt (Q/n) := by
    rw [Real.sqrt_mul hn.le,Real.sqrt_div hQ,mul_comm (Real.sqrt n),mul_div_assoc,
      Real.sqrt_div_self,div_eq_mul_inv]
  calc
    _ ≤ ∑ i : Fin N, |G i| *|(I i-d)^2-(I i)^2| := by
      simp only [hD,← Finset.sum_sub_distrib,← mul_sub]
      change |∑ i : Fin N, G i*((I i-d)^2-(I i)^2)| ≤ _
      refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
      apply Finset.sum_congr rfl
      intro i _
      exact abs_mul _ _
    _ ≤ ∑ i : Fin N, ‖g‖*(2*|d| *|I i|+d^2) := by
      apply Finset.sum_le_sum
      intro i _
      exact mul_le_mul (hG i) (hAbs i) (abs_nonneg _) (norm_nonneg _)
    _ = ‖g‖*(2*|d| *(∑ i : Fin N, |I i|)+n*d^2) := by
      rw [← Finset.mul_sum,Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,
        Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    _ ≤ ‖g‖*(2*|d| *Real.sqrt (n*Q)+n*d^2) := by
      gcongr
    _ = _ := by
      unfold d
      rw [abs_div,abs_of_pos hn,show 2*(|f 1|/n)*Real.sqrt (n*Q) = 2*|f 1| *(Real.sqrt (n*Q)/n) by ring,he]
      congr 1
      field_simp [hn.ne']
      dsimp only [n]
      ring

theorem abs_weightedDyadicQuadraticVariation_bridge_sub_le
    (m : ℕ) (g f : C(unitInterval, ℝ)) :
    let n := (2:ℝ)^m
    |unitDyadicWeightedQuadraticVariation m g (unitIntervalBridge f) -
      unitDyadicWeightedQuadraticVariation m g f| ≤
      ‖g‖*(2*|f 1| *Real.sqrt (unitDyadicQuadraticVariation m f/n)+(f 1)^2/n) := by
  simpa only [Nat.cast_pow,Nat.cast_ofNat,unitDyadicWeightedQuadraticVariation,
    unitDyadicQuadraticVariation,unitDyadicPathIncrements] using
    abs_weightedGridQuadraticVariation_bridge_sub_le (N := 2^m) (by positivity) (unitDyadicGrid m)
      (unitDyadicGrid_adjacent_sub m) g f

theorem tendsto_weightedDyadicQuadraticVariation_bridge_sub_zero
    (g f : C(unitInterval, ℝ)) {v : ℝ}
    (hQ : Tendsto (fun m ↦ unitDyadicQuadraticVariation m f) atTop (𝓝 v)) :
    Tendsto (fun m ↦ unitDyadicWeightedQuadraticVariation m g (unitIntervalBridge f) -
      unitDyadicWeightedQuadraticVariation m g f) atTop (𝓝 0) := by
  let r (m : ℕ) := ((2:ℝ)^m)⁻¹
  have hR : Tendsto r atTop (𝓝 0) :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2)).inv_tendsto_atTop
  have hP := hQ.mul hR
  rw [mul_zero] at hP
  have hS := (Real.continuous_sqrt.tendsto 0).comp hP
  rw [Real.sqrt_zero] at hS
  have h := ((hS.const_mul (2*|f 1|)).add (hR.const_mul ((f 1)^2))).const_mul ‖g‖
  simp only [mul_zero,add_zero] at h
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero (fun _ ↦ dist_nonneg) (fun m ↦ ?_) h
  rw [Real.dist_eq,sub_zero]
  simpa only [Function.comp_apply,r,div_eq_mul_inv] using abs_weightedDyadicQuadraticVariation_bridge_sub_le m g f

theorem ae_tendsto_poissonSwitchBrownianBridge_weightedDyadicQuadraticVariation
    (g : C(unitInterval, ℝ)) :
    ∀ᵐ f ∂(poissonSwitchBrownianBridgePathLaw : Measure C(unitInterval, ℝ)),
      Tendsto (fun m ↦ unitDyadicWeightedQuadraticVariation m g f) atTop
        (𝓝 (poissonSwitchVarianceRate*unitIntervalPathMean g)) := by
  unfold poissonSwitchBrownianBridgePathLaw
  rw [ProbabilityMeasure.toMeasure_map]
  have hg := continuous_unitDyadicWeightedQuadraticVariation
  apply (ae_map_iff continuous_unitIntervalBridge.measurable.aemeasurable
    (measurableSet_tendsto _ (fun m ↦ (hg m g).measurable))).mpr
  filter_upwards [ae_tendsto_poissonSwitchBrownian_weightedDyadicQuadraticVariation g,
    ae_tendsto_poissonSwitchBrownian_dyadicQuadraticVariation] with f hf HQ
  have h := (tendsto_weightedDyadicQuadraticVariation_bridge_sub_zero g f HQ).add hf
  simpa only [sub_add_cancel,zero_add] using h

theorem ae_tendsto_poissonSwitchBrownianBridge_all_weightedDyadicQuadraticVariation :
    ∀ᵐ f ∂(poissonSwitchBrownianBridgePathLaw : Measure C(unitInterval, ℝ)), ∀ g : C(unitInterval, ℝ),
      Tendsto (fun m ↦ unitDyadicWeightedQuadraticVariation m g f) atTop
        (𝓝 (poissonSwitchVarianceRate*unitIntervalPathMean g)) :=
  ae_tendsto_all_weightedDyadicQuadraticVariation_of_each _ poissonSwitchVarianceRate_nonneg
    ae_tendsto_poissonSwitchBrownianBridge_weightedDyadicQuadraticVariation
    ae_tendsto_poissonSwitchBrownianBridge_dyadicQuadraticVariation

theorem unitDyadicWeightedQuadraticVariation_smul (m : ℕ) (a : ℝ) (g f : C(unitInterval, ℝ)) :
    unitDyadicWeightedQuadraticVariation m g (a • f) = a^2*unitDyadicWeightedQuadraticVariation m g f := by
  unfold unitDyadicWeightedQuadraticVariation
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [unitDyadicPathIncrements,ContinuousMap.smul_apply,smul_eq_mul,← mul_sub,mul_pow]
  ring

theorem ae_tendsto_quadraticRingBrownianBridge_weightedDyadicQuadraticVariation {q : ℝ}
    (hq : 0 ≤ q) (hq' : q < 1) (g : C(unitInterval, ℝ)) :
    ∀ᵐ f ∂(quadraticRingBrownianBridgePathLaw q hq hq' : Measure C(unitInterval, ℝ)),
      Tendsto (fun m ↦ unitDyadicWeightedQuadraticVariation m g f) atTop
        (𝓝 ((1/(2*(1-q)/3))*unitIntervalPathMean g)) := by
  rw [quadraticRingBrownianBridgePathLaw_eq_scaled_switchBridge,ProbabilityMeasure.toMeasure_map]
  apply (ae_map_iff (continuous_id.const_smul (quadraticRingBridgeScale q)).measurable.aemeasurable
    (measurableSet_tendsto _ (fun m ↦ (continuous_unitDyadicWeightedQuadraticVariation m g).measurable))).mpr
  filter_upwards [ae_tendsto_poissonSwitchBrownianBridge_weightedDyadicQuadraticVariation g] with f hf
  change Tendsto (fun m ↦ unitDyadicWeightedQuadraticVariation m g (quadraticRingBridgeScale q • f)) atTop _
  simp only [unitDyadicWeightedQuadraticVariation_smul]
  have h := hf.const_mul ((quadraticRingBridgeScale q)^2)
  rw [← mul_assoc,sq_quadraticRingBridgeScale_mul_varianceRate hq'] at h
  exact h

theorem ae_tendsto_quadraticRingBrownianBridge_all_weightedDyadicQuadraticVariation {q : ℝ}
    (hq : 0 ≤ q) (hq' : q < 1) :
    ∀ᵐ f ∂(quadraticRingBrownianBridgePathLaw q hq hq' : Measure C(unitInterval, ℝ)), ∀ g : C(unitInterval, ℝ),
      Tendsto (fun m ↦ unitDyadicWeightedQuadraticVariation m g f) atTop
        (𝓝 ((1/(2*(1-q)/3))*unitIntervalPathMean g)) :=
  ae_tendsto_all_weightedDyadicQuadraticVariation_of_each _ (by positivity)
    (ae_tendsto_quadraticRingBrownianBridge_weightedDyadicQuadraticVariation hq hq')
    (ae_tendsto_quadraticRingBrownianBridge_dyadicQuadraticVariation hq hq')

end NHBandPoisson
