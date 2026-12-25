module

public import NHBandPoisson.PoissonSwitchBridgeEnergyMeanCorrectedLaplace
public import NHBandPoisson.PoissonSwitchBridgeSineVariancePowerTails

/-! Centered finite sine blocks converge to centered omitted energy.
Removing one squared mode removes exactly its variance from the tail. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory ProbabilityTheory
open scoped Topology ENNReal BigOperators ProbabilityTheory

namespace NHBandPoisson.PlanarPoissonSample

def poissonSwitchBridgeCenteredSineSquare (k : ℕ) (f : C(unitInterval, ℝ)) : ℝ :=
  (unitIntervalSineCoordinate k f)^2-poissonSwitchBridgeSineVariance k

def poissonSwitchBridgeCenteredEnergyBlock (N M : ℕ) (f : C(unitInterval, ℝ)) : ℝ :=
  ∑ k ∈ Finset.range M, poissonSwitchBridgeCenteredSineSquare (N+k) f

theorem measurable_poissonSwitchBridgeCenteredSineSquare (k : ℕ) :
    Measurable (poissonSwitchBridgeCenteredSineSquare k) :=
  ((unitIntervalSineCoordinate k).continuous.measurable.pow_const 2).sub_const _

theorem measurable_poissonSwitchBridgeCenteredEnergyBlock (N M : ℕ) :
    Measurable (poissonSwitchBridgeCenteredEnergyBlock N M) :=
  Finset.measurable_fun_sum _ fun k _ ↦ measurable_poissonSwitchBridgeCenteredSineSquare (N+k)

theorem indepFun_poissonSwitchBridgeCenteredEnergyBlock_next (N M : ℕ) :
    IndepFun (poissonSwitchBridgeCenteredEnergyBlock N M) (poissonSwitchBridgeCenteredSineSquare (N+M))
      (poissonSwitchBrownianBridgePathLaw : Measure C(unitInterval, ℝ)) := by
  let X (k : ℕ) := poissonSwitchBridgeCenteredSineSquare (N+k)
  have h := iIndepFun_poissonSwitchBrownianBridge_sineCoordinates.precomp
    (show Function.Injective (fun k : ℕ ↦ N+k) from fun _ _ h ↦ Nat.add_left_cancel h)
  have hInd : iIndepFun X (poissonSwitchBrownianBridgePathLaw : Measure C(unitInterval, ℝ)) :=
    h.comp (fun k x ↦ x^2-poissonSwitchBridgeSineVariance (N+k))
      (fun _ ↦ (measurable_id.pow_const 2).sub_const _)
  have he : poissonSwitchBridgeCenteredEnergyBlock N M = ∑ k ∈ Finset.range M, X k := by
    funext f
    simp only [poissonSwitchBridgeCenteredEnergyBlock, X, Finset.sum_apply]
  rw [he]
  exact hInd.indepFun_finsetSum_of_notMem (fun k ↦ measurable_poissonSwitchBridgeCenteredSineSquare (N+k))
    (show M ∉ Finset.range M by simp)

theorem tendsto_poissonSwitchBridgeCenteredEnergyBlock (N : ℕ) (f : C(unitInterval, ℝ)) :
    Tendsto (fun M ↦ poissonSwitchBridgeCenteredEnergyBlock N M f) atTop
      (𝓝 (unitIntervalPathEnergy f-poissonSwitchBridgeEnergyPartialSum N f-poissonSwitchBridgeEnergyOmittedMean N)) := by
  let P (M : ℕ) := poissonSwitchBridgeEnergyPartialSum M f
  let v := poissonSwitchBridgeSineVariance
  let W (M : ℕ) := ∑ k ∈ Finset.range M, v k
  let b := poissonSwitchVarianceRate/6
  have hP : Tendsto P atTop (𝓝 (unitIntervalPathEnergy f)) :=
    (hasSum_unitIntervalSineCoordinate_sq f).tendsto_sum_nat
  have hW : Tendsto W atTop (𝓝 b) := by
    have h := (tendsto_const_nhds (x := b)).sub tendsto_poissonSwitchBridgeEnergyOmittedMean
    refine (show Tendsto (fun n ↦ b-poissonSwitchBridgeEnergyOmittedMean n) atTop (𝓝 b)
      by simpa using h).congr fun n ↦ ?_
    unfold b W v poissonSwitchBridgeEnergyOmittedMean
    ring
  have h₁ := (hP.comp (tendsto_add_atTop_nat N)).sub_const (P N)
  have h₂ := (hW.comp (tendsto_add_atTop_nat N)).sub_const (W N)
  refine (h₁.sub h₂).congr fun M ↦ ?_
  change (P (M+N)-P N)-(W (M+N)-W N) = _
  rw [Nat.add_comm M N]
  unfold W P poissonSwitchBridgeEnergyPartialSum poissonSwitchBridgeCenteredEnergyBlock
    poissonSwitchBridgeCenteredSineSquare v
  simp only [Finset.sum_range_add (n := N), add_sub_cancel_left, Finset.sum_sub_distrib]

theorem abs_poissonSwitchBridgeCenteredEnergyBlock_le (N M : ℕ) (f : C(unitInterval, ℝ)) :
    |poissonSwitchBridgeCenteredEnergyBlock N M f| ≤ unitIntervalPathEnergy f+poissonSwitchVarianceRate/6 := by
  let P := poissonSwitchBridgeEnergyPartialSum
  let v := poissonSwitchBridgeSineVariance
  let W (n : ℕ) := ∑ k ∈ Finset.range n, v k
  let V := ∑ k ∈ Finset.range M, v (N+k)
  have hv (k : ℕ) : 0 ≤ v k := (poissonSwitchBridgeSineVariance_pos k).le
  have hBE : poissonSwitchBridgeCenteredEnergyBlock N M f = (P (N+M) f-P N f)-V := by
    unfold poissonSwitchBridgeCenteredEnergyBlock poissonSwitchBridgeCenteredSineSquare
      P V v poissonSwitchBridgeEnergyPartialSum
    rw [Finset.sum_sub_distrib, Finset.sum_range_add, add_sub_cancel_left]
  have hVb : V ≤ poissonSwitchVarianceRate/6 := by
    have hm : 0 ≤ poissonSwitchBridgeEnergyOmittedMean (N+M) := by
      rw [← integral_poissonSwitchBridgeEnergy_remainder_eq_omittedMean]
      exact integral_nonneg fun g ↦ sub_nonneg.mpr (poissonSwitchBridgeEnergyPartialSum_le _ g)
    change 0 ≤ poissonSwitchVarianceRate/6 - W (N+M) at hm
    have he : W (N+M) = W N+V := Finset.sum_range_add _ _ _
    rw [he] at hm
    linarith [show 0 ≤ W N from Finset.sum_nonneg fun k _ ↦ hv k]
  have hP₀ : 0 ≤ P (N+M) f-P N f := by
    unfold P poissonSwitchBridgeEnergyPartialSum
    rw [Finset.sum_range_add, add_sub_cancel_left]
    exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hP : P (N+M) f-P N f ≤ unitIntervalPathEnergy f :=
    (sub_le_self _ (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)).trans
      (poissonSwitchBridgeEnergyPartialSum_le _ _)
  have hV₀ : 0 ≤ V := Finset.sum_nonneg fun k _ ↦ hv _
  rw [hBE]
  have h := abs_sub_le (P (N+M) f-P N f) 0 V
  simp only [sub_zero,zero_sub,abs_neg,abs_of_nonneg hP₀,abs_of_nonneg hV₀] at h
  exact h.trans (add_le_add hP hVb)

theorem poissonSwitchBridgeEnergyOmittedVariance_eq_mode_add_succ (N : ℕ) :
    poissonSwitchBridgeEnergyOmittedVariance N = 2*poissonSwitchBridgeSineVariance N^2 +
      poissonSwitchBridgeEnergyOmittedVariance (N+1) := by
  let r (k : ℕ) := 2*poissonSwitchBridgeSineVariance (N+k)^2
  rw [poissonSwitchBridgeEnergyOmittedVariance_eq_tsum N, poissonSwitchBridgeEnergyOmittedVariance_eq_tsum (N+1)]
  calc
    (∑' k, r k) = r 0 + ∑' k : ℕ, r (k+1) :=
      (summable_twice_squared_poissonSwitchBridgeSineVariance_tail N).tsum_eq_zero_add
    _ = _ := by
      unfold r
      rw [Nat.add_zero]
      congr 1
      apply tsum_congr
      intro k
      rw [show N+(k+1) = N+1+k by omega]

theorem tendsto_poissonSwitchBridgeEnergyOmittedVariance :
    Tendsto poissonSwitchBridgeEnergyOmittedVariance atTop (𝓝 0) := by
  have hi : Tendsto (fun n : ℕ ↦ (n:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have h := tendsto_cube_mul_poissonSwitchBridgeEnergyOmittedVariance.mul (hi.pow 3)
  refine (show Tendsto (fun n : ℕ ↦ ((n:ℝ)^3*poissonSwitchBridgeEnergyOmittedVariance n)*((n:ℝ)⁻¹)^3)
    atTop (𝓝 0) by simpa using h).congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  have hn₀ : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [inv_pow]
  field_simp [hn₀]

theorem gaussianReal_map_sqrt_mul_standard {v : ℝ} (h : 0 ≤ v) :
    (gaussianReal 0 1).map (fun x : ℝ ↦ Real.sqrt v*x) = gaussianReal 0 v.toNNReal := by
  rw [gaussianReal_map_const_mul, mul_zero, mul_one]
  congr 1
  apply NNReal.eq
  rw [Real.coe_toNNReal _ h]
  exact Real.sq_sqrt h

end NHBandPoisson.PlanarPoissonSample
