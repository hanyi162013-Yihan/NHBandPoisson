module

public import NHBandPoisson.PoissonSwitchBridgeEnergySpectralLaw

/-! Truncating the Gaussian sine series at N modes has mean
absolute error bounded by the inverse of N. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory ProbabilityTheory
open scoped Topology ProbabilityTheory BigOperators

namespace NHBandPoisson.PlanarPoissonSample

def poissonSwitchBridgeEnergyPartialSum (N : ℕ) (f : C(unitInterval, ℝ)) : ℝ :=
  ∑ k ∈ Finset.range N, (unitIntervalSineCoordinate k f)^2

theorem continuous_poissonSwitchBridgeEnergyPartialSum (N : ℕ) :
    Continuous (poissonSwitchBridgeEnergyPartialSum N) :=
  continuous_finsetSum _ fun k _ ↦ (unitIntervalSineCoordinate k).continuous.pow 2

theorem poissonSwitchBridgeEnergyPartialSum_le (N : ℕ) (f : C(unitInterval, ℝ)) :
    poissonSwitchBridgeEnergyPartialSum N f ≤ unitIntervalPathEnergy f := by
  have h := hasSum_unitIntervalSineCoordinate_sq f
  unfold poissonSwitchBridgeEnergyPartialSum
  exact h.tsum_eq ▸ h.summable.sum_le_tsum _ (fun _ _ ↦ sq_nonneg _)

theorem integrable_sq_and_integral_poissonSwitchBridgeSineCoordinate (n : ℕ) :
    let μ := (poissonSwitchBrownianBridgePathLaw:Measure C(unitInterval, ℝ))
    Integrable (fun f ↦ (unitIntervalSineCoordinate n f)^2) μ ∧
      (∫ f, (unitIntervalSineCoordinate n f)^2 ∂μ) = poissonSwitchBridgeSineVariance n := by
  intro μ
  let L := unitIntervalSineCoordinate n
  have hG : IsGaussian μ := isGaussian_poissonSwitchBrownianBridgePathLaw
  have hL : HasGaussianLaw (fun f ↦ L f) μ := (IsGaussian.hasGaussianLaw_id (μ:=μ)).map_fun L
  have hV := covariance_poissonSwitchBrownianBridge_sineCoordinates n n
  change cov[fun f ↦ L f,fun f ↦ L f;μ] = _ at hV
  rw [covariance_self hL.aemeasurable,if_pos rfl,variance_eq_integral hL.aemeasurable,
    integral_bridge_continuousLinearMap_zero L] at hV
  simp only [sub_zero] at hV
  exact ⟨hL.memLp_two.integrable_sq,hV⟩

theorem integrable_and_integral_poissonSwitchBridgeEnergyPartialSum (N : ℕ) :
    let μ := (poissonSwitchBrownianBridgePathLaw:Measure C(unitInterval, ℝ))
    Integrable (poissonSwitchBridgeEnergyPartialSum N) μ ∧
      (∫ f, poissonSwitchBridgeEnergyPartialSum N f ∂μ) =
        ∑ k ∈ Finset.range N, poissonSwitchBridgeSineVariance k := by
  intro μ
  have hI (k : ℕ) : Integrable (fun f ↦ (unitIntervalSineCoordinate k f)^2) μ :=
    (integrable_sq_and_integral_poissonSwitchBridgeSineCoordinate k).1
  unfold poissonSwitchBridgeEnergyPartialSum
  refine ⟨integrable_finset_sum _ fun k _ ↦ hI k,?_⟩
  rw [integral_finset_sum _ fun k _ ↦ hI k]
  exact Finset.sum_congr rfl fun k _ ↦ (integrable_sq_and_integral_poissonSwitchBridgeSineCoordinate k).2

private theorem sum_reciprocal_sq_succ_tail_le (N M : ℕ) (hN : 0 < N) :
    (∑ k ∈ Finset.range M, 1/(((N+k:ℕ):ℝ)+1)^2) ≤ 1/(N:ℝ) := by
  let f (k : ℕ) := 1/((N+k:ℕ):ℝ)
  have hK (k : ℕ) : 1/(((N+k:ℕ):ℝ)+1)^2 ≤ f k-f (k+1) := by
    let x : ℝ := (N+k:ℕ)
    have hx : 0 < x := by
      change 0 < ((N+k:ℕ):ℝ)
      exact_mod_cast Nat.add_pos_left hN k
    have hx₁ : 0 < x+1 := by positivity
    have he : f (k+1) = 1/(x+1) := by simp [f,x,add_assoc]
    rw [he]
    change 1/(x+1)^2 ≤ 1/x-1/(x+1)
    calc
      _ ≤ 1/(x*(x+1)) := div_le_div_of_nonneg_left zero_le_one (mul_pos hx hx₁) (by nlinarith)
      _ = _ := by field_simp [hx.ne',hx₁.ne'] <;> ring
  calc
    _ ≤ ∑ k ∈ Finset.range M, (f k-f (k+1)) := Finset.sum_le_sum fun k _ ↦ hK k
    _ = -(∑ k ∈ Finset.range M, (f (k+1)-f k)) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ (neg_sub _ _).symm
    _ = f 0-f M := by rw [Finset.sum_range_sub]; ring
    _ ≤ _ := by
      have h : 0 ≤ f M := by unfold f; positivity
      simpa [f] using sub_le_self (f 0) h

set_option maxHeartbeats 10000000 in
theorem integral_poissonSwitchBridgeEnergy_truncation_le {N : ℕ} (hN : 0 < N) :
    (∫ f, unitIntervalPathEnergy f-poissonSwitchBridgeEnergyPartialSum N f ∂(poissonSwitchBrownianBridgePathLaw:Measure _)) ≤
      poissonSwitchVarianceRate/(Real.pi^2*(N:ℝ)) := by
  let μ := (poissonSwitchBrownianBridgePathLaw:Measure C(unitInterval, ℝ))
  let E := unitIntervalPathEnergy
  let P := poissonSwitchBridgeEnergyPartialSum
  let α := poissonSwitchVarianceRate/Real.pi^2
  have hα : 0 ≤ α := div_nonneg poissonSwitchVarianceRate_pos.le (sq_nonneg _)
  have hI : Integrable E μ := integrable_unitIntervalPathEnergy_and_integral_poissonSwitchBrownianBridgePathLaw.1
  have hT : Tendsto (fun n ↦ ∫ f, P n f ∂μ) atTop (𝓝 (∫ f, E f ∂μ)) := by
    apply tendsto_integral_of_dominated_convergence E
      (fun n ↦ (continuous_poissonSwitchBridgeEnergyPartialSum n).measurable.aestronglyMeasurable) hI
    · intro n
      apply ae_of_all
      intro f
      have hP : 0 ≤ P n f := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      rw [Real.norm_of_nonneg hP]
      exact poissonSwitchBridgeEnergyPartialSum_le n f
    · exact ae_of_all _ fun f ↦ (hasSum_unitIntervalSineCoordinate_sq f).tendsto_sum_nat
  have hT' : Tendsto (fun m ↦ (∫ f, P (N+m) f ∂μ)-(∫ f, P N f ∂μ)) atTop
      (𝓝 ((∫ f, E f ∂μ)-(∫ f, P N f ∂μ))) := by
    have h := (hT.comp (tendsto_add_atTop_nat N)).sub_const (∫ f, P N f ∂μ)
    exact h.congr fun m ↦ by rw [Function.comp_apply,Nat.add_comm m N]
  have hBound (M : ℕ) : (∫ f, P (N+M) f ∂μ)-(∫ f, P N f ∂μ) ≤ α/(N:ℝ) := by
    have he (n : ℕ) : (∫ f, P n f ∂μ) = ∑ k ∈ Finset.range n, poissonSwitchBridgeSineVariance k :=
      (integrable_and_integral_poissonSwitchBridgeEnergyPartialSum n).2
    rw [he,he,Finset.sum_range_add,add_sub_cancel_left]
    have hV (k : ℕ) : poissonSwitchBridgeSineVariance (N+k) = α*(1/(((N+k:ℕ):ℝ)+1)^2) := by
      unfold poissonSwitchBridgeSineVariance unitIntervalSineFrequency α
      rw [mul_pow,div_mul_eq_div_div]
      ring
    simp_rw [hV,← Finset.mul_sum]
    exact (mul_le_mul_of_nonneg_left (sum_reciprocal_sq_succ_tail_le N M hN) hα).trans_eq (by ring)
  have h := le_of_tendsto hT' (Eventually.of_forall hBound)
  change (∫ f, E f-P N f ∂μ) ≤ _
  rw [integral_sub hI (integrable_and_integral_poissonSwitchBridgeEnergyPartialSum N).1]
  exact h.trans_eq (by unfold α; rw [div_mul_eq_div_div])

end NHBandPoisson.PlanarPoissonSample
