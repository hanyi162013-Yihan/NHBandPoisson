module

public import NHBandPoisson.PoissonSwitchBridgeEnergyCenteredBlocks
public import NHBandPoisson.SwitchBridgeEnergyOmittedAndGaussianAbsoluteMoments

/-! The exact omitted mean and variance give an exponentially small
negative tail for the independent Gaussian remainder. -/

@[expose] public noncomputable section

open Filter MeasureTheory
open scoped Topology BigOperators

namespace NHBandPoisson.PlanarPoissonSample

theorem hasSum_poissonSwitchBridgeSineVariance :
    HasSum poissonSwitchBridgeSineVariance (poissonSwitchVarianceRate/6) := by
  have h := (tendsto_const_nhds (x := poissonSwitchVarianceRate/6)).sub
    tendsto_poissonSwitchBridgeEnergyOmittedMean
  refine (hasSum_iff_tendsto_nat_of_nonneg
    (fun k ↦ (poissonSwitchBridgeSineVariance_pos k).le) _).mpr ?_
  refine (show Tendsto (fun n ↦ poissonSwitchVarianceRate/6-poissonSwitchBridgeEnergyOmittedMean n)
    atTop (𝓝 (poissonSwitchVarianceRate/6)) by simpa using h).congr fun n ↦ ?_
  unfold poissonSwitchBridgeEnergyOmittedMean
  ring

theorem poissonSwitchBridgeEnergyOmittedMean_eq_tsum (N : ℕ) :
    poissonSwitchBridgeEnergyOmittedMean N = ∑' k : ℕ, poissonSwitchBridgeSineVariance (N+k) := by
  have h := hasSum_poissonSwitchBridgeSineVariance.summable.sum_add_tsum_nat_add N
  rw [hasSum_poissonSwitchBridgeSineVariance.tsum_eq] at h
  unfold poissonSwitchBridgeEnergyOmittedMean
  simp_rw [Nat.add_comm N]
  linarith

theorem div_sineVarianceScale_le_poissonSwitchBridgeEnergyOmittedMean {N : ℕ} (hN : 0 < N) :
    (poissonSwitchVarianceRate/Real.pi^2)/((N:ℝ)+1) ≤ poissonSwitchBridgeEnergyOmittedMean N := by
  let a := poissonSwitchVarianceRate/Real.pi^2
  have ha : 0 < a := div_pos poissonSwitchVarianceRate_pos (sq_pos_of_pos Real.pi_pos)
  rw [poissonSwitchBridgeEnergyOmittedMean_eq_tsum]
  have he (k : ℕ) : poissonSwitchBridgeSineVariance (N+k) =
      a*(1/(((N+k:ℕ):ℝ)+1)^2) := by
    rw [poissonSwitchBridgeSineVariance_eq_div_sq, mul_one_div]
  simp_rw [he,tsum_mul_left]
  have h := mul_le_mul_of_nonneg_left (reciprocal_power_succ_tail_bounds (p := 1) (by decide) hN).1 ha.le
  simpa only [Nat.reduceAdd, Nat.cast_one, one_mul, pow_one, mul_one_div] using h

theorem eventually_poissonSwitchBridgeEnergyOmittedGaussian_parameters :
    ∀ᶠ N : ℕ in atTop,
      1 ≤ poissonSwitchBridgeEnergyOmittedMean N/poissonSwitchBridgeEnergyOmittedVariance N ∧
      3*(N:ℝ)/16 ≤ (poissonSwitchBridgeEnergyOmittedMean N)^2/(2*poissonSwitchBridgeEnergyOmittedVariance N) := by
  let a := poissonSwitchVarianceRate/Real.pi^2
  have ha : 0 < a := div_pos poissonSwitchVarianceRate_pos (sq_pos_of_pos Real.pi_pos)
  filter_upwards [eventually_ge_atTop (1:ℕ),
    (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ ↦ (n:ℝ)) atTop atTop).eventually
      (eventually_ge_atTop (4*a/3))] with N hN hLarge
  let m := poissonSwitchBridgeEnergyOmittedMean N
  let V := poissonSwitchBridgeEnergyOmittedVariance N
  have hN₀ : 0 < N := by omega
  have hnr : 1 ≤ (N:ℝ) := by exact_mod_cast hN
  have hn : 0 < (N:ℝ) := zero_lt_one.trans_le hnr
  have hp : 0 < V := poissonSwitchBridgeEnergyOmittedVariance_pos N
  have hM : a/(2*(N:ℝ)) ≤ m := by
    have hA : a/(2*(N:ℝ)) ≤ a/((N:ℝ)+1) :=
      div_le_div_of_nonneg_left ha.le (by positivity) (by linarith)
    exact hA.trans (div_sineVarianceScale_le_poissonSwitchBridgeEnergyOmittedMean hN₀)
  have hVar := (memLp_two_and_variance_poissonSwitchBridgeEnergy_remainder_le hN₀).2
  rw [(memLp_two_and_variance_poissonSwitchBridgeEnergy_remainder N).2] at hVar
  change V ≤ 2*a^2/(3*(N:ℝ)^3) at hVar
  change 1 ≤ m/V ∧ 3*(N:ℝ)/16 ≤ m^2/(2*V)
  constructor
  · rw [le_div_iff₀ hp, one_mul]
    refine hVar.trans (?_ : 2*a^2/(3*(N:ℝ)^3) ≤ m)
    refine le_trans ?_ hM
    have hN₂ : 4*a/3 ≤ (N:ℝ)^2 := hLarge.trans (by nlinarith)
    apply (div_le_div_iff₀ (by positivity : 0<3*(N:ℝ)^3) (by positivity : 0<2*(N:ℝ))).mpr
    have h := mul_le_mul_of_nonneg_left hN₂ (show 0 ≤ 3*a*(N:ℝ) by positivity)
    nlinarith
  · calc
      _ = (a/(2*(N:ℝ)))^2/(2*(2*a^2/(3*(N:ℝ)^3))) := by field_simp [ha.ne',hn.ne']; ring
      _ ≤ m^2/(2*(2*a^2/(3*(N:ℝ)^3))) :=
        div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hM 2) (by positivity)
      _ ≤ _ := div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
        (mul_le_mul_of_nonneg_left hVar (by norm_num))

end NHBandPoisson.PlanarPoissonSample
