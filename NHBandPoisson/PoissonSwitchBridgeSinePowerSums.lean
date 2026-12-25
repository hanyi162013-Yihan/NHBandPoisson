module

public import NHBandPoisson.PoissonSwitchBridgeEnergyOmittedMeanBounds

/-! Reciprocal sine-variance tails give the moments and their
asymptotic scales for the shifted gamma remainder. -/

@[expose] public noncomputable section

open Filter MeasureTheory
open scoped Topology BigOperators

namespace NHBandPoisson.PlanarPoissonSample

def poissonSwitchBridgeSineVariancePowerTail (q N : ℕ) : ℝ :=
  ∑' k : ℕ, (poissonSwitchBridgeSineVariance (N+k))^q

theorem summable_poissonSwitchBridgeSineVariance_pow_tail {q : ℕ} (hq : 0 < q) (N : ℕ) :
    Summable (fun k : ℕ ↦ (poissonSwitchBridgeSineVariance (N+k))^q) := by
  let a := poissonSwitchVarianceRate/Real.pi^2
  let p : ℕ := 2*q-1
  have hp : 0 < p := by dsimp [p]; omega
  have he : p+1 = 2*q := by dsimp [p]; omega
  refine ((summable_reciprocal_power_succ_tail hp N).mul_left (a^q)).congr fun k ↦ ?_
  rw [poissonSwitchBridgeSineVariance_eq_div_sq]
  change a^q * (1/(((N+k:ℕ):ℝ)+1)^(p+1)) =
    (a/(((N+k:ℕ):ℝ)+1)^2)^q
  rw [div_pow a ((((N+k:ℕ):ℝ)+1)^2), ← pow_mul, he, mul_one_div]

theorem poissonSwitchBridgeSineVariancePowerTail_pos {q : ℕ} (hq : 0 < q) (N : ℕ) :
    0 < poissonSwitchBridgeSineVariancePowerTail q N := by
  have h := (summable_poissonSwitchBridgeSineVariance_pow_tail hq N).sum_le_tsum (Finset.range 1)
    (fun k _ ↦ pow_nonneg (poissonSwitchBridgeSineVariance_pos (N+k)).le _)
  simp only [Finset.sum_range_one,add_zero] at h
  exact (pow_pos (poissonSwitchBridgeSineVariance_pos N) _).trans_le h

theorem poissonSwitchBridgeEnergyOmittedMean_eq_first_powerTail (N : ℕ) :
    poissonSwitchBridgeEnergyOmittedMean N = poissonSwitchBridgeSineVariancePowerTail 1 N := by
  rw [poissonSwitchBridgeEnergyOmittedMean_eq_tsum]
  simp only [poissonSwitchBridgeSineVariancePowerTail,pow_one]

theorem poissonSwitchBridgeEnergyOmittedVariance_eq_twice_second_powerTail (N : ℕ) :
    poissonSwitchBridgeEnergyOmittedVariance N = 2*poissonSwitchBridgeSineVariancePowerTail 2 N := by
  rw [poissonSwitchBridgeEnergyOmittedVariance_eq_tsum]
  unfold poissonSwitchBridgeSineVariancePowerTail
  rw [tsum_mul_left]

theorem tendsto_scaled_poissonSwitchBridgeSineVariancePowerTail {q : ℕ} (hq : 0 < q) :
    Tendsto (fun N : ℕ ↦ (N:ℝ)^(2*q-1)*poissonSwitchBridgeSineVariancePowerTail q N) atTop
      (𝓝 ((poissonSwitchVarianceRate/Real.pi^2)^q/((2*q-1:ℕ):ℝ))) := by
  have h := tendsto_scaled_summation_tail_of_sineVariance_power_bounds hq (A := 1) (b := 0)
    zero_le_one le_rfl (D := fun k ↦ (poissonSwitchBridgeSineVariance k)^q)
    (fun _ ↦ by simp)
  simpa only [poissonSwitchBridgeSineVariancePowerTail,one_mul] using h

theorem sq_second_powerTail_le_first_mul_third_powerTail (N : ℕ) :
    (poissonSwitchBridgeSineVariancePowerTail 2 N)^2 ≤
      poissonSwitchBridgeSineVariancePowerTail 1 N * poissonSwitchBridgeSineVariancePowerTail 3 N := by
  let v (k : ℕ) := poissonSwitchBridgeSineVariance (N+k)
  let s (q M : ℕ) := ∑ k ∈ Finset.range M, (v k)^q
  have hS (q : ℕ) (hq : 0 < q) : Tendsto (s q) atTop (𝓝 (poissonSwitchBridgeSineVariancePowerTail q N)) :=
    (summable_poissonSwitchBridgeSineVariance_pow_tail hq N).hasSum.tendsto_sum_nat
  refine le_of_tendsto_of_tendsto ((hS 2 (by decide)).pow 2)
    ((hS 1 (by decide)).mul (hS 3 (by decide))) (Eventually.of_forall fun M ↦ ?_)
  have hv (k : ℕ) : 0 ≤ v k := (poissonSwitchBridgeSineVariance_pos (N+k)).le
  have hh := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range M) (fun k ↦ Real.sqrt (v k))
    (fun k ↦ Real.sqrt (v k)*v k)
  have h₁ (k : ℕ) : (Real.sqrt (v k))^2 = (v k)^1 := by rw [Real.sq_sqrt (hv k),pow_one]
  have h₂ (k : ℕ) : Real.sqrt (v k)*(Real.sqrt (v k)*v k) = (v k)^2 := by
    rw [← mul_assoc,← pow_two,Real.sq_sqrt (hv k),pow_two]
  have h₃ (k : ℕ) : (Real.sqrt (v k)*v k)^2 = (v k)^3 := by
    rw [mul_pow, Real.sq_sqrt (hv k)]; ring
  simp only [h₁,h₂,h₃] at hh
  exact hh

end NHBandPoisson.PlanarPoissonSample
