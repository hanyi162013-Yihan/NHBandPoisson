module

public import NHBandPoisson.PoissonSwitchBridgeEnergyRemainderVariance
public import NHBandPoisson.ReciprocalPowerTail

/-! A sequence bounded between a power of the sine variances and
an asymptotically equivalent lower bound has the same tail asymptotic. -/

@[expose] public noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace NHBandPoisson.PlanarPoissonSample

theorem tendsto_poissonSwitchBridgeSineVariance :
    Tendsto poissonSwitchBridgeSineVariance atTop (𝓝 0) := by
  let a := poissonSwitchVarianceRate/Real.pi^2
  have h := (tendsto_one_div_add_atTop_nhds_zero_nat :
    Tendsto (fun n : ℕ ↦ (1:ℝ)/((n:ℝ)+1)) atTop (𝓝 0)).pow 2
  refine (show Tendsto (fun n : ℕ ↦ a*((1:ℝ)/((n:ℝ)+1))^2)
    atTop (𝓝 0) by simpa using h.const_mul a).congr fun n ↦ ?_
  rw [poissonSwitchBridgeSineVariance_eq_div_sq, div_pow, one_pow, mul_one_div]

theorem tendsto_scaled_summation_tail_of_sineVariance_power_bounds
    {q : ℕ} (hq : 0 < q) {A b : ℝ} (hA : 0 ≤ A) (hb : 0 ≤ b) {D : ℕ → ℝ}
    (hD : ∀ k, A*(poissonSwitchBridgeSineVariance k)^q/(1+b*poissonSwitchBridgeSineVariance k) ≤ D k ∧
      D k ≤ A*(poissonSwitchBridgeSineVariance k)^q) :
    Tendsto (fun N : ℕ ↦ (N:ℝ)^(2*q-1) * ∑' k : ℕ, D (N+k)) atTop
      (𝓝 (A*(poissonSwitchVarianceRate/Real.pi^2)^q / ((2*q-1:ℕ):ℝ))) := by
  let a := poissonSwitchVarianceRate/Real.pi^2
  let v := poissonSwitchBridgeSineVariance
  let p : ℕ := 2*q-1
  let C := A*a^q
  let r (N k : ℕ) := 1/(((N+k:ℕ):ℝ)+1)^(p+1)
  let S (N : ℕ) := C*((N:ℝ)^p * ∑' k : ℕ, r N k)
  have hp : 0 < p := by dsimp [p]; omega
  have hp₁ : p+1 = 2*q := by dsimp [p]; omega
  have ha : 0 < a := div_pos poissonSwitchVarianceRate_pos (sq_pos_of_pos Real.pi_pos)
  have hv (k : ℕ) : v k = a/((k:ℝ)+1)^2 := poissonSwitchBridgeSineVariance_eq_div_sq k
  have hV₀ (k : ℕ) : 0 ≤ v k := (poissonSwitchBridgeSineVariance_pos k).le
  have hTerm (N k : ℕ) : A*(v (N+k))^q = C*r N k := by
    rw [hv]
    unfold C r
    rw [div_pow, ← pow_mul, hp₁, mul_one_div, ← mul_div_assoc]
  have hV (N k : ℕ) : v (N+k) ≤ v N := by
    rw [hv, hv]
    have hNk : (N:ℝ)+1 ≤ ((N+k:ℕ):ℝ)+1 := by push_cast; linarith [Nat.cast_nonneg (α:=ℝ) k]
    exact div_le_div_of_nonneg_left ha.le (by positivity) (pow_le_pow_left₀ (by positivity) hNk _)
  have hPos (k : ℕ) : 0 < 1+b*v k :=
    add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hb (hV₀ k))
  have hS : Tendsto S atTop (𝓝 (C/(p:ℝ))) := by
    simpa only [S, r, mul_one_div] using (tendsto_pow_mul_reciprocal_power_succ_tail hp).const_mul C
  have hDen : Tendsto (fun N ↦ 1+b*v N) atTop (𝓝 1) := by
    simpa using (tendsto_poissonSwitchBridgeSineVariance.const_mul b).const_add 1
  have hLow : Tendsto (fun N ↦ S N/(1+b*v N)) atTop (𝓝 (C/(p:ℝ))) := by
    have h := (hS.div hDen one_ne_zero).congr (f₂ := fun N ↦ S N/(1+b*v N)) (fun _ ↦ rfl)
    simpa only [div_one] using h
  have hBounds (N : ℕ) :
      C/(1+b*v N) * (∑' k : ℕ, r N k) ≤ ∑' k : ℕ, D (N+k) ∧
        (∑' k : ℕ, D (N+k)) ≤ C*(∑' k : ℕ, r N k) := by
    have hR : Summable (r N) := summable_reciprocal_power_succ_tail hp N
    have hLe (k : ℕ) : D (N+k) ≤ C*r N k := (hD (N+k)).2.trans_eq (hTerm N k)
    have h₀ (k : ℕ) : 0 ≤ D (N+k) :=
      (div_nonneg (mul_nonneg hA (pow_nonneg (hV₀ (N+k)) _)) (hPos _).le).trans (hD (N+k)).1
    have hSum := (hR.mul_left C).of_nonneg_of_le h₀ hLe
    have hGe (k : ℕ) : C/(1+b*v N)*r N k ≤ D (N+k) := by
      calc
        _ = A*(v (N+k))^q/(1+b*v N) := by rw [div_mul_eq_mul_div, ← hTerm]
        _ ≤ A*(v (N+k))^q/(1+b*v (N+k)) :=
          div_le_div_of_nonneg_left (mul_nonneg hA (pow_nonneg (hV₀ (N+k)) _)) (hPos _)
            (add_le_add_right (mul_le_mul_of_nonneg_left (hV N k) hb) 1)
        _ ≤ _ := (hD (N+k)).1
    have h₁ := (hR.mul_left (C/(1+b*v N))).tsum_le_tsum hGe hSum
    have h₂ := hSum.tsum_le_tsum hLe (hR.mul_left C)
    rw [tsum_mul_left] at h₁ h₂
    exact ⟨h₁,h₂⟩
  change Tendsto (fun N : ℕ ↦ (N:ℝ)^p * ∑' k : ℕ, D (N+k)) atTop (𝓝 (C/(p:ℝ)))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hLow hS ?_ ?_
  · intro N
    exact (show S N/(1+b*v N) =
      (N:ℝ)^p*(C/(1+b*v N)*(∑' k : ℕ, r N k)) by unfold S; ring).le.trans
      (mul_le_mul_of_nonneg_left (hBounds N).1 (by positivity))
  · intro N
    exact (mul_le_mul_of_nonneg_left (hBounds N).2 (show 0 ≤ (N:ℝ)^p by positivity)).trans_eq
      (by unfold S; ring)

end NHBandPoisson.PlanarPoissonSample
