module

public import NHBandPoisson.GibbsPrefixTail
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! A concrete score cutoff under ring length o(width^(1/3))
makes all the nonlinear-to-quadratic comparison errors vanish. -/

@[expose] public noncomputable section

open Filter
open scoped Topology

namespace NHBandPoisson

set_option maxHeartbeats 7300000 in
theorem scoreCubeRates_of_thirdPowerWidth {δ L : ℝ} (hδ : 0 < δ) (hL : 0 ≤ L)
    (ℓ : ℕ → ℕ) (W : ℕ → ℝ) (hW : ∀ n, 1 ≤ W n) (hWidth : Tendsto W atTop atTop)
    (hScale : Tendsto (fun n ↦ (ℓ n:ℝ)/(W n)^((1:ℝ)/3)) atTop (𝓝 0)) :
    let u (n : ℕ) := (W n)^((1:ℝ)/9)
    let r (n : ℕ) := gibbsIncrementRadius δ (W n) L (u n)
    (∀ n, 0 ≤ u n) ∧
      Tendsto (fun n ↦ W n*(ℓ n:ℝ)*(r n)^3) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ (ℓ n:ℝ)*r n) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ 2*(ℓ n:ℝ)*Real.exp (-(u n))) atTop (𝓝 0) := by
  intro u r
  let C := (1000/δ)*(2*L+Real.sqrt 28)
  have hC : 0 ≤ C := by unfold C; positivity
  have hWp (n : ℕ) : 0 < W n := zero_lt_one.trans_le (hW n)
  have hu₁ (n : ℕ) : 1 ≤ u n := Real.one_le_rpow (hW n) (by norm_num)
  have hu (n : ℕ) : 0 < u n := zero_lt_one.trans_le (hu₁ n)
  have hPow (n m : ℕ) : (u n)^m = (W n)^((m:ℝ)/9) := by
    unfold u
    rw [← Real.rpow_natCast,← Real.rpow_mul (hWp n).le]
    congr 1
    ring
  have h9 (n : ℕ) : (u n)^9 = W n := by rw [hPow]; norm_num
  have h3 (n : ℕ) : (u n)^3 = (W n)^((1:ℝ)/3) := by rw [hPow]; norm_num
  have hU : Tendsto u atTop atTop := (tendsto_rpow_atTop (by norm_num : 0 < (1:ℝ)/9)).comp hWidth
  have hS : Tendsto (fun n ↦ (ℓ n:ℝ)/(u n)^3) atTop (𝓝 0) := by
    simp_rw [h3]
    exact hScale
  have hR₀ (n : ℕ) : 0 ≤ r n := by
    unfold r gibbsIncrementRadius
    positivity [hWp n,hu n]
  have hUB (n : ℕ) : r n ≤ C/(u n)^4 := by
    let t := u n
    have ht : 0 < t := hu n
    have ht₁ : 1 ≤ t := hu₁ n
    have hSqrt : Real.sqrt (28*t/W n) = Real.sqrt 28/t^4 := by
      apply (sq_eq_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
      rw [Real.sq_sqrt (by positivity [hWp n]),div_pow,Real.sq_sqrt (by norm_num),← h9]
      change 28*t/t^9 = 28/(t^4)^2
      field_simp [ht.ne']
    have hA : 2*L/W n ≤ 2*L/t^4 := by
      rw [← h9]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity)
        (pow_le_pow_right₀ ht₁ (by decide : (4:ℕ) ≤ 9))
    have h := mul_le_mul_of_nonneg_left (add_le_add hA hSqrt.le) (by positivity : 0 ≤ 1000/δ)
    have hEq : r n = (1000/δ)*(2*L/W n+Real.sqrt (28*t/W n)) := by
      unfold r gibbsIncrementRadius
      change _ = (1000/δ)*(2*L/W n+Real.sqrt (28*(u n)/W n))
      ring
    rw [hEq]
    exact h.trans_eq (by unfold C; ring)
  refine ⟨fun n ↦ (hu n).le,?_,?_,?_⟩
  · have hRate := hS.const_mul (C^3)
    rw [mul_zero] at hRate
    refine squeeze_zero (fun n ↦ by positivity [hWp n,hR₀ n]) (fun n ↦ ?_) hRate
    have h := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hR₀ n) (hUB n) 3)
      (show 0 ≤ W n*(ℓ n:ℝ) by positivity [hWp n])
    refine h.trans_eq ?_
    rw [← h9,div_pow]
    field_simp [(hu n).ne']
  · have hRate := hS.const_mul C
    rw [mul_zero] at hRate
    refine squeeze_zero (fun n ↦ by positivity [hR₀ n]) (fun n ↦ ?_) hRate
    have hPow : (u n)^3 ≤ (u n)^4 := pow_le_pow_right₀ (hu₁ n) (by decide)
    have hCu := (hUB n).trans (div_le_div_of_nonneg_left hC (by positivity [hu n]) hPow)
    exact (mul_le_mul_of_nonneg_left hCu (Nat.cast_nonneg _)).trans_eq (by ring)
  · have hSmall := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 3).comp hU
    have h := (hS.mul hSmall).const_mul 2
    rw [mul_zero,mul_zero] at h
    refine h.congr fun n ↦ ?_
    change 2*((ℓ n:ℝ)/(u n)^3*((u n)^3*Real.exp (-(u n)))) =
      2*(ℓ n:ℝ)*Real.exp (-(u n))
    field_simp [(hu n).ne']

end NHBandPoisson
