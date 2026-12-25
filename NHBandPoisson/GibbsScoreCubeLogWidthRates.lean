module

public import NHBandPoisson.GibbsPrefixTail

/-! A logarithmic score cutoff makes the cubic, linear, and exterior errors
vanish when the ring length is little-o of the square root of width divided
by the three-halves power of its logarithm. -/

@[expose] public noncomputable section

open Filter
open scoped Topology

namespace NHBandPoisson

set_option maxHeartbeats 7300000 in
theorem scoreCubeRates_of_logWidth {δ L : ℝ} (hδ : 0 < δ) (hL : 0 ≤ L)
    (ℓ : ℕ → ℕ) (W : ℕ → ℝ) (hW : ∀ n, Real.exp 1 ≤ W n)
    (hScale : Tendsto (fun n ↦ (ℓ n:ℝ)*(Real.sqrt (Real.log (W n)))^3/Real.sqrt (W n))
      atTop (𝓝 0)) :
    let u (n : ℕ) := 2*Real.log (W n)
    let r (n : ℕ) := gibbsIncrementRadius δ (W n) L (u n)
    (∀ n, 0 ≤ u n) ∧
      Tendsto (fun n ↦ W n*(ℓ n:ℝ)*(r n)^3) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ (ℓ n:ℝ)*r n) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ 2*(ℓ n:ℝ)*Real.exp (-(u n))) atTop (𝓝 0) := by
  intro u r
  let C := (1000/δ)*(2*L+Real.sqrt 56)
  let s (n : ℕ) := Real.sqrt (Real.log (W n))
  let t (n : ℕ) := Real.sqrt (W n)
  have hC : 0 ≤ C := by unfold C; positivity
  have hW₁ (n : ℕ) : 1 ≤ W n := (Real.one_le_exp (by norm_num)).trans (hW n)
  have hWp (n : ℕ) : 0 < W n := zero_lt_one.trans_le (hW₁ n)
  have hLog (n : ℕ) : 1 ≤ Real.log (W n) := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos _) (hW n)
  have hu (n : ℕ) : 0 ≤ u n := by
    change 0 ≤ 2*Real.log (W n)
    linarith [hLog n]
  have hs (n : ℕ) : 1 ≤ s n := by
    unfold s
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (hLog n)
  have ht (n : ℕ) : 1 ≤ t n := by
    unfold t
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (hW₁ n)
  have hT (n : ℕ) : 0 < t n := zero_lt_one.trans_le (ht n)
  have hT2 (n : ℕ) : (t n)^2 = W n := Real.sq_sqrt (hWp n).le
  have hR₀ (n : ℕ) : 0 ≤ r n := by
    unfold r gibbsIncrementRadius
    positivity [hWp n,hu n]
  have hUB (n : ℕ) : r n ≤ C*s n/t n := by
    have hSqrt : Real.sqrt (28*u n/W n) = Real.sqrt 56*s n/t n := by
      change Real.sqrt (28*(2*Real.log (W n))/W n) = _
      rw [show 28*(2*Real.log (W n)) = 56*Real.log (W n) by ring,
        Real.sqrt_div (mul_nonneg (by norm_num) ((zero_le_one.trans (hLog n)))),
        Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 56)]
    have hA : 2*L/W n ≤ 2*L*s n/t n := by
      rw [← hT2]
      calc
        _ ≤ 2*L/t n := div_le_div_of_nonneg_left (by positivity) (hT n)
          (by nlinarith [sq_nonneg (t n-1),ht n])
        _ ≤ _ := div_le_div_of_nonneg_right (le_mul_of_one_le_right (by positivity) (hs n)) (hT n).le
    have h := mul_le_mul_of_nonneg_left (add_le_add hA hSqrt.le) (by positivity : 0 ≤ 1000/δ)
    have hEq : r n = (1000/δ)*(2*L/W n+Real.sqrt (28*u n/W n)) := by
      unfold r gibbsIncrementRadius
      ring
    rw [hEq]
    exact h.trans_eq (by unfold C; ring)
  have hS : Tendsto (fun n ↦ (ℓ n:ℝ)*(s n)^3/t n) atTop (𝓝 0) := hScale
  refine ⟨hu,?_,?_,?_⟩
  · have hRate := hS.const_mul (C^3)
    rw [mul_zero] at hRate
    refine squeeze_zero (fun n ↦ by positivity [hWp n,hR₀ n]) (fun n ↦ ?_) hRate
    have h := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hR₀ n) (hUB n) 3)
      (show 0 ≤ W n*(ℓ n:ℝ) by positivity [hWp n])
    refine h.trans_eq ?_
    rw [← hT2,div_pow]
    field_simp [(hT n).ne']
  · have hRate := hS.const_mul C
    rw [mul_zero] at hRate
    refine squeeze_zero (fun n ↦ by positivity [hR₀ n]) (fun n ↦ ?_) hRate
    have hPow : s n ≤ (s n)^3 := by
      simpa only [pow_one] using pow_le_pow_right₀ (hs n) (by decide : (1:ℕ) ≤ 3)
    have h' := mul_le_mul_of_nonneg_left
      ((hUB n).trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hPow hC) (hT n).le))
      (Nat.cast_nonneg (ℓ n))
    exact h'.trans_eq (by ring)
  · have hRate := hS.const_mul 2
    rw [mul_zero] at hRate
    refine squeeze_zero (fun n ↦ by positivity) (fun n ↦ ?_) hRate
    have hW2 : t n ≤ (W n)^2 := by
      rw [← hT2,← pow_mul]
      simpa only [pow_one] using pow_le_pow_right₀ (ht n) (by decide : (1:ℕ) ≤ 2*2)
    have hExp : Real.exp (-(u n)) = ((W n)^2)⁻¹ := by
      change Real.exp (-(2*Real.log (W n))) = _
      rw [Real.exp_neg,show (2:ℝ) = ((2:ℕ):ℝ) by norm_num,Real.exp_nat_mul,Real.exp_log (hWp n)]
    have hInv : ((W n)^2)⁻¹ ≤ 1/t n := by
      rw [← one_div]
      exact div_le_div_of_nonneg_left zero_le_one (hT n) hW2
    have hPow : 1 ≤ (s n)^3 := one_le_pow₀ (hs n)
    have h' := mul_le_mul_of_nonneg_left
      (hInv.trans (div_le_div_of_nonneg_right hPow (hT n).le))
      (show 0 ≤ 2*(ℓ n:ℝ) by positivity)
    rw [hExp]
    exact h'.trans_eq (by ring)

end NHBandPoisson
