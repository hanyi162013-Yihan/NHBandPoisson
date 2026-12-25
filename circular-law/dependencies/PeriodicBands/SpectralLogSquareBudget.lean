module

public import PeriodicBands.PowerQuantileLogSquare

/-! # C.10 success implies a uniform mean squared negative-log bound

Discarding the bottom ceil(sqrt M) indices still suffices. The polynomial
least-singular estimate pays for them with a uniform constant. The remaining
power quantiles use only H0^2. This strengthens the estimate needed in C.11.
-/

@[expose] public section
noncomputable section
open scoped BigOperators
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 5000000

theorem negativeLog_le_polynomial_floor {M : ℕ} (hM : 1 ≤ M) (a : ℕ)
    {s : ℝ} (hLower : 1 / (M : ℝ) ^ a ≤ s) : negativeLog s ≤ a * Real.log M := by
  have hMR : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hMP : (0 : ℝ) < M := by linarith
  apply negativeLog_le_of_lower (by positivity : 0 < 1 / (M : ℝ) ^ a) hLower
    (mul_nonneg (Nat.cast_nonneg a) (Real.log_nonneg hMR))
  rw [Real.log_div one_ne_zero (pow_pos hMP a).ne', Real.log_one, Real.log_pow]
  ring_nf
  exact le_rfl

theorem negativeLog_le_power_quantile {M j d : ℕ} (hj : 0 < j) (hjM : j ≤ M)
    {K H s : ℝ} (hK : 1 ≤ K) (hH : 1 ≤ H)
    (hLower : (1 / (K * H ^ d)) * ((j : ℝ) / M) ^ d ≤ s) :
    negativeLog s ≤ Real.log K + d * Real.log H + d * Real.log ((M : ℝ) / j) := by
  have hjR : (0 : ℝ) < j := by exact_mod_cast hj
  have hMR : (0 : ℝ) < M := by exact_mod_cast (lt_of_lt_of_le hj hjM)
  have hKR : 0 < K := by linarith
  have hHR : 0 < H := by linarith
  have hRatio : 1 ≤ (M : ℝ) / j := (one_le_div hjR).mpr (by exact_mod_cast hjM)
  have hNonneg : 0 ≤ Real.log K + d * Real.log H + d * Real.log ((M : ℝ) / j) := by
    positivity [Real.log_nonneg hK, Real.log_nonneg hH, Real.log_nonneg hRatio]
  apply negativeLog_le_of_lower (by positivity : 0 < (1 / (K * H ^ d)) * ((j : ℝ) / M) ^ d) hLower hNonneg
  rw [Real.log_mul (by positivity) (by positivity),
    Real.log_div one_ne_zero (by positivity), Real.log_one,
    Real.log_mul hKR.ne' (pow_pos hHR d).ne', Real.log_pow, Real.log_pow,
    Real.log_div hjR.ne' hMR.ne', Real.log_div hMR.ne' hjR.ne']
  ring_nf
  exact le_rfl

theorem spectral_mean_negative_log_square_bound
    {M : ℕ} (hM : 1 ≤ M) (a d : ℕ) (s : ℕ → ℝ) {K H : ℝ}
    (hK : 1 ≤ K) (hH : 1 ≤ H)
    (hLeast : ∀ j < M, 1 / (M : ℝ) ^ a ≤ s j)
    (hQuant : ∀ j < M, Real.sqrt M ≤ (j : ℝ) →
      (1 / (K * H ^ d)) * ((j : ℝ) / M) ^ d ≤ s j) :
    (∑ j ∈ Finset.range M, negativeLog (s j) ^ 2) / M ≤
      32 * (a : ℝ) ^ 2 + 3 * Real.log K ^ 2 + 3 * (d : ℝ) ^ 2 * H ^ 2 + 96 * (d : ℝ) ^ 2 := by
  have hMR : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hMP : (0 : ℝ) < M := by linarith
  have hSqrt : 1 ≤ Real.sqrt (M : ℝ) := by simpa using Real.sqrt_le_sqrt hMR
  have hSq := Real.sq_sqrt (show (0 : ℝ) ≤ M by positivity)
  have hSqrtM : Real.sqrt (M : ℝ) ≤ M := by nlinarith
  let q := ⌈Real.sqrt (M : ℝ)⌉₊
  have hq : q ≤ M := Nat.ceil_le.mpr hSqrtM
  have hqPos : 0 < q := Nat.ceil_pos.mpr (by linarith)
  have hqReal : (q : ℝ) ≤ 2 * Real.sqrt M := by
    have h := Nat.ceil_lt_add_one (Real.sqrt_nonneg (M : ℝ))
    dsimp only [q]
    linarith
  have hSum := power_quantile_log_square_sum_bound hq hqPos (fun j => negativeLog (s j))
    (mul_nonneg (Nat.cast_nonneg a) (Real.log_nonneg hMR)) (Real.log_nonneg hK)
    (Nat.cast_nonneg d) hH (fun j _ => negativeLog_nonneg (s j))
    (fun j hj _ => negativeLog_le_polynomial_floor hM a (hLeast j hj))
    (by
      intro j hj hjq
      have hqSqrt : Real.sqrt (M : ℝ) ≤ (j : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast hjq)
      exact negativeLog_le_power_quantile (by omega) hj.le hK hH (hQuant j hj hqSqrt))
  have hLow : (q : ℝ) * ((a : ℝ) * Real.log M) ^ 2 ≤ 32 * (a : ℝ) ^ 2 * M := by
    have hProduct := mul_le_mul hqReal (log_square_le_sixteen_sqrt hMR)
      (sq_nonneg (Real.log (M : ℝ))) (by positivity : 0 ≤ 2 * Real.sqrt (M : ℝ))
    have hScaled := mul_le_mul_of_nonneg_left hProduct (sq_nonneg (a : ℝ))
    nlinarith
  apply (div_le_iff₀ hMP).mpr
  nlinarith

end PeriodicBands
