module

public import PeriodicBands.OriginalPivotInverseBounds
public import PeriodicBands.SchurQuantilePowerBounds

/-! # Passing between original lower quantiles and inverse power bounds -/

@[expose] public section
noncomputable section
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 5000000

theorem inverse_quantile_power_bound_of_original_lower {w : ℕ}
    (A : Matrix (Fin w) (Fin w) ℂ) (hA : IsUnit A)
    {q₀ M d : ℕ} (hq₀ : 0 < q₀) (hwM : w ≤ M) (hd : 1 ≤ d)
    {c K H : ℝ} (hc : 0 < c) (hK : 1 ≤ K) (hKc : 1 / c ≤ K) (hH : 1 ≤ H)
    (hLower : ∀ j : Fin w, q₀ ≤ j.val → c * j.val / w ≤ matrixSingularValues A (w - j.val - 1)) :
    MatrixQuantileBound M q₀ K H d A⁻¹ := by
  intro q hq₀q hqM
  have hq : 0 < q := lt_of_lt_of_le hq₀ hq₀q
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hK0 : 0 ≤ K := by linarith
  have hH0 : 0 ≤ H := by linarith
  by_cases hqw : q < w
  · let j : Fin w := ⟨q, hqw⟩
    have hUpper := square_inverse_quantile_upper_of_lower A hA j hq hc (hLower j hq₀q)
    have hWM : (w : ℝ) ≤ M := by exact_mod_cast hwM
    have hRatio : (1 : ℝ) ≤ (M : ℝ) / q := (le_div_iff₀ hqR).mpr
      (by simpa using (show (q : ℝ) ≤ M by exact_mod_cast hqM))
    have hPow : (M : ℝ) / q ≤ ((M : ℝ) / q) ^ d := by
      simpa only [pow_one] using pow_le_pow_right₀ hRatio hd
    calc
      matrixSingularValues A⁻¹ q ≤ (w : ℝ) / (c * q) := hUpper
      _ = (1 / c) * ((w : ℝ) / q) := by ring
      _ ≤ K * ((M : ℝ) / q) := mul_le_mul hKc
        (div_le_div_of_nonneg_right hWM hqR.le) (by positivity) hK0
      _ ≤ (K * H ^ d) * ((M : ℝ) / q) ^ d :=
        mul_le_mul (le_mul_of_one_le_right hK0 (one_le_pow₀ hH)) hPow
          (by positivity) (by positivity)
  · have hZero : matrixSingularValues A⁻¹ q = 0 :=
      A⁻¹.toEuclideanLin.singularValues_of_finrank_le (by simpa using le_of_not_gt hqw)
    rw [hZero]
    positivity

theorem matrix_original_quantile_lower_of_inverse_power {ι : Type*}
    [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ) (hA : IsUnit A)
    {q₀ d : ℕ} {K H : ℝ} (hK : 0 < K) (hH : 0 < H)
    (hInverse : MatrixQuantileBound (Fintype.card ι) q₀ K H d A⁻¹)
    (j : Fin (Fintype.card ι)) (hj₀ : q₀ ≤ j.val) (hj : 0 < j.val) :
    (1 / (K * H ^ d)) * ((j.val : ℝ) / Fintype.card ι) ^ d ≤
      matrixSingularValues A (Fintype.card ι - j.val - 1) := by
  have hjR : (0 : ℝ) < j.val := by exact_mod_cast hj
  have hMR : (0 : ℝ) < Fintype.card ι := by exact_mod_cast (show 0 < Fintype.card ι by omega)
  have hBound := hInverse j.val hj₀ (Nat.le_of_lt j.isLt)
  have hPos : 0 < K * H ^ d * ((Fintype.card ι : ℝ) / j.val) ^ d := by positivity
  calc
    _ = 1 / (K * H ^ d * ((Fintype.card ι : ℝ) / j.val) ^ d) := by
      field_simp
      rw [← mul_pow]
      field_simp
      simp only [one_pow]
    _ ≤ _ := matrix_singular_quantile_lower_of_inverse_upper A hA j hPos hBound

end PeriodicBands
