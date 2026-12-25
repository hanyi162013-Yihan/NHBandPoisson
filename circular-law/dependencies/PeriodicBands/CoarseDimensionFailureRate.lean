module

public import PeriodicBands.CoarsePolynomialInvertibility

/-! # Expressing the fixed-block failure budgets in the full dimension M=r*w -/

@[expose] public section
noncomputable section
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4000000

theorem coarseLeastSingularRate_dimension {r w : ℕ} (hr : 0 < r) (hw : 0 < w) :
    coarseLeastSingularRate w ≤ Real.sqrt (r : ℝ) * coarseLeastSingularRate (r * w) := by
  have hrR : (0 : ℝ) < r := by exact_mod_cast hr
  have hwR : (0 : ℝ) < w := by exact_mod_cast hw
  have hw1 : (1 : ℝ) ≤ w := by exact_mod_cast hw
  have hWidth : w ≤ r * w := by nlinarith [Nat.succ_le_of_lt hr]
  have hWidthR : (w : ℝ) ≤ (r * w : ℕ) := by exact_mod_cast hWidth
  have hLog : 1 + Real.log (w : ℝ) ≤ 1 + Real.log (r * w : ℕ) := by
    linarith [Real.log_le_log hwR hWidthR]
  have hLog0 : 0 ≤ 1 + Real.log (w : ℝ) := by linarith [Real.log_nonneg hw1]
  have hLogM0 : 0 ≤ 1 + Real.log (r * w : ℕ) := hLog0.trans hLog
  have hBound : coarseLeastSingularRate w ≤
      (1 + Real.log (r * w : ℕ)) * Real.sqrt ((1 + Real.log (r * w : ℕ)) / w) :=
    mul_le_mul hLog (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hLog hwR.le))
      (Real.sqrt_nonneg _) hLogM0
  apply hBound.trans_eq
  have hRatio : (1 + Real.log (r * w : ℕ)) / (w : ℝ) =
      (r : ℝ) * ((1 + Real.log (r * w : ℕ)) / (r * w : ℕ)) := by
    push_cast
    field_simp
  rw [hRatio, Real.sqrt_mul hrR.le]
  dsimp only [coarseLeastSingularRate]
  ring

theorem coarse_polynomial_failure_dimension {r w : ℕ} (hr : 0 < r) (hw : 0 < w) (B C : ℝ) :
    2 * (r : ℝ) ^ 2 * (B + C ^ 2) / (w : ℝ) ^ 3 =
      2 * (r : ℝ) ^ 5 * (B + C ^ 2) / ((r * w : ℕ) : ℝ) ^ 3 := by
  have hrR : (0 : ℝ) < r := by exact_mod_cast hr
  have hwR : (0 : ℝ) < w := by exact_mod_cast hw
  push_cast
  field_simp

theorem coarseLeastSingularRate_comparable {A w M : ℕ} (hw : 0 < w)
    (hwM : w ≤ M) (hAspect : M ≤ A * w) :
    coarseLeastSingularRate w ≤ Real.sqrt (A : ℝ) * coarseLeastSingularRate M := by
  have hwR : (0 : ℝ) < w := by exact_mod_cast hw
  have hMR : (0 : ℝ) < M := by exact_mod_cast (hw.trans_le hwM)
  have hw1 : (1 : ℝ) ≤ w := by exact_mod_cast hw
  have hwMR : (w : ℝ) ≤ M := by exact_mod_cast hwM
  have hAspectR : (M : ℝ) ≤ A * (w : ℝ) := by exact_mod_cast hAspect
  have hLog : 1 + Real.log (w : ℝ) ≤ 1 + Real.log (M : ℝ) := by
    linarith [Real.log_le_log hwR hwMR]
  have hLog0 : 0 ≤ 1 + Real.log (w : ℝ) := by linarith [Real.log_nonneg hw1]
  have hLogM0 : 0 ≤ 1 + Real.log (M : ℝ) := hLog0.trans hLog
  have hFirst : coarseLeastSingularRate w ≤
      (1 + Real.log (M : ℝ)) * Real.sqrt ((1 + Real.log (M : ℝ)) / w) :=
    mul_le_mul hLog (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hLog hwR.le))
      (Real.sqrt_nonneg _) hLogM0
  have hRatio : (1 + Real.log (M : ℝ)) / (w : ℝ) ≤
      (A : ℝ) * ((1 + Real.log (M : ℝ)) / M) := by
    rw [← mul_div_assoc]
    apply (div_le_div_iff₀ hwR hMR).mpr
    have h := mul_le_mul_of_nonneg_left hAspectR hLogM0
    nlinarith
  apply hFirst.trans
  calc
    _ ≤ (1 + Real.log (M : ℝ)) * Real.sqrt ((A : ℝ) * ((1 + Real.log (M : ℝ)) / M)) :=
      mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hRatio) hLogM0
    _ = _ := by rw [Real.sqrt_mul (Nat.cast_nonneg A)]; dsimp only [coarseLeastSingularRate]; ring

theorem coarseLeastSingularRate_paper_form {M : ℕ} (hM : 0 < M) :
    coarseLeastSingularRate M =
      Real.log (Real.exp 1 * M) ^ (3 / 2 : ℝ) / Real.sqrt (M : ℝ) := by
  have hMR : (0 : ℝ) < M := by exact_mod_cast hM
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hLog : 0 ≤ Real.log (M : ℝ) := Real.log_nonneg hM1
  have hL : 0 < 1 + Real.log (M : ℝ) := by linarith
  have hPow : (1 + Real.log (M : ℝ)) ^ (3 / 2 : ℝ) =
      (1 + Real.log (M : ℝ)) * Real.sqrt (1 + Real.log (M : ℝ)) := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hL,
      Real.rpow_one, ← Real.sqrt_eq_rpow]
  rw [Real.log_mul (Real.exp_pos 1).ne' hMR.ne', Real.log_exp, hPow]
  dsimp only [coarseLeastSingularRate]
  rw [Real.sqrt_div (by linarith : 0 ≤ 1 + Real.log (M : ℝ))]
  ring

end PeriodicBands
