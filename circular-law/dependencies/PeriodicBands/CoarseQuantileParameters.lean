module

public import PeriodicBands.MatrixQuantileBoundMonotonicity

/-! # Fixed finite-block quantile constants and index allocation -/

@[expose] public section
noncomputable section
namespace PeriodicBands

def coarseQuantileIndex (q₀ : ℕ) : ℕ → ℕ
  | 0 => q₀
  | r + 1 => max 26 (13 * coarseQuantileIndex q₀ r)

theorem coarseQuantileIndex_ge (q₀ r : ℕ) : q₀ ≤ coarseQuantileIndex q₀ r := by
  induction r with
  | zero => exact le_rfl
  | succ r ih =>
      have h := le_max_right 26 (13 * coarseQuantileIndex q₀ r)
      change q₀ ≤ max 26 (13 * coarseQuantileIndex q₀ r)
      omega

def coarsePowerQuantileConstant (c : ℝ) : ℕ → ℝ
  | 0 => max 1 (1 / c)
  | r + 1 => 5 * coarsePowerQuantileConstant c r ^ 5 * (26 : ℝ) ^ (5 ^ (r + 1))

theorem coarsePowerQuantileConstant_bounds (c : ℝ) (r : ℕ) :
    1 ≤ coarsePowerQuantileConstant c r ∧ 1 / c ≤ coarsePowerQuantileConstant c r := by
  induction r with
  | zero => exact ⟨le_max_left _ _, le_max_right _ _⟩
  | succ r ih =>
      have h := schur_quantile_power_constant_ge ih.1 (5 ^ r)
      have hdEq : 5 * 5 ^ r = 5 ^ (r + 1) := by rw [pow_succ]; omega
      rw [hdEq] at h
      exact ⟨ih.1.trans h, ih.2.trans h⟩

theorem coarseQuantileIndex_upper {q₀ : ℕ} (hq₀ : 2 ≤ q₀) (r : ℕ) :
    coarseQuantileIndex q₀ r ≤ 26 * 13 ^ r * q₀ := by
  induction r with
  | zero => simp only [coarseQuantileIndex, pow_zero, mul_one]; omega
  | succ r ih =>
      change max 26 (13 * coarseQuantileIndex q₀ r) ≤ 26 * 13 ^ (r + 1) * q₀
      apply max_le
      · have hPow : 1 ≤ 13 ^ (r + 1) := Nat.one_le_pow _ _ (by omega)
        nlinarith
      · rw [pow_succ]
        nlinarith

end PeriodicBands
