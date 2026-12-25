module

public import PeriodicBands.CoarseQuantileParameters
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Algebra.Order.Floor.Semiring

/-! # The M^(1/4) index range dominates all fixed block allocations -/

@[expose] public section
noncomputable section
open Filter
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4000000

theorem coarse_quantile_fractional_index_gap (r : ℕ) :
    ∀ᶠ M : ℕ in atTop,
      2 ≤ ⌈(M : ℝ) ^ (1 / 8 : ℝ)⌉₊ ∧
        (coarseQuantileIndex ⌈(M : ℝ) ^ (1 / 8 : ℝ)⌉₊ r : ℝ) ≤ (M : ℝ) ^ (1 / 4 : ℝ) := by
  have hGrow : Tendsto (fun M : ℕ => (M : ℝ) ^ (1 / 8 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 8)).comp tendsto_natCast_atTop_atTop
  have hTail := hGrow.eventually (eventually_ge_atTop (max 2 (52 * (13 : ℝ) ^ r)))
  filter_upwards [hTail, eventually_ge_atTop 1] with M hLarge hM
  let x := (M : ℝ) ^ (1 / 8 : ℝ)
  have hx2 : 2 ≤ x := (le_max_left _ _).trans hLarge
  have hx0 : 0 ≤ x := by linarith
  have hCeilLower : x ≤ (⌈x⌉₊ : ℝ) := Nat.le_ceil x
  have hCeil : 2 ≤ ⌈x⌉₊ := by exact_mod_cast (hx2.trans hCeilLower)
  refine ⟨hCeil, ?_⟩
  have hUpper := coarseQuantileIndex_upper hCeil r
  have hUpperR : (coarseQuantileIndex ⌈x⌉₊ r : ℝ) ≤ 26 * (13 : ℝ) ^ r * (⌈x⌉₊ : ℝ) := by
    exact_mod_cast hUpper
  have hCeilUpper : (⌈x⌉₊ : ℝ) ≤ x + 1 := (Nat.ceil_lt_add_one hx0).le
  have hConstant : 52 * (13 : ℝ) ^ r ≤ x := (le_max_right _ _).trans hLarge
  have hBound : (coarseQuantileIndex ⌈x⌉₊ r : ℝ) ≤ x * x := by
    calc
      _ ≤ 26 * (13 : ℝ) ^ r * (x + 1) := hUpperR.trans
        (mul_le_mul_of_nonneg_left hCeilUpper (by positivity))
      _ ≤ (52 * (13 : ℝ) ^ r) * x := by nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 13) r]
      _ ≤ x * x := mul_le_mul_of_nonneg_right hConstant hx0
  have hMR : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  have hPow : (M : ℝ) ^ (1 / 4 : ℝ) = x * x := by
    simpa only [show (1 / 8 : ℝ) + 1 / 8 = 1 / 4 by norm_num, x] using
      Real.rpow_add hMR (1 / 8 : ℝ) (1 / 8 : ℝ)
  exact hBound.trans_eq hPow.symm

end PeriodicBands
