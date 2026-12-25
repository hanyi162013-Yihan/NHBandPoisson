module

public import PeriodicBands.RecurrenceDenseTileGeometry
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Tactic

/-! # At fixed aspect one fixed number of balanced interior tiles works for every bulk-sector completion -/

@[expose] public section
noncomputable section
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3000000

def completionInteriorTileCount (η : ℝ) (L : ℕ) : ℕ := ⌈((L : ℝ) + 1) / η⌉₊ + 1

theorem completion_interior_tile_count_pos (η : ℝ) (L : ℕ) : 0 < completionInteriorTileCount η L := Nat.succ_pos _

theorem completion_interior_tile_count_scale {η : ℝ} (hη : 0 < η) (L : ℕ) :
    (L : ℝ) + 1 ≤ η * completionInteriorTileCount η L := by
  have hCeil := Nat.le_ceil (((L : ℝ) + 1) / η)
  have hMul := mul_le_mul_of_nonneg_left hCeil hη.le
  rw [mul_div_cancel₀ _ hη.ne'] at hMul
  unfold completionInteriorTileCount
  push_cast
  nlinarith

theorem fixed_completion_tiles_fit_bulk {n d m r A L : ℕ} {η : ℝ}
    (hLength : n ≤ L * d) (hScale : (L : ℝ) + 1 ≤ η * A)
    (hM : η * d ≤ m) (hR : η * d ≤ r) :
    n + d ≤ A * m ∧ n + d ≤ A * r := by
  have hn : (n : ℝ) ≤ L * d := by exact_mod_cast hLength
  have hD : 0 ≤ (d : ℝ) := Nat.cast_nonneg d
  have hAM := mul_le_mul_of_nonneg_left hM (Nat.cast_nonneg A : (0 : ℝ) ≤ A)
  have hAR := mul_le_mul_of_nonneg_left hR (Nat.cast_nonneg A : (0 : ℝ) ≤ A)
  have hSD := mul_le_mul_of_nonneg_right hScale hD
  constructor
  · have h : (n : ℝ) + d ≤ A * m := by nlinarith
    exact_mod_cast h
  · have h : (n : ℝ) + d ≤ A * r := by nlinarith
    exact_mod_cast h

theorem fixed_completion_interior_tile_aspect {n d A : ℕ} (hA : 0 < A) (hN : A ≤ n) (hD : d ≤ n) (k : ℕ) :
    n + d ≤ (4 * A) * balancedBlockWidth n A k := by
  have h := balancedBlockWidth_aspect hA hN k
  calc
    n + d ≤ n + n := Nat.add_le_add_left hD n
    _ ≤ (2 * A) * balancedBlockWidth n A k + (2 * A) * balancedBlockWidth n A k := Nat.add_le_add h h
    _ = _ := by ring

end PeriodicBands
