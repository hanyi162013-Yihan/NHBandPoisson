module

public import PeriodicBands.FiniteIntervalWindow

/-! # The actual scalar recurrence is exactly the triangular-panel equation -/

@[expose] public section
noncomputable section
open Matrix
open scoped BigOperators
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

theorem scalar_window_left_term {w : ℕ} (a : Fin w → Fin (2 * w + 1) → ℂ)
    (i j : Fin w) (f : ℕ → ℂ) :
    scalarRowWindowTerm a i f j.val = scalarMiddleLeftPanel a i j * f j.val := by
  by_cases h : i.val ≤ j.val
  · simp [scalarRowWindowTerm, show i.val ≤ j.val ∧ j.val ≤ i.val + 2 * w by omega,
      scalarMiddleLeftPanel, h]
  · simp [scalarRowWindowTerm, scalarMiddleLeftPanel, h]

theorem scalar_window_middle_term {w : ℕ} (a : Fin w → Fin (2 * w + 1) → ℂ)
    (i j : Fin w) (f : ℕ → ℂ) :
    scalarRowWindowTerm a i f (w + j.val) = scalarMiddleSquare a i j * f (w + j.val) := by
  simp only [scalarRowWindowTerm, show i.val ≤ w + j.val ∧ w + j.val ≤ i.val + 2 * w by omega, dite_true]
  rfl

theorem scalar_window_right_term {w : ℕ} (a : Fin w → Fin (2 * w + 1) → ℂ)
    (i j : Fin w) (f : ℕ → ℂ) :
    scalarRowWindowTerm a i f (2 * w + j.val) = scalarMiddleRightPanel a i j * f (2 * w + j.val) := by
  by_cases h : j.val ≤ i.val
  · simp [scalarRowWindowTerm, show i.val ≤ 2 * w + j.val ∧ 2 * w + j.val ≤ i.val + 2 * w by omega,
      scalarMiddleRightPanel, h]
  · have hNot : ¬(i.val ≤ 2 * w + j.val ∧ 2 * w + j.val ≤ i.val + 2 * w) := by omega
    simp [scalarRowWindowTerm, scalarMiddleRightPanel, hNot, h]

theorem scalar_row_panel_sum_identity {w : ℕ} (a : Fin w → Fin (2 * w + 1) → ℂ)
    (i : Fin w) (f : ℕ → ℂ) :
    (∑ k : Fin (2 * w + 1), a i k * f (i.val + k.val)) =
      (scalarMiddleLeftPanel a *ᵥ (fun j => f j.val)) i +
        (scalarMiddleSquare a *ᵥ (fun j => f (w + j.val))) i +
          (scalarMiddleRightPanel a *ᵥ (fun j => f (2 * w + j.val))) i := by
  rw [scalar_row_window_sum]
  have hSplit : (∑ n ∈ Finset.range (3 * w), scalarRowWindowTerm a i f n) =
      (∑ n ∈ Finset.range w, scalarRowWindowTerm a i f n) +
        (∑ n ∈ Finset.range w, scalarRowWindowTerm a i f (w + n)) +
          (∑ n ∈ Finset.range w, scalarRowWindowTerm a i f (2 * w + n)) := by
    rw [show 3 * w = (w + w) + w by omega, Finset.sum_range_add, Finset.sum_range_add]
    congr 1
    apply Finset.sum_congr rfl
    intro n hn
    congr 1
    omega
  have hLeft := Fin.sum_univ_eq_sum_range (fun n => scalarRowWindowTerm a i f n) w
  have hMiddle := Fin.sum_univ_eq_sum_range (fun n => scalarRowWindowTerm a i f (w + n)) w
  have hRight := Fin.sum_univ_eq_sum_range (fun n => scalarRowWindowTerm a i f (2 * w + n)) w
  rw [← hLeft, ← hMiddle, ← hRight] at hSplit
  simp_rw [scalar_window_left_term, scalar_window_middle_term, scalar_window_right_term] at hSplit
  exact hSplit

def ScalarMiddleRecurrence {w : ℕ} (a : Fin w → Fin (2 * w + 1) → ℂ) (z : ℂ) (f : ℕ → ℂ) : Prop :=
  ∀ i : Fin w, (∑ k : Fin (2 * w + 1), a i k * f (i.val + k.val)) = z * f (w + i.val)

theorem scalar_middle_recurrence_panel_equation {w : ℕ}
    (a : Fin w → Fin (2 * w + 1) → ℂ) (z : ℂ) (f : ℕ → ℂ) (hRow : ScalarMiddleRecurrence a z f) :
    scalarMiddleRightPanel a *ᵥ (fun j => f (2 * w + j.val)) +
      scalarMiddleLeftPanel a *ᵥ (fun j => f j.val) +
        (scalarMiddleSquare a - z • 1) *ᵥ (fun j => f (w + j.val)) = 0 := by
  ext i
  have h := hRow i
  rw [scalar_row_panel_sum_identity] at h
  simp only [Pi.add_apply, Pi.zero_apply, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  linear_combination h

end PeriodicBands
