module

public import PeriodicBands.ScalarRecurrenceTransfer

/-! # Every chronological transfer state belongs to its actual scalar trajectory -/

@[expose] public section
noncomputable section
open Matrix
open scoped BigOperators
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000

def scalarTransferTrajectory {w : ℕ} (hw : 0 < w)
    (a : Fin w → Fin (2 * w + 1) → ℂ) (z : ℂ) (u : Fin (2 * w) → ℂ) (n : ℕ) : ℂ :=
  if h : n < 2 * w then u ⟨n, h⟩ else
    scalarTransferState a z u (n - 2 * w + 1) ⟨2 * w - 1, by omega⟩

theorem scalar_transfer_state_trajectory {w : ℕ} (hw : 0 < w)
    (a : Fin w → Fin (2 * w + 1) → ℂ) (z : ℂ) (u : Fin (2 * w) → ℂ)
    (n : ℕ) (i : Fin (2 * w)) :
    scalarTransferState a z u n i = scalarTransferTrajectory hw a z u (n + i.val) := by
  induction n generalizing i with
  | zero =>
    rw [scalar_transfer_state_zero]
    simp only [Nat.zero_add, scalarTransferTrajectory, i.isLt, dite_true]
  | succ n ih =>
    by_cases hi : i.val + 1 < 2 * w
    · rw [scalar_transfer_state_succ, scalar_transfer_shift_row _ _ _ i hi, ih]
      congr 1
      change n + (i.val + 1) = n + 1 + i.val
      omega
    · have hLast : i = (⟨2 * w - 1, by omega⟩ : Fin (2 * w)) := Fin.ext (by change i.val = 2 * w - 1; omega)
      rw [hLast]
      have hOutside : ¬(n + 1 + (2 * w - 1) < 2 * w) := by omega
      have hTime : n + 1 + (2 * w - 1) - 2 * w + 1 = n + 1 := by omega
      simp only [scalarTransferTrajectory, hOutside, dite_false, hTime]

theorem scalar_transfer_trajectory_initial {w : ℕ} (hw : 0 < w)
    (a : Fin w → Fin (2 * w + 1) → ℂ) (z : ℂ) (u : Fin (2 * w) → ℂ)
    (i : Fin (2 * w)) : scalarTransferTrajectory hw a z u i.val = u i := by
  simp only [scalarTransferTrajectory, i.isLt, dite_true]

theorem scalar_transfer_trajectory_recurrence {w : ℕ} (hw : 0 < w)
    (a : Fin w → Fin (2 * w + 1) → ℂ) (z : ℂ) (u : Fin (2 * w) → ℂ)
    (hEndpoint : ∀ i, a i ⟨2 * w, by omega⟩ ≠ 0) :
    ScalarMiddleRecurrence a z (scalarTransferTrajectory hw a z u) := by
  intro i
  have hEnd := scalar_transfer_endpoint_equation hw (a i) z (scalarTransferState a z u i.val) (hEndpoint i)
  have hStep : scalarRecurrenceTransfer (a i) z *ᵥ scalarTransferState a z u i.val = scalarTransferState a z u (i.val + 1) := by
    rw [scalar_transfer_state_succ]
    simp only [scalarMiddleRowAt, i.isLt, dite_true]
  rw [hStep] at hEnd
  simp_rw [scalar_transfer_state_trajectory hw] at hEnd
  have hTime : i.val + 1 + (2 * w - 1) = i.val + 2 * w := by omega
  simp only [Fin.val_mk, hTime] at hEnd
  rw [show i.val + w = w + i.val by omega] at hEnd
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.val_castSucc, Fin.val_last]
  exact (add_comm _ _).trans hEnd

end PeriodicBands
