module

public import PeriodicBands.ScalarPanelTransferState

/-! # D.20: the displayed block transfer is the actual chronological scalar word -/

@[expose] public section
noncomputable section
open Matrix
open scoped BigOperators
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

def scalarTwoBlockIndexEquiv (w : ℕ) : (Fin w ⊕ Fin w) ≃ Fin (2 * w) :=
  finSumFinEquiv.trans (finCongr (by omega))

theorem scalar_two_block_inl_val {w : ℕ} (i : Fin w) : (scalarTwoBlockIndexEquiv w (Sum.inl i)).val = i.val := rfl
theorem scalar_two_block_inr_val {w : ℕ} (i : Fin w) : (scalarTwoBlockIndexEquiv w (Sum.inr i)).val = w + i.val := rfl

theorem scalar_middle_word_identity_D20 {w : ℕ} (hw : 0 < w)
    (a : Fin w → Fin (2 * w + 1) → ℂ) (z : ℂ)
    (hRight : ∀ i, a i ⟨2 * w, by omega⟩ ≠ 0) :
    (scalarTransferPrefix a z w).submatrix (scalarTwoBlockIndexEquiv w) (scalarTwoBlockIndexEquiv w) =
      freshMiddleTransfer (scalarMiddleRightPanel a) (scalarMiddleLeftPanel a) (scalarMiddleSquare a) z := by
  let e := scalarTwoBlockIndexEquiv w
  have hAction (u : Fin (2 * w) → ℂ) :
      ((scalarTransferPrefix a z w).submatrix e e) *ᵥ (fun j => u (e j)) =
        freshMiddleTransfer (scalarMiddleRightPanel a) (scalarMiddleLeftPanel a) (scalarMiddleSquare a) z *ᵥ (fun j => u (e j)) := by
    let f := scalarTransferTrajectory hw a z u
    have hRow := scalar_transfer_trajectory_recurrence hw a z u hRight
    have hTransfer := scalar_recurrence_middle_transfer_state a z f hRight hRow
    have hInput : Sum.elim (fun j : Fin w => f j.val) (fun j : Fin w => f (w + j.val)) = fun j => u (e j) := by
      funext j
      cases j with
      | inl j =>
        change f j.val = u ⟨j.val, by omega⟩
        exact scalar_transfer_trajectory_initial hw a z u ⟨j.val, by omega⟩
      | inr j =>
        change f (w + j.val) = u ⟨w + j.val, by omega⟩
        exact scalar_transfer_trajectory_initial hw a z u ⟨w + j.val, by omega⟩
    rw [hInput] at hTransfer
    have hFinal : (fun j => scalarTransferState a z u w (e j)) =
        Sum.elim (fun j : Fin w => f (w + j.val)) (fun j : Fin w => f (2 * w + j.val)) := by
      funext j
      rw [scalar_transfer_state_trajectory hw]
      cases j with
      | inl j => rfl
      | inr j =>
        change f (w + (w + j.val)) = f (2 * w + j.val)
        congr 1
        omega
    have hReindex : ((scalarTransferPrefix a z w).submatrix e e) *ᵥ (fun j => u (e j)) =
        fun j => scalarTransferState a z u w (e j) := by
      funext i
      change (∑ j, scalarTransferPrefix a z w (e i) (e j) * u (e j)) =
        ∑ k, scalarTransferPrefix a z w (e i) k * u k
      exact Equiv.sum_comp e (fun k : Fin (2 * w) => scalarTransferPrefix a z w (e i) k * u k)
    exact hReindex.trans (hFinal.trans hTransfer.symm)
  ext i j
  have h := congrArg (fun v => v i) (hAction (fun k => (Pi.single j (1 : ℂ) : (Fin w ⊕ Fin w) → ℂ) (e.symm k)))
  simpa only [Equiv.symm_apply_apply, Matrix.mulVec_single_one] using! h

end PeriodicBands
