module

public import PeriodicBands.ScalarTransferTrajectory

/-! # Every actual scalar-recurrence solution has the displayed middle transfer -/

@[expose] public section
noncomputable section
open Matrix
open scoped BigOperators
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000

theorem scalar_middle_right_isUnit {w : ℕ} (a : Fin w → Fin (2 * w + 1) → ℂ)
    (hRight : ∀ i, a i ⟨2 * w, by omega⟩ ≠ 0) : IsUnit (scalarMiddleRightPanel a) := by
  apply (Matrix.isUnit_iff_isUnit_det _).mpr
  rw [isUnit_iff_ne_zero, scalar_middle_right_det]
  exact Finset.prod_ne_zero_iff.mpr (fun i _ => hRight i)

theorem scalar_recurrence_middle_transfer_state {w : ℕ}
    (a : Fin w → Fin (2 * w + 1) → ℂ) (z : ℂ) (f : ℕ → ℂ)
    (hRight : ∀ i, a i ⟨2 * w, by omega⟩ ≠ 0) (hRow : ScalarMiddleRecurrence a z f) :
    freshMiddleTransfer (scalarMiddleRightPanel a) (scalarMiddleLeftPanel a) (scalarMiddleSquare a) z *ᵥ
      Sum.elim (fun j : Fin w => f j.val) (fun j : Fin w => f (w + j.val)) =
        Sum.elim (fun j : Fin w => f (w + j.val)) (fun j : Fin w => f (2 * w + j.val)) := by
  let B := scalarMiddleRightPanel a
  let C := scalarMiddleLeftPanel a
  let D := scalarMiddleSquare a - z • 1
  let p := fun j : Fin w => f j.val
  let q := fun j : Fin w => f (w + j.val)
  let y := fun j : Fin w => f (2 * w + j.val)
  have hB := scalar_middle_right_isUnit a hRight
  have hBDet : IsUnit B.det := (Matrix.isUnit_iff_isUnit_det _).mp hB
  have hEquation : B *ᵥ y + C *ᵥ p + D *ᵥ q = 0 := scalar_middle_recurrence_panel_equation a z f hRow
  have hSolve := congrArg (fun v => B⁻¹ *ᵥ v) hEquation
  simp only [Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mulVec_zero,
    Matrix.nonsing_inv_mul _ hBDet, Matrix.one_mulVec] at hSolve
  have hBottom : (-(B⁻¹ * C)) *ᵥ p + (-(B⁻¹ * D)) *ᵥ q = y := by
    simp only [Matrix.neg_mulVec]
    ext i
    have h := congrArg (fun v => v i) hSolve
    simp only [Pi.add_apply, Pi.zero_apply] at h
    simp only [Pi.add_apply, Pi.neg_apply]
    linear_combination -h
  change Matrix.fromBlocks 0 1 (-(B⁻¹ * C)) (-(B⁻¹ * D)) *ᵥ Sum.elim p q = Sum.elim q y
  rw [Matrix.fromBlocks_mulVec]
  simp only [Function.comp_def, Sum.elim_inl, Sum.elim_inr, Matrix.zero_mulVec,
    Matrix.one_mulVec, zero_add, hBottom]

end PeriodicBands
