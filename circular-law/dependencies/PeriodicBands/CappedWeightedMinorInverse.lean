module

public import PeriodicBands.CappedWeightedMinor
public import PeriodicBands.GraphVolumeInverseBound

/-! # Deleting a row and column of a weighted maximal pivot controls its inverse -/

@[expose] public section
noncomputable section
open Matrix
open scoped Matrix.Norms.L2Operator
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3200000

theorem weighted_minor_deleted_det_bound {N : ℕ} (Q : Matrix (Fin N) (Fin N) ℂ)
    {weight : ℝ} (hWeight : 0 < weight) (a b : SquareMinorLabel N)
    (hOrder : a.1.val = b.1.val + 1)
    (hMax : weightedSquareMinorScore Q weight b ≤ weightedSquareMinorScore Q weight a) :
    ‖(squareMinorMatrix Q b).det‖ * weight ≤ ‖(squareMinorMatrix Q a).det‖ := by
  have h := weighted_minor_cross_bound Q hWeight a b hMax
  have hPow := congrArg (fun r : ℕ => weight ^ r) hOrder
  have h' : (‖(squareMinorMatrix Q b).det‖ * weight) * weight ^ b.1.val ≤
      ‖(squareMinorMatrix Q a).det‖ * weight ^ b.1.val := by
    calc
      _ = ‖(squareMinorMatrix Q b).det‖ * weight ^ a.1.val := by rw [hPow, pow_succ]; ring
      _ ≤ _ := h
  exact (mul_le_mul_iff_left₀ (pow_pos hWeight _)).mp h'

theorem weighted_maximal_minor_inverse_entry_bound {N : ℕ} (Q : Matrix (Fin N) (Fin N) ℂ)
    {weight : ℝ} (hWeight : 0 < weight) (a : SquareMinorLabel N)
    (hMax : ∀ b : SquareMinorLabel N, b.1.val ≤ a.1.val →
      weightedSquareMinorScore Q weight b ≤ weightedSquareMinorScore Q weight a)
    (i j : Fin a.1.val) : ‖(squareMinorMatrix Q a)⁻¹ i j‖ ≤ weight⁻¹ := by
  rcases a with ⟨⟨r, hr⟩, rows, cols⟩
  cases r with
  | zero => exact Fin.elim0 i
  | succ k =>
    let a : SquareMinorLabel N := ⟨⟨k + 1, hr⟩, (rows, cols)⟩
    let b : SquareMinorLabel N := ⟨⟨k, by omega⟩, (rows ∘ j.succAbove, cols ∘ i.succAbove)⟩
    have hScore : 1 ≤ weightedSquareMinorScore Q weight a := by
      simpa only [empty_square_minor_score] using hMax (emptySquareMinorLabel N) (Nat.zero_le _)
    have hDetPos : 0 < ‖(squareMinorMatrix Q a).det‖ := weighted_minor_det_positive Q hWeight a hScore
    have hDeleted := weighted_minor_deleted_det_bound Q hWeight a b rfl (hMax b (by dsimp only [a, b]; omega))
    have hMinor : (squareMinorMatrix Q b).det =
        ((squareMinorMatrix Q a).submatrix j.succAbove i.succAbove).det := rfl
    rw [hMinor] at hDeleted
    change ‖(squareMinorMatrix Q a)⁻¹ i j‖ ≤ weight⁻¹
    rw [Matrix.inv_def, Ring.inverse_eq_inv]
    simp only [Matrix.smul_apply, smul_eq_mul, norm_mul, norm_inv,
      Matrix.adjugate_fin_succ_eq_det_submatrix, norm_pow, norm_neg, norm_one, one_pow, one_mul]
    rw [inv_mul_eq_div, div_le_iff₀ hDetPos]
    have h := (le_div_iff₀ hWeight).mpr hDeleted
    simpa only [div_eq_mul_inv, mul_comm] using h

theorem weighted_maximal_minor_inverse_operator_bound {N : ℕ} (Q : Matrix (Fin N) (Fin N) ℂ)
    {weight : ℝ} (hWeight : 0 < weight) (a : SquareMinorLabel N)
    (hMax : ∀ b : SquareMinorLabel N, b.1.val ≤ a.1.val →
      weightedSquareMinorScore Q weight b ≤ weightedSquareMinorScore Q weight a) :
    ‖(squareMinorMatrix Q a)⁻¹‖ ≤ a.1.val / weight := by
  have h := square_operator_le_dimension_mul_entry_bound (squareMinorMatrix Q a)⁻¹
    (inv_nonneg.mpr hWeight.le) (weighted_maximal_minor_inverse_entry_bound Q hWeight a hMax)
  simpa only [div_eq_mul_inv] using h

end PeriodicBands
