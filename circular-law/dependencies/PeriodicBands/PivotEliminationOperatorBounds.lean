module

public import PeriodicBands.PivotEliminationVolumes
public import PeriodicBands.EuclideanBlockPadding
public import PeriodicBands.RectangularOperatorEnergy

/-! # The actual weighted-pivot elimination shears have polynomial operator norm -/

@[expose] public section
noncomputable section
open Matrix
open scoped BigOperators Matrix.Norms.L2Operator
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4000000

theorem rectangular_operator_norm_le_dimension_sum_of_entries {r s : ℕ}
    (A : Matrix (Fin r) (Fin s) ℂ) (hA : ∀ i j, ‖A i j‖ ≤ 1) :
    ‖A‖ ≤ (r + s : ℕ) := by
  apply (rectangular_l2_operator_le_sqrt_energy A).trans
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  have hSum := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    Finset.sum_le_sum (s := Finset.univ) (fun j _ =>
      pow_le_pow_left₀ (norm_nonneg (A i j)) (hA i j) 2))
  simp only [one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at hSum
  push_cast
  nlinarith [sq_nonneg ((r : ℝ) - s)]

theorem weighted_pivot_right_correction_entry_bound {N s : ℕ} (Q : Matrix (Fin N) (Fin N) ℂ)
    {weight : ℝ} (hWeight : 0 < weight) (a : SquareMinorLabel N)
    (ha : 1 ≤ weightedSquareMinorScore Q weight a)
    (hMax : ∀ b : SquareMinorLabel N, b.1.val = a.1.val →
      weightedSquareMinorScore Q weight b ≤ weightedSquareMinorScore Q weight a)
    (eCols : (Fin a.1.val ⊕ Fin s) ≃ Fin N) (i : Fin a.1.val) (j : Fin s) :
    ‖pivotRightCorrection Q a eCols i j‖ ≤ 1 := by
  rw [pivot_right_correction_eq_chart]
  exact weighted_pivot_row_chart_entry_bound Q hWeight a ha hMax i (eCols (Sum.inr j))

theorem weighted_pivot_left_correction_entry_bound {N s : ℕ} (Q : Matrix (Fin N) (Fin N) ℂ)
    {weight : ℝ} (hWeight : 0 < weight) (a : SquareMinorLabel N)
    (ha : 1 ≤ weightedSquareMinorScore Q weight a)
    (hMax : ∀ b : SquareMinorLabel N, b.1.val = a.1.val →
      weightedSquareMinorScore Q weight b ≤ weightedSquareMinorScore Q weight a)
    (eRows : (Fin a.1.val ⊕ Fin s) ≃ Fin N) (i : Fin s) (j : Fin a.1.val) :
    ‖pivotLeftCorrection Q a eRows i j‖ ≤ 1 := by
  have hChart := weighted_pivot_adjoint_maximal_row_chart Q hWeight a ha hMax
  have h := maximal_column_chart_entry_bound (Q.conjTranspose.submatrix a.2.2 id) a.2.1
    hChart.1 hChart.2 j (eRows (Sum.inr i))
  have hStar : ‖(pivotLeftCorrection Q a eRows).conjTranspose j i‖ ≤ 1 := by
    rw [pivot_left_correction_adjoint_eq_chart]
    exact h
  simpa only [Matrix.conjTranspose_apply, norm_star] using hStar

theorem weighted_pivot_correction_operator_bounds {N s : ℕ} (Q : Matrix (Fin N) (Fin N) ℂ)
    {weight : ℝ} (hWeight : 0 < weight) (a : SquareMinorLabel N)
    (ha : 1 ≤ weightedSquareMinorScore Q weight a)
    (hMax : ∀ b : SquareMinorLabel N, b.1.val = a.1.val →
      weightedSquareMinorScore Q weight b ≤ weightedSquareMinorScore Q weight a)
    (eRows eCols : (Fin a.1.val ⊕ Fin s) ≃ Fin N) :
    ‖pivotRightCorrection Q a eCols‖ ≤ N ∧ ‖pivotLeftCorrection Q a eRows‖ ≤ N := by
  have hDim : a.1.val + s = N := by
    simpa only [Fintype.card_sum, Fintype.card_fin] using Fintype.card_congr eRows
  have hRight := rectangular_operator_norm_le_dimension_sum_of_entries (pivotRightCorrection Q a eCols)
    (weighted_pivot_right_correction_entry_bound Q hWeight a ha hMax eCols)
  have hLeft := rectangular_operator_norm_le_dimension_sum_of_entries (pivotLeftCorrection Q a eRows)
    (weighted_pivot_left_correction_entry_bound Q hWeight a ha hMax eRows)
  rw [hDim] at hRight
  have hDimRev : s + a.1.val = N := by omega
  have hDimBound : ((s + a.1.val : ℕ) : ℝ) ≤ N := by exact_mod_cast hDimRev.le
  exact ⟨hRight, hLeft.trans hDimBound⟩

theorem square_identity_operator_norm_le_one (n : ℕ) :
    ‖(1 : Matrix (Fin n) (Fin n) ℂ)‖ ≤ 1 := by
  change ‖(1 : Matrix (Fin n) (Fin n) ℂ).toEuclideanLin.toContinuousLinearMap‖ ≤ 1
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro x
  change ‖(1 : Matrix (Fin n) (Fin n) ℂ).toEuclideanLin x‖ ≤ 1 * ‖x‖
  rw [to_euclidean_lin_one]
  simp

theorem upper_block_shear_operator_norm_bound {r s : ℕ} (X : Matrix (Fin r) (Fin s) ℂ) :
    ‖upperBlockShear X‖ ≤ 2 + ‖X‖ := by
  have h := fromBlocks_operator_norm_le (1 : Matrix (Fin r) (Fin r) ℂ) X 0 (1 : Matrix (Fin s) (Fin s) ℂ)
  simp only [norm_zero] at h
  exact h.trans (by linarith [square_identity_operator_norm_le_one r, square_identity_operator_norm_le_one s])

theorem lower_block_shear_operator_norm_bound {r s : ℕ} (Y : Matrix (Fin s) (Fin r) ℂ) :
    ‖lowerBlockShear Y‖ ≤ 2 + ‖Y‖ := by
  have h := fromBlocks_operator_norm_le (1 : Matrix (Fin r) (Fin r) ℂ) 0 Y (1 : Matrix (Fin s) (Fin s) ℂ)
  simp only [norm_zero] at h
  exact h.trans (by linarith [square_identity_operator_norm_le_one r, square_identity_operator_norm_le_one s])

end PeriodicBands
