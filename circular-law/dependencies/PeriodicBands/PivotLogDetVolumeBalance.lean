module

public import PeriodicBands.PivotGraphVolumeBalance
public import PeriodicBands.InverseGraphVolume
public import PeriodicBands.GraphVolumeOperatorBudget

/-! # The small inverse of the weighted pivot converts its graph volume to log determinant -/

@[expose] public section
noncomputable section
open Matrix
open scoped Matrix.Norms.L2Operator
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4000000

theorem graph_log_volume_operator_contraction_bound {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (hA : ‖A‖ ≤ 1) : graphLogVolume A ≤ (n : ℝ) / 2 * Real.log 2 := by
  have hPoint (x : EuclideanSpace ℂ (Fin n)) : ‖A.toEuclideanLin x‖ ≤ 1 * ‖x‖ := by
    have h := (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) A).le_opNorm x
    have h' := h.trans (mul_le_mul_of_nonneg_right hA (norm_nonneg x))
    change ‖(Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) A).toLinearMap x‖ ≤ 1 * ‖x‖ at h'
    rw [Matrix.coe_toEuclideanCLM_eq_toEuclideanLin] at h'
    exact h'
  have h := graphLogVolume_pointwise_norm_budget A (by norm_num : (0 : ℝ) ≤ 1) hPoint
  norm_num only [one_pow, show (1 : ℝ) + 1 = 2 by norm_num] at h
  exact h

theorem weighted_pivot_log_det_volume_balance {N s : ℕ} (Q : Matrix (Fin N) (Fin N) ℂ)
    {weight : ℝ} (hWeight : 0 < weight) (hLarge : (N : ℝ) ≤ weight) (a : SquareMinorLabel N)
    (ha : 1 ≤ weightedSquareMinorScore Q weight a)
    (hMax : ∀ b : SquareMinorLabel N, b.1.val ≤ a.1.val →
      weightedSquareMinorScore Q weight b ≤ weightedSquareMinorScore Q weight a)
    (eRows eCols : (Fin a.1.val ⊕ Fin s) ≃ Fin N)
    (hRows : ∀ i, eRows (Sum.inl i) = a.2.1 i) (hCols : ∀ j, eCols (Sum.inl j) = a.2.2 j) :
    |graphLogVolume Q - Real.log ‖(squareMinorMatrix Q a).det‖ -
      graphLogVolume (pivotSchurResidual Q a eRows eCols)| ≤ 5 * N * Real.log 2 := by
  let K := squareMinorMatrix Q a
  have hSame : ∀ b : SquareMinorLabel N, b.1.val = a.1.val →
      weightedSquareMinorScore Q weight b ≤ weightedSquareMinorScore Q weight a := by
    intro b hb
    exact hMax b (by omega)
  have hBalance := abs_le.mp (weighted_pivot_graph_volume_balance Q hWeight a ha hSame eRows eCols hRows hCols)
  have hDim : (a.1.val : ℝ) ≤ N := by exact_mod_cast (Nat.le_of_lt_succ a.1.isLt)
  have hInv : ‖K⁻¹‖ ≤ 1 :=
    (weighted_maximal_minor_inverse_operator_bound Q hWeight a hMax).trans
      ((div_le_one hWeight).mpr (hDim.trans hLarge))
  have hInvV := graph_log_volume_operator_contraction_bound K⁻¹ hInv
  have hUnit : IsUnit K := (Matrix.isUnit_iff_isUnit_det K).mpr
    (isUnit_iff_ne_zero.mpr (norm_pos_iff.mp (weighted_minor_det_positive Q hWeight a ha)))
  have hIdentity := inverse_graphLogVolume_identity K hUnit
  have hInvNonneg := graphLogVolume_nonneg K⁻¹
  have hDimLog := mul_le_mul_of_nonneg_right hDim (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2))
  have hNLog : 0 ≤ (N : ℝ) * Real.log 2 := mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by norm_num))
  apply abs_le.mpr
  constructor <;> dsimp only [K] at hIdentity hInvV hInvNonneg <;> nlinarith [hBalance.1, hBalance.2]

end PeriodicBands
