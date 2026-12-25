module

public import PeriodicBands.OrderedRegularizedSingularLog
public import PeriodicBands.ScalarRegularizationGap

/-! # Finite-matrix regularization removal from the genuine negative-log tail -/

@[expose] public section
noncomputable section
open Matrix
open scoped BigOperators
namespace PeriodicBands
open EllipticLaw
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

theorem matrix_regularization_gap_tail_bound {M : ℕ} (hM : 0 < M)
    (A : Matrix (Fin M) (Fin M) ℂ) (hA : A.det ≠ 0) {δ η : ℝ}
    (hδ : 0 < δ) (hη : 0 < η) (hη1 : η ≤ 1) (hCut : δ ≤ Real.exp (-1)) :
    0 ≤ regularizedLogDet A η - Real.log ‖A.det‖ / M ∧
      regularizedLogDet A η - Real.log ‖A.det‖ / M ≤
        2 * empiricalNegativeLogTail M δ (fun j => matrixSingularValues A (M - j - 1)) + η ^ 2 / (2 * δ ^ 2) := by
  have hs (i : Fin M) : 0 < matrixSingularValues A i :=
    matrix_singular_pos_of_det_ne_zero A hA ⟨i.val, by simpa only [Fintype.card_fin] using i.isLt⟩
  have hGap : regularizedLogDet A η - Real.log ‖A.det‖ / M =
      (∑ i : Fin M, singularRegularizationGap (matrixSingularValues A i) η) / M := by
    have h := regularizedLogDet_gap_singular_sum A hA hη
    rw [Fintype.card_fin] at h
    exact h
  have hTail : empiricalNegativeLogTail M δ (fun j => matrixSingularValues A (M - j - 1)) =
      (∑ i : Fin M, truncatedNegativeLog δ (matrixSingularValues A i)) / M := by
    unfold empiricalNegativeLogTail
    change (∑ j ∈ Finset.range M, truncatedNegativeLog δ (matrixSingularValues A (M - j - 1))) / M = _
    exact congrArg (fun t : ℝ => t / M)
      (sum_range_reverse_fin M (fun j => truncatedNegativeLog δ (matrixSingularValues A j)))
  rw [hGap, hTail]
  refine ⟨div_nonneg (Finset.sum_nonneg (fun i _ => singularRegularizationGap_nonneg (hs i) η))
    (Nat.cast_nonneg M), ?_⟩
  exact finite_regularization_gap_tail_bound hM (fun i => matrixSingularValues A i) hs hδ hη hη1 hCut

theorem norm_det_matrix_minus_shift {ι : Type*} [Fintype ι] [DecidableEq ι]
    (X : Matrix ι ι ℂ) (z : ℂ) :
    ‖(X - Matrix.scalar ι z).det‖ = ‖characteristicDeterminant X z‖ := by
  have he : X - Matrix.scalar ι z = -(Matrix.scalar ι z - X) := (neg_sub _ _).symm
  rw [he, Matrix.det_neg, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  rfl

theorem characteristic_regularization_gap_tail_bound {M : ℕ} (hM : 0 < M)
    (X : Matrix (Fin M) (Fin M) ℂ) (z : ℂ) (hz : characteristicDeterminant X z ≠ 0) {δ η : ℝ}
    (hδ : 0 < δ) (hη : 0 < η) (hη1 : η ≤ 1) (hCut : δ ≤ Real.exp (-1)) :
    0 ≤ regularizedLogDet (X - Matrix.scalar (Fin M) z) η - normalizedLogDet X z ∧
      regularizedLogDet (X - Matrix.scalar (Fin M) z) η - normalizedLogDet X z ≤
        2 * empiricalNegativeLogTail M δ
          (fun j => matrixSingularValues (X - Matrix.scalar (Fin M) z) (M - j - 1)) + η ^ 2 / (2 * δ ^ 2) := by
  have hDet : (X - Matrix.scalar (Fin M) z).det ≠ 0 := by
    apply norm_ne_zero_iff.mp
    rw [norm_det_matrix_minus_shift]
    exact norm_ne_zero_iff.mpr hz
  have h := matrix_regularization_gap_tail_bound hM (X - Matrix.scalar (Fin M) z) hDet hδ hη hη1 hCut
  simpa only [norm_det_matrix_minus_shift, normalizedLogDet, Fintype.card_fin] using! h

end PeriodicBands
