module

public import PeriodicBands.CoarseOutsideEnergy

/-! # Exposed coarse blocks extracted from one actual matrix

The recursive block split partitions every entry exactly once, so its
outside energy is exactly the original matrix Hilbert--Schmidt energy.
-/

@[expose] public section
noncomputable section
open MeasureTheory
open scoped BigOperators
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 5000000

def coarseOutsideDataOfMatrix (w : ℕ) : (r : ℕ) →
    Matrix (CoarseBlockIndex w r) (CoarseBlockIndex w r) ℂ → CoarseBlockOutsideData w r
  | 0, _ => ()
  | r + 1, G =>
      (coarseOutsideDataOfMatrix w r (G.submatrix Sum.inl Sum.inl),
        G.submatrix Sum.inl Sum.inr, G.submatrix Sum.inr Sum.inl, G.submatrix Sum.inr Sum.inr)

theorem matrix_submatrix_measurable {ι κ ν ξ : Type*} (r : ι → κ) (c : ν → ξ) :
    Measurable (fun A : Matrix κ ξ ℂ => A.submatrix r c) := by
  apply Measurable.of_eval_matrix
  intro i j
  exact measurable_id.eval_matrix

theorem coarseOutsideDataOfMatrix_measurable (w r : ℕ) :
    Measurable (coarseOutsideDataOfMatrix w r) := by
  induction r with
  | zero => exact measurable_const
  | succ r ih =>
      exact (ih.comp (matrix_submatrix_measurable Sum.inl Sum.inl)).prodMk
        ((matrix_submatrix_measurable Sum.inl Sum.inr).prodMk
          ((matrix_submatrix_measurable Sum.inr Sum.inl).prodMk
            (matrix_submatrix_measurable Sum.inr Sum.inr)))

theorem coarseOutsideDataOfMatrix_energy (w r : ℕ)
    (G : Matrix (CoarseBlockIndex w r) (CoarseBlockIndex w r) ℂ) :
    coarseOutsideEnergy w r (coarseOutsideDataOfMatrix w r G) = ∑ i, ∑ j, ‖G i j‖ ^ 2 := by
  induction r with
  | zero => simp only [coarseOutsideEnergy, CoarseBlockIndex, Fin.sum_univ_zero]
  | succ r ih =>
      conv_rhs =>
        change ∑ i : CoarseBlockIndex w r ⊕ Fin w,
          ∑ j : CoarseBlockIndex w r ⊕ Fin w, ‖G i j‖ ^ 2
      simp only [coarseOutsideDataOfMatrix, coarseOutsideEnergy, ih,
        Fintype.sum_sum_type, Matrix.submatrix_apply, Finset.sum_add_distrib]
      ring

end PeriodicBands
