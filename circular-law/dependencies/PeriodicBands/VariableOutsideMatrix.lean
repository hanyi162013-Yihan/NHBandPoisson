module

public import PeriodicBands.VariableOutsideEnergy
public import PeriodicBands.CoarseOutsideMatrix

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

def variableOutsideDataOfMatrix (v : ℕ → ℕ) : (r : ℕ) →
    Matrix (VariableBlockIndex v r) (VariableBlockIndex v r) ℂ → VariableBlockOutsideData v r
  | 0, _ => ()
  | r + 1, G =>
      (variableOutsideDataOfMatrix v r (G.submatrix Sum.inl Sum.inl),
        G.submatrix Sum.inl Sum.inr, G.submatrix Sum.inr Sum.inl, G.submatrix Sum.inr Sum.inr)

theorem variableOutsideDataOfMatrix_measurable (v : ℕ → ℕ) (r : ℕ) :
    Measurable (variableOutsideDataOfMatrix v r) := by
  induction r with
  | zero => exact measurable_const
  | succ r ih =>
      exact (ih.comp (matrix_submatrix_measurable Sum.inl Sum.inl)).prodMk
        ((matrix_submatrix_measurable Sum.inl Sum.inr).prodMk
          ((matrix_submatrix_measurable Sum.inr Sum.inl).prodMk
            (matrix_submatrix_measurable Sum.inr Sum.inr)))

theorem variableOutsideDataOfMatrix_energy (v : ℕ → ℕ) (r : ℕ)
    (G : Matrix (VariableBlockIndex v r) (VariableBlockIndex v r) ℂ) :
    variableOutsideEnergy v r (variableOutsideDataOfMatrix v r G) = ∑ i, ∑ j, ‖G i j‖ ^ 2 := by
  induction r with
  | zero => simp only [variableOutsideEnergy, VariableBlockIndex, Fin.sum_univ_zero]
  | succ r ih =>
      conv_rhs =>
        change ∑ i : VariableBlockIndex v r ⊕ Fin (v r),
          ∑ j : VariableBlockIndex v r ⊕ Fin (v r), ‖G i j‖ ^ 2
      simp only [variableOutsideDataOfMatrix, variableOutsideEnergy, ih,
        Fintype.sum_sum_type, Matrix.submatrix_apply, Finset.sum_add_distrib]
      ring

end PeriodicBands
