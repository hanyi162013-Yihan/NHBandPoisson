module

public import PeriodicBands.ScalarClearedWordEnergy
public import PeriodicBands.ScalarFiniteRecurrenceMatrix
public import PeriodicBands.MatrixFrobeniusScalar

/-! # The actual finite cleared word energy is the endpoint energy product times its compound energy -/

@[expose] public section
noncomputable section
open Matrix BernoulliLinearAlgebra
open scoped BigOperators Matrix.Norms.Elementwise
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

theorem finite_cleared_word_energy_factorization {w n : ℕ}
    (a : Fin n → Fin (2 * w + 1) → ℂ) (z : ℂ) (r : ℕ) :
    EllipticLaw.matrixFrobeniusSq (scalarClearedWordPrefix (scalarFiniteRowAt a) z r n) =
      (∏ t, ‖a t ⟨2 * w, by omega⟩‖ ^ 2) *
        EllipticLaw.matrixFrobeniusSq (compound r (scalarWordPrefix (scalarFiniteRowAt a) z n)) := by
  rw [scalar_cleared_word_factorization, matrix_frobenius_sq_smul]
  simp only [Finset.prod_range, scalarFiniteRowAt, Fin.isLt, dite_true, norm_prod, Finset.prod_pow]

end PeriodicBands
