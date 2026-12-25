module

public import PeriodicBands.MatrixMaximumColumnEnergy

/-! # Actual Hilbert-Schmidt energy scales by the squared scalar norm -/

@[expose] public section
noncomputable section
open Matrix
open scoped BigOperators Matrix.Norms.Elementwise
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000

theorem matrix_frobenius_sq_smul {ι κ : Type*} [Fintype ι] [Fintype κ]
    (a : ℂ) (A : Matrix ι κ ℂ) :
    EllipticLaw.matrixFrobeniusSq (a • A) = ‖a‖ ^ 2 * EllipticLaw.matrixFrobeniusSq A := by
  unfold EllipticLaw.matrixFrobeniusSq
  simp only [Matrix.smul_apply, smul_eq_mul, norm_mul, mul_pow, Finset.mul_sum]

end PeriodicBands
