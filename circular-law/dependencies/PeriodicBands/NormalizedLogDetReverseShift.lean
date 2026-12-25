module

public import EllipticLaw.Basic

/-! # The two determinant shift conventions have exactly the same logarithmic potential -/

@[expose] public section
noncomputable section
open Matrix EllipticLaw
namespace PeriodicBands

theorem characteristic_determinant_reverse_shift_norm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (z : ℂ) : ‖characteristicDeterminant A z‖ = ‖(A - z • 1).det‖ := by
  have hMatrix : Matrix.scalar ι z - A = -(A - z • 1) := by
    ext i j
    simp only [Matrix.sub_apply, Matrix.neg_apply, Matrix.scalar_apply, Matrix.smul_apply,
      smul_eq_mul, Matrix.one_apply, Matrix.diagonal_apply]
    split_ifs <;> simp <;> ring
  rw [characteristicDeterminant, hMatrix, Matrix.det_neg, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]

theorem normalized_log_det_reverse_shift {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (z : ℂ) :
    normalizedLogDet A z = Real.log ‖(A - z • 1).det‖ / Fintype.card ι := by
  rw [normalizedLogDet, characteristic_determinant_reverse_shift_norm]

end PeriodicBands
