module

public import NHBandPoisson.OpenResolventShortInterval
public import Mathlib.Analysis.Matrix.Normed

/-! Frobenius bounds used in products of resolvent blocks. -/

@[expose] public section

open scoped Matrix BigOperators Matrix.Norms.Frobenius

namespace NHBandPoisson

variable {I J K : Type*} [Fintype I] [Fintype J] [Fintype K]

theorem frobenius_norm_sq_eq_matrixSquareMass (A : Matrix I J ℂ) :
    ‖A‖^2 = matrixSquareMass A := by
  have h : ‖A‖=Real.sqrt (matrixSquareMass A) := by
    rw [Matrix.frobenius_norm_def,Real.sqrt_eq_rpow]
    simp only [Real.rpow_two,matrixSquareMass]
    rw [Finset.sum_comm]
  rw [h,Real.sq_sqrt (matrixSquareMass_nonneg A)]

theorem matrixSquareMass_mul_le (A : Matrix I J ℂ) (B : Matrix J K ℂ) :
    matrixSquareMass (A*B)≤matrixSquareMass A*matrixSquareMass B := by
  rw [← frobenius_norm_sq_eq_matrixSquareMass,← frobenius_norm_sq_eq_matrixSquareMass,
    ← frobenius_norm_sq_eq_matrixSquareMass,← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (Matrix.frobenius_norm_mul A B) _

@[simp] theorem matrixSquareMass_neg (A : Matrix I J ℂ) :
    matrixSquareMass (-A)=matrixSquareMass A := by
  simp [matrixSquareMass,Matrix.neg_apply]

theorem norm_sq_le_matrixSquareMass (A : Matrix I J ℂ) (i : I) (j : J) :
    ‖A i j‖^2≤matrixSquareMass A :=
  (Finset.single_le_sum (f := fun u : I ↦ ‖A u j‖^2) (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)).trans
    (Finset.single_le_sum (f := fun v : J ↦ ∑ u : I, ‖A u v‖^2)
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j))

theorem matrixSquareMass_transpose (A : Matrix I J ℂ) :
    matrixSquareMass Aᵀ=matrixSquareMass A := by
  simp only [matrixSquareMass,Matrix.transpose_apply]
  rw [Finset.sum_comm]

end NHBandPoisson
