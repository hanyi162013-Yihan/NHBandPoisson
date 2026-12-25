module

public import NHBandPoisson.GinibreAngularJacobianCommutator
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Determinant

/-! The determinant of matrix congruence after complexification. -/

@[expose] public noncomputable section

open Matrix
open scoped Kronecker ComplexConjugate

namespace NHBandPoisson

variable {k : ℕ}
local notation "F" => Fin k
local notation "M" => Matrix F F ℂ

theorem ginibreToMatrix_mulLeft (A : M) :
    LinearMap.toMatrix (Matrix.stdBasis ℂ F F) (Matrix.stdBasis ℂ F F)
      (LinearMap.mulLeft ℂ A) = A ⊗ₖ (1:M) := by
  ext ⟨i,a⟩ ⟨j,b⟩
  rw [LinearMap.toMatrix_apply,ginibreMatrixStdBasis_repr,Matrix.stdBasis_eq_single,
    Matrix.kronecker_apply,Matrix.one_apply]
  change (A*Matrix.single j b (1:ℂ)) i a = A i j*(if a=b then 1 else 0)
  by_cases h : a=b
  · subst a
    rw [Matrix.mul_single_apply_same,ite_eq_left rfl]
  · rw [ite_eq_right h,mul_zero]
    exact Matrix.mul_single_apply_of_ne (1:ℂ) j b i a h A

theorem ginibreToMatrix_mulRight (A : M) :
    LinearMap.toMatrix (Matrix.stdBasis ℂ F F) (Matrix.stdBasis ℂ F F)
      (LinearMap.mulRight ℂ A) = (1:M) ⊗ₖ Aᵀ := by
  ext ⟨i,a⟩ ⟨j,b⟩
  rw [LinearMap.toMatrix_apply,ginibreMatrixStdBasis_repr,Matrix.stdBasis_eq_single,
    Matrix.kronecker_apply,Matrix.one_apply]
  change (Matrix.single j b (1:ℂ)*A) i a = (if i=j then 1 else 0)*A b a
  by_cases h : i=j
  · subst i
    rw [Matrix.single_mul_apply_same,ite_eq_left rfl]
  · rw [ite_eq_right h,zero_mul]
    exact Matrix.single_mul_apply_of_ne (1:ℂ) j b i a h A

def ginibreComplexMatrixCongruence (A : M) : M →ₗ[ℂ] M :=
  (LinearMap.mulRight ℂ Aᴴ).comp (LinearMap.mulLeft ℂ A)

theorem det_ginibreComplexMatrixCongruence (A : M) :
    (ginibreComplexMatrixCongruence A).det = ((‖A.det‖^(2*k):ℝ):ℂ) := by
  rw [ginibreComplexMatrixCongruence,LinearMap.det_comp,
    ← LinearMap.det_toMatrix (Matrix.stdBasis ℂ F F),ginibreToMatrix_mulRight,
    ← LinearMap.det_toMatrix (Matrix.stdBasis ℂ F F),ginibreToMatrix_mulLeft,
    Matrix.det_kronecker,Matrix.det_kronecker,Matrix.det_one,one_pow,one_mul,mul_one,
    Matrix.det_transpose,Fintype.card_fin,Matrix.det_conjTranspose,Complex.star_def,mul_comm,
    ← mul_pow,Complex.mul_conj,Complex.normSq_eq_norm_sq,← Complex.ofReal_pow,← pow_mul]

end NHBandPoisson
