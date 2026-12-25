module

public import PeriodicBands.EuclideanMatrixAlgebra
public import Mathlib.LinearAlgebra.Charpoly.ToMatrix

/-! # A square operator and its adjoint have the same ordered singular values

The two Gram operators have identical characteristic polynomials by the
finite matrix product identity. Their ordered real eigenvalues therefore
agree, including all zeros and multiplicities.
-/

@[expose] public section
noncomputable section
open Module
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4000000

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

theorem end_gram_charpoly_comm (T : E →ₗ[ℂ] E) :
    (T.adjoint ∘ₗ T).charpoly = (T ∘ₗ T.adjoint).charpoly := by
  let b := (T.isSymmetric_adjoint_comp_self.eigenvectorBasis rfl).toBasis
  rw [← LinearMap.charpoly_toMatrix (T.adjoint ∘ₗ T) b,
    ← LinearMap.charpoly_toMatrix (T ∘ₗ T.adjoint) b,
    LinearMap.toMatrix_comp b b b, LinearMap.toMatrix_comp b b b]
  exact Matrix.charpoly_mul_comm _ _

theorem square_singular_values_adjoint (T : E →ₗ[ℂ] E) (i : ℕ) :
    T.adjoint.singularValues i = T.singularValues i := by
  by_cases hi : finrank ℂ E ≤ i
  · rw [T.adjoint.singularValues_of_finrank_le hi, T.singularValues_of_finrank_le hi]
  · have hi' : i < finrank ℂ E := lt_of_not_ge hi
    have hChar : (T.adjoint.adjoint ∘ₗ T.adjoint).charpoly = (T.adjoint ∘ₗ T).charpoly := by
      rw [LinearMap.adjoint_adjoint]
      exact (end_gram_charpoly_comm T).symm
    have hEigen := (T.adjoint.isSymmetric_adjoint_comp_self.eigenvalues_eq_eigenvalues_iff rfl
      T.isSymmetric_adjoint_comp_self rfl).mpr hChar
    rw [T.adjoint.singularValues_of_lt rfl hi', T.singularValues_of_lt rfl hi', hEigen]

end PeriodicBands
