module

public import PeriodicBands.SpectralRayleighCoordinates
public import PeriodicBands.EuclideanMatrixAlgebra

/-! # The least singular value is attained by an actual unit vector -/

@[expose] public section
noncomputable section
open Module
open scoped ComplexInnerProductSpace
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4000000

theorem least_singular_unit_vector {m w : ℕ} (hw : 0 < w) (A : Matrix (Fin m) (Fin w) ℂ) :
    ∃ v : EuclideanSpace ℂ (Fin w), ‖v‖ = 1 ∧
      ‖A.toEuclideanLin v‖ = matrixSingularValues A (w - 1) := by
  let T := A.toEuclideanLin
  have hn : finrank ℂ (EuclideanSpace ℂ (Fin w)) = w := by simp
  let i : Fin w := ⟨w - 1, by omega⟩
  let b := T.isSymmetric_adjoint_comp_self.eigenvectorBasis hn
  refine ⟨b i, b.norm_eq_one i, ?_⟩
  have hEigen : (T.adjoint ∘ₗ T) (b i) =
      (T.isSymmetric_adjoint_comp_self.eigenvalues hn i : ℂ) • b i :=
    T.isSymmetric_adjoint_comp_self.apply_eigenvectorBasis hn i
  have hNorm : ‖T (b i)‖ ^ 2 = T.isSymmetric_adjoint_comp_self.eigenvalues hn i := by
    rw [← adjoint_self_rayleigh_eq_norm_sq T (b i), hEigen, inner_smul_right]
    simp [inner_self_eq_norm_sq_to_K, b.norm_eq_one]
  have hSV := T.sq_singularValues_fin hn i
  have hEq : ‖T (b i)‖ ^ 2 = (T.singularValues i) ^ 2 := hNorm.trans hSV.symm
  exact (sq_eq_sq₀ (norm_nonneg _) (T.singularValues_nonneg i)).mp hEq

end PeriodicBands
