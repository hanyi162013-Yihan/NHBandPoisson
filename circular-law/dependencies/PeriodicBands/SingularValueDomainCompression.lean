module

public import PeriodicBands.SingularValueComparison

/-! # Singular values decrease under an isometric restriction of the domain

The spectral prefix in the smaller domain and spectral suffix in the full
domain have a nonzero common vector after the isometry. This proves the
needed rectangular variational comparison directly by dimension counting.
-/

@[expose] public section
noncomputable section
open Module Submodule
open scoped BigOperators ComplexInnerProductSpace
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4000000

variable {E F G : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [FiniteDimensional ℂ G]

theorem singular_values_domain_isometry_le (T : E →ₗ[ℂ] F) (e : G →ₗᵢ[ℂ] E) (i : ℕ) :
    (T ∘ₗ e.toLinearMap).singularValues i ≤ T.singularValues i := by
  classical
  let S := T ∘ₗ e.toLinearMap
  by_cases hi : finrank ℂ G ≤ i
  · rw [show (T ∘ₗ e.toLinearMap).singularValues i = 0 from S.singularValues_of_finrank_le hi]
    exact T.singularValues_nonneg i
  have hiG : i < finrank ℂ G := lt_of_not_ge hi
  have hDimLe : finrank ℂ G ≤ finrank ℂ E :=
    LinearMap.finrank_le_finrank_of_injective e.injective
  have hiE : i < finrank ℂ E := hiG.trans_le hDimLe
  let iG : Fin (finrank ℂ G) := ⟨i, hiG⟩
  let iE : Fin (finrank ℂ E) := ⟨i, hiE⟩
  let P := orthonormalCoordinateSubspace (S.isSymmetric_adjoint_comp_self.eigenvectorBasis rfl) (Finset.Iic iG)
  let Q := orthonormalCoordinateSubspace (T.isSymmetric_adjoint_comp_self.eigenvectorBasis rfl) (Finset.Ici iE)
  have hMapDim : finrank ℂ (P.map e.toLinearMap) = finrank ℂ P :=
    (Submodule.equivMapOfInjective e.toLinearMap e.injective P).finrank_eq.symm
  have hDim : finrank ℂ E < finrank ℂ (P.map e.toLinearMap) + finrank ℂ Q := by
    rw [hMapDim]
    dsimp only [P, Q]
    rw [orthonormal_coordinate_subspace_finrank, orthonormal_coordinate_subspace_finrank,
      Fin.card_Iic, Fin.card_Ici]
    dsimp only [iG, iE]
    omega
  obtain ⟨x, hxP, hxQ, hx0⟩ := subspace_intersection_contains_nonzero (P.map e.toLinearMap) Q hDim
  obtain ⟨y, hy, hxy⟩ := Submodule.mem_map.mp hxP
  have hySupport : ∀ j : Fin (finrank ℂ G), iG < j →
      (S.isSymmetric_adjoint_comp_self.eigenvectorBasis rfl).repr y j = 0 := by
    intro j hj
    exact orthonormal_coordinate_subspace_repr_zero _ _ hy j (by simpa using not_le.mpr hj)
  have hxSupport : ∀ j : Fin (finrank ℂ E), j < iE →
      (T.isSymmetric_adjoint_comp_self.eigenvectorBasis rfl).repr x j = 0 := by
    intro j hj
    exact orthonormal_coordinate_subspace_repr_zero _ _ hxQ j (by simpa using not_le.mpr hj)
  have hLow := symmetric_rayleigh_prefix_lower _ S.isSymmetric_adjoint_comp_self rfl iG y hySupport
  have hUp := symmetric_rayleigh_suffix_upper _ T.isSymmetric_adjoint_comp_self rfl iE x hxSupport
  rw [adjoint_self_rayleigh_eq_norm_sq] at hLow hUp
  have hNorm : ‖y‖ = ‖x‖ := by rw [← hxy]; exact (e.norm_map y).symm
  have hSx : S y = T x := by change T (e y) = T x; rw [← hxy]; rfl
  rw [hNorm, hSx] at hLow
  have hValues := (mul_le_mul_iff_of_pos_right (sq_pos_of_pos (norm_pos_iff.mpr hx0))).mp (hLow.trans hUp)
  rw [S.singularValues_of_lt rfl hiG, T.singularValues_of_lt rfl hiE]
  exact Real.sqrt_le_sqrt hValues

end PeriodicBands
