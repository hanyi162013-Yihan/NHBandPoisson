module

public import PeriodicBands.SingularSpectralNormBounds

/-! # Low-rank approximation bounds an ordered singular value

The spectral prefix of dimension i+1 intersects the approximation's kernel
because the approximation has rank at most i. This proves the required
minimax direction directly, including zero singular values.
-/

@[expose] public section
noncomputable section
open Module Submodule
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4000000

variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]

theorem singular_value_le_of_low_rank_approximation (S R : E →ₗ[ℂ] F) (i : ℕ)
    (hRank : finrank ℂ R.range ≤ i) {ε : ℝ} (hε : 0 ≤ ε)
    (hApprox : ∀ x : E, ‖S x - R x‖ ≤ ε * ‖x‖) : S.singularValues i ≤ ε := by
  classical
  by_cases hi : finrank ℂ E ≤ i
  · rw [S.singularValues_of_finrank_le hi]
    exact hε
  have hi' : i < finrank ℂ E := lt_of_not_ge hi
  let j : Fin (finrank ℂ E) := ⟨i, hi'⟩
  let b := S.isSymmetric_adjoint_comp_self.eigenvectorBasis rfl
  let P := orthonormalCoordinateSubspace b (Finset.Iic j)
  have hDim : finrank ℂ E < finrank ℂ P + finrank ℂ R.ker := by
    dsimp only [P]
    rw [orthonormal_coordinate_subspace_finrank, Fin.card_Iic]
    have h := R.finrank_range_add_finrank_ker
    dsimp only [j]
    omega
  obtain ⟨x, hxP, hxKer, hx0⟩ := subspace_intersection_contains_nonzero P R.ker hDim
  have hSupport : ∀ l : Fin (finrank ℂ E), j < l → b.repr x l = 0 := by
    intro l hl
    exact orthonormal_coordinate_subspace_repr_zero b _ hxP l (by simpa using not_le.mpr hl)
  have hLower := singular_spectral_prefix_norm_lower S rfl j x hSupport
  have hUpper := hApprox x
  have hZero : R x = 0 := hxKer
  rw [hZero, sub_zero] at hUpper
  exact (mul_le_mul_iff_of_pos_right (norm_pos_iff.mpr hx0)).mp (hLower.trans hUpper)

theorem linear_map_rank_add_le (S R : E →ₗ[ℂ] F) :
    finrank ℂ (S + R).range ≤ finrank ℂ S.range + finrank ℂ R.range := by
  apply (Submodule.finrank_mono (LinearMap.range_add_le S R)).trans
  have h := Submodule.finrank_sup_add_finrank_inf_eq S.range R.range
  omega

theorem linear_map_rank_comp_le_right {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    [FiniteDimensional ℂ G] (S : E →ₗ[ℂ] F) (R : G →ₗ[ℂ] E) :
    finrank ℂ (S ∘ₗ R).range ≤ finrank ℂ R.range := by
  rw [LinearMap.range_comp]
  exact Submodule.finrank_map_le S R.range

theorem linear_map_rank_comp_le_left {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    [FiniteDimensional ℂ G] (S : E →ₗ[ℂ] F) (R : G →ₗ[ℂ] E) :
    finrank ℂ (S ∘ₗ R).range ≤ finrank ℂ S.range :=
  Submodule.finrank_mono (LinearMap.range_comp_le_range R S)

end PeriodicBands
