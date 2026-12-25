module

public import PeriodicBands.LowRankApproximationBound
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-! # Spectral truncation realizes the ordered singular-value approximation

Projecting the domain onto its first i right singular coordinates gives a
rank-at-most-i approximation with error bounded by the ith singular value.
-/

@[expose] public section
noncomputable section
open Module Submodule
open scoped ComplexInnerProductSpace
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4000000

variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]

theorem singular_value_has_low_rank_approximation (S : E →ₗ[ℂ] F) (i : ℕ) :
    ∃ R : E →ₗ[ℂ] F, finrank ℂ R.range ≤ i ∧
      ∀ x : E, ‖S x - R x‖ ≤ S.singularValues i * ‖x‖ := by
  classical
  by_cases hi : finrank ℂ E ≤ i
  · refine ⟨S, (LinearMap.finrank_range_le S).trans hi, ?_⟩
    intro x
    rw [sub_self, norm_zero]
    exact mul_nonneg (S.singularValues_nonneg i) (norm_nonneg x)
  have hi' : i < finrank ℂ E := lt_of_not_ge hi
  let j : Fin (finrank ℂ E) := ⟨i, hi'⟩
  let b := S.isSymmetric_adjoint_comp_self.eigenvectorBasis rfl
  let K := orthonormalCoordinateSubspace b (Finset.Iio j)
  let P := K.starProjection
  let R := S ∘ₗ P.toLinearMap
  have hRankP : finrank ℂ P.toLinearMap.range = i := by
    rw [show P.toLinearMap.range = K from K.range_starProjection]
    dsimp only [K]
    rw [orthonormal_coordinate_subspace_finrank, Fin.card_Iio]
  refine ⟨R, (linear_map_rank_comp_le_right S P.toLinearMap).trans_eq hRankP, ?_⟩
  intro x
  let y := x - P x
  have hSupport : ∀ l : Fin (finrank ℂ E), l < j → b.repr y l = 0 := by
    intro l hl
    have hMem : b l ∈ K := Submodule.subset_span ⟨l, Finset.mem_Iio.mpr hl, rfl⟩
    have hInner := K.starProjection_inner_eq_zero x (b l) hMem
    rw [OrthonormalBasis.repr_apply_apply]
    exact inner_eq_zero_symm.mp hInner
  have hNorm : ‖y‖ ≤ ‖x‖ := by
    change ‖x - K.starProjection x‖ ≤ ‖x‖
    rw [← K.starProjection_orthogonal_val x]
    exact Kᗮ.norm_starProjection_apply_le x
  have hBound := singular_spectral_suffix_norm_upper S rfl j y hSupport
  have hEq : S x - R x = S y := by change S x - S (P x) = S (x - P x); rw [map_sub]
  rw [hEq]
  exact hBound.trans (mul_le_mul_of_nonneg_left hNorm (S.singularValues_nonneg i))

end PeriodicBands
