module

public import PeriodicBands.SingularSpectralNormBounds

/-! # Inversion reverses ordered singular-value quantiles

The proof uses intersections of images of spectral prefixes and suffixes.
It avoids separately identifying the spectrum of an inverse Gram matrix.
-/

@[expose] public section
noncomputable section
open Module Submodule
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 5000000

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

theorem injective_image_subspace_intersection (S : E →ₗ[ℂ] E) (hS : Function.Injective S)
    (P Q : Submodule ℂ E) (hDim : finrank ℂ E < finrank ℂ P + finrank ℂ Q) :
    ∃ y : E, y ∈ P ∧ S y ∈ Q ∧ y ≠ 0 := by
  have hMapDim : finrank ℂ (P.map S) = finrank ℂ P :=
    (Submodule.equivMapOfInjective S hS P).finrank_eq.symm
  obtain ⟨x, hxP, hxQ, hx0⟩ := subspace_intersection_contains_nonzero (P.map S) Q (by omega)
  obtain ⟨y, hy, hyx⟩ := Submodule.mem_map.mp hxP
  refine ⟨y, hy, hyx.symm ▸ hxQ, ?_⟩
  intro hy0
  rw [hy0, map_zero] at hyx
  exact hx0 hyx.symm

theorem inverse_singular_quantile_product (T S : E →ₗ[ℂ] E)
    (hTS : T ∘ₗ S = LinearMap.id) {n : ℕ} (hn : finrank ℂ E = n) (j : Fin n) :
    T.singularValues (n - j.val - 1) * S.singularValues j = 1 := by
  classical
  have hInverse (y : E) : T (S y) = y := congrArg (fun f : E →ₗ[ℂ] E => f y) hTS
  have hSInjective : Function.Injective S := by
    intro x y hxy
    have h := congrArg T hxy
    simpa only [hInverse] using h
  let i : Fin n := ⟨n - j.val - 1, by omega⟩
  let bT := T.isSymmetric_adjoint_comp_self.eigenvectorBasis hn
  let bS := S.isSymmetric_adjoint_comp_self.eigenvectorBasis hn
  apply le_antisymm
  · obtain ⟨y, hyS, hyT, hy0⟩ := injective_image_subspace_intersection S hSInjective
      (orthonormalCoordinateSubspace bS (Finset.Iic j))
      (orthonormalCoordinateSubspace bT (Finset.Iic i)) (by
        rw [orthonormal_coordinate_subspace_finrank, orthonormal_coordinate_subspace_finrank,
          Fin.card_Iic, Fin.card_Iic, hn]
        dsimp only [i]
        omega)
    have hSCoords : ∀ l : Fin n, j < l → bS.repr y l = 0 := by
      intro l hl
      exact orthonormal_coordinate_subspace_repr_zero bS _ hyS l (by simpa using not_le.mpr hl)
    have hTCoords : ∀ l : Fin n, i < l → bT.repr (S y) l = 0 := by
      intro l hl
      exact orthonormal_coordinate_subspace_repr_zero bT _ hyT l (by simpa using not_le.mpr hl)
    have hSBound := singular_spectral_prefix_norm_lower S hn j y hSCoords
    have hTBound := singular_spectral_prefix_norm_lower T hn i (S y) hTCoords
    rw [hInverse] at hTBound
    have h := (mul_le_mul_of_nonneg_left hSBound (T.singularValues_nonneg i)).trans hTBound
    have hNorm := norm_pos_iff.mpr hy0
    have h' : (T.singularValues i * S.singularValues j) * ‖y‖ ≤ 1 * ‖y‖ := by nlinarith
    exact (mul_le_mul_iff_of_pos_right hNorm).mp h'
  · obtain ⟨y, hyS, hyT, hy0⟩ := injective_image_subspace_intersection S hSInjective
      (orthonormalCoordinateSubspace bS (Finset.Ici j))
      (orthonormalCoordinateSubspace bT (Finset.Ici i)) (by
        rw [orthonormal_coordinate_subspace_finrank, orthonormal_coordinate_subspace_finrank,
          Fin.card_Ici, Fin.card_Ici, hn]
        dsimp only [i]
        omega)
    have hSCoords : ∀ l : Fin n, l < j → bS.repr y l = 0 := by
      intro l hl
      exact orthonormal_coordinate_subspace_repr_zero bS _ hyS l (by simpa using not_le.mpr hl)
    have hTCoords : ∀ l : Fin n, l < i → bT.repr (S y) l = 0 := by
      intro l hl
      exact orthonormal_coordinate_subspace_repr_zero bT _ hyT l (by simpa using not_le.mpr hl)
    have hSBound := singular_spectral_suffix_norm_upper S hn j y hSCoords
    have hTBound := singular_spectral_suffix_norm_upper T hn i (S y) hTCoords
    rw [hInverse] at hTBound
    have h := hTBound.trans (mul_le_mul_of_nonneg_left hSBound (T.singularValues_nonneg i))
    have hNorm := norm_pos_iff.mpr hy0
    have h' : 1 * ‖y‖ ≤ (T.singularValues i * S.singularValues j) * ‖y‖ := by nlinarith
    exact (mul_le_mul_iff_of_pos_right hNorm).mp h'

end PeriodicBands
