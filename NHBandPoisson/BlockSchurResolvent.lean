module

public import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-! Schur elimination for inverses with ordinary nonsingular matrix inverse. -/

@[expose] public section

open scoped Matrix

namespace NHBandPoisson

variable {F : Type*} [Field F]
variable {I J K : Type*} [Fintype I] [Fintype J] [Fintype K]
  [DecidableEq I] [DecidableEq J] [DecidableEq K]

theorem inv_fromBlocks₂₂_eq (A : Matrix I I F) (B : Matrix I J F) (C : Matrix J I F)
    (D : Matrix J J F) (hD : D.det≠0) (hM : (Matrix.fromBlocks A B C D).det≠0) :
    (Matrix.fromBlocks A B C D)⁻¹ =
      Matrix.fromBlocks ((A-B*D⁻¹*C)⁻¹) (-((A-B*D⁻¹*C)⁻¹*B*D⁻¹))
        (-(D⁻¹*C*(A-B*D⁻¹*C)⁻¹)) (D⁻¹+D⁻¹*C*(A-B*D⁻¹*C)⁻¹*B*D⁻¹) := by
  let : Invertible D := Matrix.invertibleOfIsUnitDet D (isUnit_iff_ne_zero.mpr hD)
  let : Invertible (Matrix.fromBlocks A B C D) :=
    Matrix.invertibleOfIsUnitDet _ (isUnit_iff_ne_zero.mpr hM)
  let : Invertible (A-B*⅟D*C) := Matrix.invertibleOfFromBlocks₂₂Invertible A B C D
  simpa only [Matrix.invOf_eq_nonsing_inv] using Matrix.invOf_fromBlocks₂₂_eq A B C D

theorem inv_fromBlocks_toBlocks₁₁ (A : Matrix I I F) (B : Matrix I J F) (C : Matrix J I F)
    (D : Matrix J J F) (hD : D.det≠0) (hM : (Matrix.fromBlocks A B C D).det≠0) :
    (Matrix.fromBlocks A B C D)⁻¹.toBlocks₁₁ = (A-B*D⁻¹*C)⁻¹ := by
  rw [inv_fromBlocks₂₂_eq A B C D hD hM,Matrix.toBlocks_fromBlocks₁₁]

theorem inv_fromBlocks_toBlocks₁₂ (A : Matrix I I F) (B : Matrix I J F) (C : Matrix J I F)
    (D : Matrix J J F) (hD : D.det≠0) (hM : (Matrix.fromBlocks A B C D).det≠0) :
    (Matrix.fromBlocks A B C D)⁻¹.toBlocks₁₂ = -((A-B*D⁻¹*C)⁻¹*B*D⁻¹) := by
  rw [inv_fromBlocks₂₂_eq A B C D hD hM,Matrix.toBlocks_fromBlocks₁₂]

/-- The compression to the kept coordinates is the inverse of the Schur
complement on those coordinates. -/
theorem submatrix_inv_eq_schur (M : Matrix K K F) (e : I ⊕ J ≃ K)
    (hM : M.det≠0) (hD : (M.submatrix (e ∘ Sum.inr) (e ∘ Sum.inr)).det≠0) :
    M⁻¹.submatrix (e ∘ Sum.inl) (e ∘ Sum.inl) =
      (M.submatrix (e ∘ Sum.inl) (e ∘ Sum.inl) -
        M.submatrix (e ∘ Sum.inl) (e ∘ Sum.inr) *
          (M.submatrix (e ∘ Sum.inr) (e ∘ Sum.inr))⁻¹ *
          M.submatrix (e ∘ Sum.inr) (e ∘ Sum.inl))⁻¹ := by
  let T := M.submatrix e e
  have hT : T.det≠0 := by unfold T; rwa [Matrix.det_submatrix_equiv_self]
  have hD' : T.toBlocks₂₂.det≠0 := hD
  have h₀ : (Matrix.fromBlocks T.toBlocks₁₁ T.toBlocks₁₂ T.toBlocks₂₁ T.toBlocks₂₂).det≠0 := by
    rw [Matrix.fromBlocks_toBlocks]
    exact hT
  have h := inv_fromBlocks_toBlocks₁₁ _ _ _ _ hD' h₀
  rw [Matrix.fromBlocks_toBlocks] at h
  change T⁻¹.toBlocks₁₁ = _ at h
  rw [show T⁻¹=M⁻¹.submatrix e e from Matrix.inv_submatrix_equiv M e e] at h
  exact h

/-- Across a split, the inverse factors through the joining matrix and
the inverse of the eliminated principal block. -/
theorem submatrix_inv_cross_eq (M : Matrix K K F) (e : I ⊕ J ≃ K)
    (hM : M.det≠0) (hD : (M.submatrix (e ∘ Sum.inr) (e ∘ Sum.inr)).det≠0) :
    M⁻¹.submatrix (e ∘ Sum.inl) (e ∘ Sum.inr) =
      -(M⁻¹.submatrix (e ∘ Sum.inl) (e ∘ Sum.inl) *
        M.submatrix (e ∘ Sum.inl) (e ∘ Sum.inr) *
          (M.submatrix (e ∘ Sum.inr) (e ∘ Sum.inr))⁻¹) := by
  let T := M.submatrix e e
  have hT : T.det≠0 := by unfold T; rwa [Matrix.det_submatrix_equiv_self]
  have hD' : T.toBlocks₂₂.det≠0 := hD
  have h₀ : (Matrix.fromBlocks T.toBlocks₁₁ T.toBlocks₁₂ T.toBlocks₂₁ T.toBlocks₂₂).det≠0 := by
    rw [Matrix.fromBlocks_toBlocks]
    exact hT
  have h := inv_fromBlocks_toBlocks₁₂ _ _ _ _ hD' h₀
  rw [Matrix.fromBlocks_toBlocks] at h
  rw [show T⁻¹=M⁻¹.submatrix e e from Matrix.inv_submatrix_equiv M e e] at h
  rw [submatrix_inv_eq_schur M e hM hD]
  exact h

end NHBandPoisson
