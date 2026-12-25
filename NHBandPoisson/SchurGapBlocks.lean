module

public import NHBandPoisson.BlockSchurResolvent

/-! Independent components of the eliminated principal matrix contribute
additively to the Schur complement. -/

@[expose] public section

open scoped Matrix BigOperators

namespace NHBandPoisson

variable {F : Type*} [Field F]
variable {I J G : Type*} [Fintype G] [DecidableEq G]
variable {S : G → Type*} [∀ g, Fintype (S g)] [∀ g, DecidableEq (S g)]

theorem inv_blockDiagonal' (D : ∀ g, Matrix (S g) (S g) F) (hD : ∀ g, (D g).det≠0) :
    (Matrix.blockDiagonal' D)⁻¹ = Matrix.blockDiagonal' (fun g ↦ (D g)⁻¹) := by
  apply Matrix.inv_eq_right_inv
  rw [← Matrix.blockDiagonal'_mul]
  have h (g : G) : D g*(D g)⁻¹=1 := Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (hD g))
  simp_rw [h]
  change Matrix.blockDiagonal' (1 : ∀ g, Matrix (S g) (S g) F) = 1
  exact Matrix.blockDiagonal'_one

omit [∀ g, DecidableEq (S g)] in
theorem mul_blockDiagonal'_apply (B : Matrix I (Σ g, S g) F)
    (D : ∀ g, Matrix (S g) (S g) F) (i : I) (g : G) (j : S g) :
    (B*Matrix.blockDiagonal' D) i ⟨g,j⟩ = ∑ u : S g, B i ⟨g,u⟩*D g u j := by
  rw [Matrix.mul_apply,← Finset.univ_sigma_univ,Finset.sum_sigma]
  rw [Fintype.sum_eq_single g]
  · exact Finset.sum_congr rfl fun u _ ↦ by rw [Matrix.blockDiagonal'_apply_eq]
  · intro h hh
    apply Finset.sum_eq_zero
    intro u _
    rw [Matrix.blockDiagonal'_apply_ne _ _ _ hh, mul_zero]

omit [∀ g, DecidableEq (S g)] in
theorem mul_blockDiagonal'_mul_eq_sum
    (B : Matrix I (Σ g, S g) F) (D : ∀ g, Matrix (S g) (S g) F)
    (C : Matrix (Σ g, S g) J F) :
    B*Matrix.blockDiagonal' D*C =
      ∑ g : G, B.submatrix id (Sigma.mk g)*D g*C.submatrix (Sigma.mk g) id := by
  ext i j
  rw [Matrix.mul_apply,← Finset.univ_sigma_univ,Finset.sum_sigma,Matrix.sum_apply]
  apply Finset.sum_congr rfl
  intro g _
  rw [Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro u _
  rw [mul_blockDiagonal'_apply,Matrix.mul_apply]
  rfl

/-- A gap with an invertible internal matrix contributes only its two
joining factors and its own inverse to the effective coupling. -/
theorem schurGap_correction_eq_sum
    (B : Matrix I (Σ g, S g) F) (D : ∀ g, Matrix (S g) (S g) F)
    (C : Matrix (Σ g, S g) J F) (hD : ∀ g, (D g).det≠0) :
    B*(Matrix.blockDiagonal' D)⁻¹*C =
      ∑ g : G, B.submatrix id (Sigma.mk g)*(D g)⁻¹*C.submatrix (Sigma.mk g) id := by
  rw [inv_blockDiagonal' D hD,mul_blockDiagonal'_mul_eq_sum]

theorem schurGap_correction_apply_eq_single
    (B : Matrix I (Σ g, S g) F) (D : ∀ g, Matrix (S g) (S g) F)
    (C : Matrix (Σ g, S g) J F) (hD : ∀ g, (D g).det≠0) (i : I) (j : J) (g : G)
    (hOther : ∀ g'≠g, (∀ x : S g', B i ⟨g',x⟩=0) ∨ (∀ x : S g', C ⟨g',x⟩ j=0)) :
    (B*(Matrix.blockDiagonal' D)⁻¹*C) i j =
      (B.submatrix id (Sigma.mk g)*(D g)⁻¹*C.submatrix (Sigma.mk g) id) i j := by
  rw [schurGap_correction_eq_sum B D C hD,Matrix.sum_apply,Fintype.sum_eq_single g]
  intro g' hg'
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro v _
  rcases hOther g' hg' with hB | hC
  · have h : (B.submatrix id (Sigma.mk g')*(D g')⁻¹) i v=0 := by
      rw [Matrix.mul_apply]
      exact Finset.sum_eq_zero fun u _ ↦ by simp [Matrix.submatrix_apply,hB]
    rw [h,zero_mul]
  · simp [Matrix.submatrix_apply,hC]

end NHBandPoisson
