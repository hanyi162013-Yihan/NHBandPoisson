module

public import NHBandPoisson.ComplexUnitaryHaar
public import NHBandPoisson.Eigenvalues
public import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Eigenspace.Charpoly

/-! Orthonormalizing an ordered eigenbasis leaves the order of its
eigenvalues on the diagonal of the Schur form. -/

@[expose] public noncomputable section

open Matrix InnerProductSpace
open scoped Matrix BigOperators InnerProductSpace

namespace NHBandPoisson

variable {I : Type*} [Fintype I] [LinearOrder I]

set_option maxHeartbeats 1000000 in
theorem exists_unitary_upper_factor [LocallyFiniteOrderBot I] (V : Matrix I I ℂ) (hV : V.det ≠ 0) :
    ∃ U : ComplexUnitary I, ∃ T : Matrix I I ℂ,
      U.val * T = V ∧ T.IsUpperTriangular ∧ T.det ≠ 0 := by
  let E := EuclideanSpace ℂ I
  let b := (EuclideanSpace.basisFun I ℂ).toBasis
  let f (j : I) : E := WithLp.toLp 2 (fun i ↦ V i j)
  let Q := gramSchmidtOrthonormalBasis
    (finrank_euclideanSpace (𝕜 := ℂ) (ι := I)) f
  let U : ComplexUnitary I :=
    ⟨b.toMatrix Q.toBasis, (EuclideanSpace.basisFun I ℂ).toMatrix_orthonormalBasis_mem_unitary Q⟩
  let T := Q.toBasis.toMatrix f
  have hMul : U.val * T = V := by
    change b.toMatrix Q.toBasis * Q.toBasis.toMatrix f = V
    rw [Module.Basis.toMatrix_mul_toMatrix]
    ext i j
    rfl
  have hDet : T.det ≠ 0 := by
    intro h
    apply hV
    rw [← hMul,Matrix.det_mul,h,mul_zero]
  refine ⟨U,T,hMul,?_ ,hDet⟩
  exact gramSchmidtOrthonormalBasis_inv_isUpperTriangular _ f

theorem upperTriangular_nonsing_inv
    (T : Matrix I I ℂ) (hT : T.IsUpperTriangular) : T⁻¹.IsUpperTriangular := by
  intro i j hji
  let B := T.updateRow j (Pi.single i (1 : ℂ))
  have hB : B.IsUpperTriangular := by
    intro a b hba
    change T.updateRow j (Pi.single i (1 : ℂ)) a b = 0
    by_cases h : a = j
    · subst a
      rw [Matrix.updateRow_self]
      exact Pi.single_eq_of_ne (ne_of_lt (hba.trans hji)) _
    · rw [Matrix.updateRow_ne h]
      exact hT hba
  have h0 : B j j = 0 := by
    change T.updateRow j (Pi.single i (1 : ℂ)) j j = 0
    rw [Matrix.updateRow_self]
    exact Pi.single_eq_of_ne (ne_of_lt hji) _
  have hDet : B.det = 0 := by
    rw [Matrix.det_of_isUpperTriangular hB]
    exact Finset.prod_eq_zero (Finset.mem_univ j) h0
  rw [Matrix.inv_def, Matrix.smul_apply, Matrix.adjugate_apply]
  change _ • B.det = 0
  rw [hDet,smul_zero]

theorem upperTriangular_mul_apply_diag
    (A B : Matrix I I ℂ) (hA : A.IsUpperTriangular) (hB : B.IsUpperTriangular) (i : I) :
    (A * B) i i = A i i * B i i := by
  rw [Matrix.mul_apply,Finset.sum_eq_single i]
  · intro j _ hji
    rcases lt_or_gt_of_ne hji with h | h
    · rw [hA h,zero_mul]
    · rw [hB h,mul_zero]
  · simp

theorem exists_ordered_unitary_schur_of_eigenbasis [LocallyFiniteOrderBot I]
    (X V : Matrix I I ℂ) (z : I → ℂ)
    (hV : V.det ≠ 0) (hEig : X * V = V * diagonal z) :
    ∃ U : ComplexUnitary I, ∃ A : Matrix I I ℂ,
      X * U.val = U.val * A ∧ A.IsUpperTriangular ∧ ∀ i, A i i = z i := by
  obtain ⟨U,T,hVT,hT,hDet⟩ := exists_unitary_upper_factor V hV
  let D := diagonal z
  let A := (T * D) * T⁻¹
  have hD : D.IsUpperTriangular := fun _ _ h ↦ Matrix.diagonal_apply_ne _ (ne_of_gt h)
  have hTi := upperTriangular_nonsing_inv T hT
  have hTunit := isUnit_iff_ne_zero.mpr hDet
  have hMul : X * U.val = U.val * A := by
    have h : (X * U.val) * T = (U.val * T) * D := by
      rw [Matrix.mul_assoc, hVT, hEig]
    have hh := congrArg (fun M : Matrix I I ℂ ↦ M * T⁻¹) h
    rw [Matrix.mul_nonsing_inv_cancel_right _ _ hTunit] at hh
    simpa only [A,Matrix.mul_assoc] using hh
  refine ⟨U,A,hMul,(hT.mul hD).mul hTi,?_⟩
  intro i
  have hProd : T i i * T⁻¹ i i = 1 := by
    rw [← upperTriangular_mul_apply_diag T T⁻¹ hT hTi,
      Matrix.mul_nonsing_inv _ hTunit,Matrix.one_apply_eq]
  change ((T * D) * T⁻¹) i i = z i
  rw [upperTriangular_mul_apply_diag _ _ (hT.mul hD) hTi,
    upperTriangular_mul_apply_diag T D hT hD]
  change T i i * (diagonal z) i i * T⁻¹ i i = z i
  rw [Matrix.diagonal_apply_eq,mul_right_comm,hProd,one_mul]

/-- An injective ordering of the roots of the characteristic polynomial
gives an eigenbasis with those labels. -/
theorem exists_matrix_orderedEigenbasis {n : ℕ} (X : Matrix (Fin n) (Fin n) ℂ)
    (z : Fin n → ℂ) (hz : Function.Injective z)
    (hroot : ∀ i, X.charpoly.IsRoot (z i)) :
    ∃ V : Matrix (Fin n) (Fin n) ℂ, V.det ≠ 0 ∧ X * V = V * Matrix.diagonal z := by
  have hEig (i : Fin n) : Module.End.HasEigenvalue X.toLin' (z i) := by
    rw [Module.End.hasEigenvalue_iff_isRoot_charpoly,Matrix.charpoly_toLin']
    exact hroot i
  choose v hv using fun i ↦ (hEig i).exists_hasEigenvector
  let V : Matrix (Fin n) (Fin n) ℂ := .of fun i j ↦ v j i
  have hLI : LinearIndependent ℂ V.col :=
    Module.End.eigenvectors_linearIndependent' X.toLin' z hz v hv
  have hU : IsUnit V := Matrix.linearIndependent_col_iff_isUnit.mp hLI
  have hdet : V.det ≠ 0 := isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det V).mp hU)
  refine ⟨V,hdet,?_⟩
  ext i j
  rw [Matrix.mul_diagonal]
  have h := congrFun (hv j).apply_eq_smul i
  change (X *ᵥ v j) i = z j * v j i at h
  change (X *ᵥ v j) i = v j i * z j
  exact h.trans (mul_comm _ _)

theorem exists_ordered_unitary_schur_of_simple_roots {n : ℕ}
    (X : Matrix (Fin n) (Fin n) ℂ) (z : Fin n → ℂ) (hz : Function.Injective z)
    (hroot : ∀ i, X.charpoly.IsRoot (z i)) :
    ∃ U : ComplexUnitary (Fin n), ∃ A : Matrix (Fin n) (Fin n) ℂ,
      X * U.val = U.val * A ∧ A.IsUpperTriangular ∧ ∀ i, A i i = z i := by
  obtain ⟨V,hV,hEig⟩ := exists_matrix_orderedEigenbasis X z hz hroot
  exact exists_ordered_unitary_schur_of_eigenbasis X V z hV hEig

theorem exists_ordered_unitary_schur_of_charpoly_separable {n : ℕ}
    (X : Matrix (Fin n) (Fin n) ℂ) (hX : X.charpoly.Separable) :
    ∃ U : ComplexUnitary (Fin n), ∃ A : Matrix (Fin n) (Fin n) ℂ,
      X * U.val = U.val * A ∧ A.IsUpperTriangular ∧
        ∀ i : Fin n, A i i = orderedEigenvalues X (Fin.cast (Fintype.card_fin n).symm i) := by
  apply exists_ordered_unitary_schur_of_simple_roots
  · exact (orderedEigenvalues_injective_of_separable hX).comp
      (Fin.cast_injective (Fintype.card_fin n).symm)
  · intro i
    exact orderedEigenvalues_isRoot X _

end NHBandPoisson
