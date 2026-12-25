module

public import NHBandPoisson.SchurFlagTriangularEigenbasis
public import NHBandPoisson.SchurFlagRankPolynomial

/-! The adjugate frame and every Schur frame of the same ordered
eigenvalues differ by an invertible upper-triangular factor. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators Matrix

namespace NHBandPoisson

variable {n k : ℕ} {J : Type*} [Fintype J] [DecidableEq J]

def schurFlagAdjugateFrame (X : Matrix J J ℂ) (w : J) (z : Fin k → ℂ) :
    Matrix J (Fin k) ℂ :=
  .of fun r j ↦ (z j • 1 - X).adjugate r w

theorem schurFlagAdjugateFrame_col_eigen (X : Matrix J J ℂ)
    (w : J) (z : Fin k → ℂ) (j : Fin k) (hz : X.charpoly.IsRoot (z j)) :
    X *ᵥ (schurFlagAdjugateFrame X w z).col j = z j • (schurFlagAdjugateFrame X w z).col j := by
  let A := z j • (1 : Matrix J J ℂ) - X
  have hScalar : Matrix.scalar J (z j) = z j • (1 : Matrix J J ℂ) := by
    ext i l
    by_cases h : i = l <;> simp [Matrix.scalar_apply,h]
  have hdet : A.det = 0 := by
    have h : X.charpoly.eval (z j) = 0 := hz
    rwa [Matrix.eval_charpoly,hScalar] at h
  have h := Matrix.mul_adjugate A
  rw [hdet,zero_smul] at h
  let v := (schurFlagAdjugateFrame X w z).col j
  have hv : A *ᵥ v = 0 := by
    funext i
    exact congrArg (fun M : Matrix J J ℂ ↦ M i w) h
  change (z j • 1 - X) *ᵥ v = 0 at hv
  rw [Matrix.sub_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec,sub_eq_zero] at hv
  exact hv.symm

/-- An invariant full-rank frame with simple ordered diagonal is obtained
from the corresponding adjugate frame by an upper-triangular basis change. -/
theorem exists_schurFlagAdjugateFrame_upper_factor
    (X : Matrix J J ℂ) (hX : X.charpoly.Separable)
    (w : J) (z : Fin k → ℂ) (hz : ∀ j, X.charpoly.IsRoot (z j)) (hi : Function.Injective z)
    (V : Matrix J (Fin k) ℂ) (hV : Function.Injective V.mulVec)
    (A : Matrix (Fin k) (Fin k) ℂ) (hA : A.IsUpperTriangular) (hDiag : ∀ j, A j j = z j)
    (hXV : X*V = V*A)
    (hAdj : ∀ j, (schurFlagAdjugateFrame X w z).col j ≠ 0) :
    ∃ S : Matrix (Fin k) (Fin k) ℂ, S.IsUpperTriangular ∧ S.det ≠ 0 ∧
      V = schurFlagAdjugateFrame X w z * S := by
  let F := schurFlagAdjugateFrame X w z
  have hD : (fun j ↦ A j j) = z := funext hDiag
  obtain ⟨T,hT,hTdet,hTA⟩ := exists_flagUpperTriangularEigenbasis A hA (hD.symm ▸ hi)
  rw [hD] at hTA
  have hE : X * (V*T) = (V*T) * Matrix.diagonal z := by
    rw [← Matrix.mul_assoc X V, hXV, Matrix.mul_assoc V A, hTA, Matrix.mul_assoc]
  have hCol (j : Fin k) : X *ᵥ (V*T).col j = z j • (V*T).col j := by
    funext r
    have h := congrArg (fun M : Matrix J (Fin k) ℂ ↦ M r j) hE
    rw [Matrix.mul_diagonal] at h
    exact h.trans (mul_comm _ _)
  have hNZ (j : Fin k) : (V*T).col j ≠ 0 := by
    intro h
    have ht : T.col j = 0 := hV (h.trans (Matrix.mulVec_zero _).symm)
    exact (Matrix.linearIndependent_cols_of_det_ne_zero hTdet).ne_zero j ht
  choose c hc using fun j ↦ exists_smul_eq_of_simple_matrix_eigenvectors X hX
    (z j) (F.col j) ((V*T).col j) (hAdj j) (schurFlagAdjugateFrame_col_eigen X w z j (hz j)) (hCol j)
  have hcn (j : Fin k) : c j ≠ 0 := fun he ↦ hNZ j (by rw [← hc j,he,zero_smul])
  have hM : V*T = F * Matrix.diagonal c := by
    ext r j
    rw [Matrix.mul_diagonal]
    have h := congrFun (hc j) r
    exact h.symm.trans (mul_comm _ _)
  let S := Matrix.diagonal c * T⁻¹
  have hsTri : S.IsUpperTriangular :=
    (show (Matrix.diagonal c).IsUpperTriangular from fun _ _ h ↦
      Matrix.diagonal_apply_ne _ (ne_of_gt h)).mul (upperTriangular_nonsing_inv T hT)
  have hsDet : S.det ≠ 0 := by
    change (Matrix.diagonal c * T⁻¹).det ≠ 0
    rw [Matrix.det_mul,Matrix.det_diagonal,Matrix.det_nonsing_inv,Ring.inverse_eq_inv]
    exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr (fun j _ ↦ hcn j)) (inv_ne_zero hTdet)
  refine ⟨S,hsTri,hsDet,?_⟩
  have he := congrArg (· * T⁻¹) hM
  rw [Matrix.mul_nonsing_inv_cancel_right _ _ (isUnit_iff_ne_zero.mpr hTdet),Matrix.mul_assoc] at he
  exact he

theorem det_schurFlagFrame_minor_ne_zero
    (X : Matrix (Fin n) (Fin n) ℂ) (hX : X.charpoly.Separable)
    (w : Fin n) (z : Fin k → ℂ) (hz : ∀ j, X.charpoly.IsRoot (z j)) (hi : Function.Injective z)
    (V : Matrix (Fin n) (Fin k) ℂ) (hV : Function.Injective V.mulVec)
    (A : Matrix (Fin k) (Fin k) ℂ) (hA : A.IsUpperTriangular) (hDiag : ∀ j, A j j = z j)
    (hXV : X*V = V*A) (q : Fin k ↪ Fin n)
    (hQ : (schurFlagAdjugateMinor X w q z).det ≠ 0) :
    (V.submatrix q id).det ≠ 0 := by
  have hAdj (j : Fin k) : (schurFlagAdjugateFrame X w z).col j ≠ 0 := by
    intro h
    apply (Matrix.linearIndependent_cols_of_det_ne_zero hQ).ne_zero j
    funext r
    exact congrFun h (q r)
  obtain ⟨S,_,hS,hVeq⟩ := exists_schurFlagAdjugateFrame_upper_factor X hX w z hz hi V hV
    A hA hDiag hXV hAdj
  have he : V.submatrix q id = schurFlagAdjugateMinor X w q z * S := by
    rw [hVeq]
    rfl
  rw [he,Matrix.det_mul]
  exact mul_ne_zero hQ hS

end NHBandPoisson
