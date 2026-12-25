module

public import NHBandPoisson.ResidualJacobian
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.Logic.Equiv.Set

/-! At the eigenpair constraint, the pinned Jacobian is a spectral invariant. -/

@[expose] public section

open scoped BigOperators Matrix

namespace NHBandPoisson

private theorem norm_det_sub_coordinate {I : Type*} [Fintype I] [DecidableEq I]
    (A : Matrix I I ℂ) (i : I) (hA : ∀ j, A j i = 0) :
    ‖(A - Matrix.vecMulVec (Pi.single i 1) (Pi.single i 1)).det‖ = ‖A.charpoly.coeff 1‖ := by
  classical
  let J : Type _ := {j : I // j = i}
  let K : Type _ := {j : I // j ≠ i}
  let e : J ⊕ K ≃ I := Equiv.sumCompl (fun j : I ↦ j = i)
  let B : Matrix J K ℂ := A.submatrix Subtype.val Subtype.val
  let C : Matrix K K ℂ := A.submatrix Subtype.val Subtype.val
  let E : Matrix I I ℂ := Matrix.vecMulVec (Pi.single i 1) (Pi.single i 1)
  have he₁ (j : J) : e (Sum.inl j) = i := j.property
  have he₂ (j : K) : e (Sum.inr j) = j.val := rfl
  have hJ (j : J) : j.val = i := j.property
  have hK (j : K) : j.val ≠ i := j.property
  have hJJ (a b : J) : a = b := Subtype.ext ((hJ a).trans (hJ b).symm)
  have hA' : A.submatrix e e = Matrix.fromBlocks (0 : Matrix J J ℂ) B 0 C := by
    ext r c
    cases r <;> cases c <;> simp [B, C, he₁, he₂, hA, hJ]
  have hE' : E.submatrix e e =
      Matrix.fromBlocks (1 : Matrix J J ℂ) (0 : Matrix J K ℂ) 0 (0 : Matrix K K ℂ) := by
    ext r c
    cases r <;> cases c <;>
      simp [E, he₁, he₂, Matrix.vecMulVec_apply, Matrix.one_apply, hK]
    exact hJJ _ _
  have hQ : (A - E).submatrix e e = Matrix.fromBlocks (-1 : Matrix J J ℂ) B 0 C := by
    ext r c
    have he : (A - E).submatrix e e r c = A.submatrix e e r c - E.submatrix e e r c := rfl
    rw [he, hA', hE']
    cases r <;> cases c <;> simp
  have hcard : Fintype.card J = 1 := Fintype.card_subtype_eq i
  have hpoly : A.charpoly = Polynomial.X * C.charpoly := by
    rw [← Matrix.charpoly_reindex e.symm A]
    change (A.submatrix e e).charpoly = _
    rw [hA', Matrix.charpoly_fromBlocks_zero₂₁, Matrix.charpoly_zero, hcard, pow_one]
  change ‖(A - E).det‖ = _
  rw [← Matrix.det_submatrix_equiv_self e (A - E), hQ, Matrix.det_fromBlocks_zero₂₁,
    norm_mul, Matrix.det_neg, Matrix.det_one, hcard, pow_one, mul_one, norm_neg, norm_one, one_mul,
    hpoly, show (1 : ℕ) = 0 + 1 by rfl, Polynomial.coeff_X_mul, Matrix.det_eq_sign_charpoly_coeff,
    norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]

variable {W ℓ : ℕ}

/-- The Jacobian modulus at a pinned eigenpair equals the modulus of the
linear coefficient of the shifted characteristic polynomial. -/
theorem norm_det_pinnedResidualJacobian_eq_charpoly_coeff (A : BandMatrix W ℓ)
    (i : Site W ℓ) (x : BandVector W ℓ) (h : A *ᵥ pinnedVector i x = x i • pinnedVector i x) :
    ‖(pinnedResidualJacobianMatrix A i x).det‖ =
      ‖(A - x i • 1).charpoly.coeff 1‖ := by
  let v := pinnedVector i x
  let B := A - x i • (1 : BandMatrix W ℓ)
  let e : BandVector W ℓ := Pi.single i 1
  let N := Matrix.vecMulVec (v - e) e
  let T : BandMatrix W ℓ := 1 + N
  let U : BandMatrix W ℓ := 1 - N
  have hBv : B *ᵥ v = 0 := by
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, show A *ᵥ v = x i • v from h, sub_self]
  have he (y : BandVector W ℓ) : e ⬝ᵥ y = y i := by
    simp [e, dotProduct, Pi.single_apply, Finset.sum_ite_eq']
  have hvi : v i = 1 := pinnedVector_at_pin _ _
  have hei : e i = 1 := by simp [e]
  have hOne (r : Site W ℓ) : (1 : BandMatrix W ℓ) r i = e r := by
    by_cases hr : r = i
    · subst r
      simp [e]
    · simp [e, hr]
  have hN : N * N = 0 := by
    rw [Matrix.vecMulVec_mul_vecMulVec, he]
    simp [hvi, hei]
  have hTU : T * U = 1 := by
    simp only [T, U, add_mul, mul_sub, Matrix.one_mul, Matrix.mul_one, hN]
    abel
  have hUdet : U.det = 1 := by
    have hcol : U = (1 : BandMatrix W ℓ).updateCol i ((2 : ℂ) • e - v) := by
      ext r c
      by_cases hc : c = i
      · subst c
        simp only [U, N, Matrix.sub_apply, Matrix.vecMulVec_apply, hei,
          Matrix.updateCol_self, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_one]
        rw [hOne]
        ring
      · simp [U, N, Matrix.updateCol_ne, Matrix.vecMulVec_apply, hc, e, Pi.single_apply]
    rw [hcol]
    have hs : (fun k ↦ ∑ j, ((2 : ℂ) • e - v) j • (1 : BandMatrix W ℓ) k j) =
        (2 : ℂ) • e - v := by
      funext k
      simp [Matrix.one_apply, smul_eq_mul]
    have hd := Matrix.det_updateCol_sum (1 : BandMatrix W ℓ) i ((2 : ℂ) • e - v)
    rw [hs, Matrix.det_one, Pi.sub_apply, Pi.smul_apply, hvi, hei, smul_eq_mul, smul_eq_mul, mul_one, mul_one] at hd
    convert hd using 1
    norm_num
  have hUv : U *ᵥ v = e := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.vecMulVec_mulVec, he, hvi]
    simp
  have hTe : T *ᵥ e = v := by
    rw [Matrix.add_mulVec, Matrix.one_mulVec, Matrix.vecMulVec_mulVec, he, hei]
    simp
  have hBT : B * T = B * pinnedTangentMatrix i := by
    rw [show T = pinnedTangentMatrix i + Matrix.vecMulVec v e by
      ext r c
      by_cases hc : c = i
      · subst c
        simp only [T, N, pinnedTangentMatrix, Matrix.add_apply, Matrix.vecMulVec_apply, hei, mul_one,
          Pi.sub_apply]
        rw [hOne, show (Matrix.diagonal (fun j : Site W ℓ ↦ if j = i then 0 else (1 : ℂ))) r i = 0 by
          simp [Matrix.diagonal_apply]]
        ring
      · by_cases hrc : r = c
        · subst r
          simp [T, N, pinnedTangentMatrix, Matrix.vecMulVec_apply, e, hc]
        · simp [T, N, pinnedTangentMatrix, Matrix.vecMulVec_apply, e, Pi.single_apply, hc, hrc]]
    rw [Matrix.mul_add, Matrix.mul_vecMulVec, hBv, Matrix.zero_vecMulVec, add_zero]
  let D := U * B * T
  have hD : ∀ j, D j i = 0 := by
    intro j
    have hh : D *ᵥ e = 0 := by
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hTe, hBv, Matrix.mulVec_zero]
    simpa only [e, Matrix.mulVec_single_one, Matrix.col_apply, Pi.zero_apply] using congrFun hh j
  have hJ : U * pinnedResidualJacobianMatrix A i x = D - Matrix.vecMulVec e e := by
    change U * (B * pinnedTangentMatrix i - Matrix.vecMulVec v e) = _
    rw [← hBT, Matrix.mul_sub, Matrix.mul_vecMulVec, hUv, ← Matrix.mul_assoc]
  have hpoly : D.charpoly = B.charpoly := by
    rw [Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hTU, Matrix.one_mul]
  have hjac := norm_det_sub_coordinate D i hD
  rw [← hJ, Matrix.det_mul, hUdet, one_mul, hpoly] at hjac
  exact hjac

end NHBandPoisson
