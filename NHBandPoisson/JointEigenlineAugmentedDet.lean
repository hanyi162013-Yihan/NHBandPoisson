module

public import NHBandPoisson.JointEigenlineJacobianBlocks

/-! The determinant after adding the outer product of the normalized
left and right eigenlines is the reduced determinant in orthonormal
coordinates, up to a unit complex factor. -/

@[expose] public section

open scoped Matrix ComplexConjugate

namespace NHBandPoisson

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem jointEigenlineAugmentedDet_eq_frame (Y U V : Matrix (ι ⊕ Unit) (ι ⊕ Unit) ℂ)
    (hU : Uᴴ*U=1) (hV : Vᴴ*V=1)
    (hR : Y*ᵥU.col (.inr ())=0) (hL : star (V.col (.inr ()))ᵥ*Y=0) :
    Vᴴ*(Y+Matrix.vecMulVec (V.col (.inr ())) (star (U.col (.inr ()))))*U=
      Matrix.fromBlocks (jointReducedMatrix Y U V) 0 0 1 := by
  let a : ι ⊕ Unit := .inr ()
  have hCol : Vᴴ*ᵥV.col a=Pi.single a 1 := by
    funext i
    have h := congrArg (fun M : Matrix (ι ⊕ Unit) (ι ⊕ Unit) ℂ ↦ M i a) hV
    simpa only [Matrix.mulVec,dotProduct,Matrix.col,Matrix.transpose_apply,Matrix.mul_apply,Matrix.one_apply,Pi.single_apply] using h
  have hRow : star (U.col a) ᵥ* U=Pi.single a 1 := by
    funext j
    have h := congrArg (fun M : Matrix (ι ⊕ Unit) (ι ⊕ Unit) ℂ ↦ M a j) hU
    simpa only [Matrix.vecMul,dotProduct,Matrix.col,Matrix.transpose_apply,Pi.star_apply,Matrix.mul_apply,Matrix.conjTranspose_apply,
      Matrix.one_apply,Pi.single_apply,eq_comm] using h
  have hZR (i : ι ⊕ Unit) : (Vᴴ*Y*U) i a=0 := by
    change ((Vᴴ*Y)*ᵥ U.col a) i=0
    rw [← Matrix.mulVec_mulVec,hR,Matrix.mulVec_zero,Pi.zero_apply]
  have hZL (j : ι ⊕ Unit) : (Vᴴ*Y*U) a j=0 := by
    rw [Matrix.mul_assoc]
    change (star (V.col a)ᵥ*(Y*U)) j=0
    rw [← Matrix.vecMul_vecMul,hL,Matrix.zero_vecMul,Pi.zero_apply]
  have hAnchor : Vᴴ*Matrix.vecMulVec (V.col a) (star (U.col a))*U=
      Matrix.vecMulVec (Pi.single a 1) (Pi.single a 1) := by
    rw [Matrix.mul_vecMulVec,Matrix.vecMulVec_mul,hCol,hRow]
  change Vᴴ*(Y+Matrix.vecMulVec (V.col a) (star (U.col a)))*U=_
  rw [Matrix.mul_add,Matrix.add_mul,hAnchor]
  ext i j
  rcases i with i | i <;> rcases j with j | j
  · simp [jointReducedMatrix,Matrix.vecMulVec_apply,a]
  · cases j
    simp [hZR,jointReducedMatrix,Matrix.vecMulVec_apply,a]
  · cases i
    simp [hZL,jointReducedMatrix,Matrix.vecMulVec_apply,a]
  · cases i
    cases j
    simp [hZR,Matrix.vecMulVec_apply,a]

theorem norm_det_jointEigenlineAugmented_eq_reduced (Y U V : Matrix (ι ⊕ Unit) (ι ⊕ Unit) ℂ)
    (hU : Uᴴ*U=1) (hV : Vᴴ*V=1)
    (hR : Y*ᵥU.col (.inr ())=0) (hL : star (V.col (.inr ()))ᵥ*Y=0) :
    ‖(Y+Matrix.vecMulVec (V.col (.inr ())) (star (U.col (.inr ())))).det‖=
      ‖(jointReducedMatrix Y U V).det‖ := by
  have h₁ : Uᴴ*(Uᴴ)ᴴ=1 := by simpa only [Matrix.conjTranspose_conjTranspose] using hU
  have h₂ : Vᴴ*(Vᴴ)ᴴ=1 := by simpa only [Matrix.conjTranspose_conjTranspose] using hV
  have hUV : ‖U.det‖=1 := by
    have h := norm_det_eq_one_of_mul_conjTranspose Uᴴ h₁
    simpa only [Matrix.det_conjTranspose,norm_star] using h
  have h := congrArg (fun A : Matrix (ι ⊕ Unit) (ι ⊕ Unit) ℂ ↦ ‖A.det‖)
    (jointEigenlineAugmentedDet_eq_frame Y U V hU hV hR hL)
  simpa only [Matrix.det_mul,norm_mul,norm_det_eq_one_of_mul_conjTranspose Vᴴ h₂,hUV,one_mul,mul_one,
    Matrix.det_fromBlocks_zero₂₁,Matrix.det_one] using h

end NHBandPoisson
