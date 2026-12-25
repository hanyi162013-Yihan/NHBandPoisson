module

public import NHBandPoisson.GinibreComplementaryMinor

/-! The site-edge expression for the compressed scalar special determinant. -/

@[expose] public noncomputable section

open Matrix

namespace NHBandPoisson

variable {V E I : Type*} [Fintype V] [Fintype E] [Fintype I]
  [DecidableEq I] [DecidableEq V] [DecidableEq E]

def ginibreSpecialSiteEdgeCompressed
    (B : Matrix V V ℂ) (Θ : Matrix V E ℂ) (K : Matrix E E ℂ) (a : ℂ)
    (Q : Matrix V I ℂ) (Y : Matrix E I ℂ) : Matrix (I ⊕ I) (I ⊕ I) ℂ :=
  Matrix.fromBlocks (Qᴴ*B*Q) (a • (Qᴴ*Θ*Y))
    ((-star a) • (Yᴴ*Θᴴ*Q)) (Yᴴ*K*Y)

def ginibreSpecialSiteCompressed
    (B : Matrix V V ℂ) (Θ : Matrix V E ℂ) (K : Matrix E E ℂ) (D : Matrix E V ℂ)
    (a : ℂ) (Q : Matrix V I ℂ) : Matrix (I ⊕ I) (I ⊕ I) ℂ :=
  Matrix.fromBlocks (Qᴴ*B*Q) (a • (Qᴴ*(Θ*D)*Q))
    ((-star a) • (Qᴴ*(Θ*D)ᴴ*Q)) (Qᴴ*(Dᴴ*K*D)*Q)

theorem det_ginibreSpecialSiteCompressed
    (B : Matrix V V ℂ) (Θ : Matrix V E ℂ) (K : Matrix E E ℂ) (D : Matrix E V ℂ)
    (a : ℂ) (Q : Matrix V I ℂ) (Y : Matrix E I ℂ) (hRan : D*Q=Y*(Yᴴ*D*Q)) :
    (ginibreSpecialSiteCompressed B Θ K D a Q).det =
      (‖(Yᴴ*D*Q).det‖^2:ℝ) • (ginibreSpecialSiteEdgeCompressed B Θ K a Q Y).det := by
  let S := Yᴴ*D*Q
  have hRan' : D*Q=Y*S := hRan
  have hAdj : Qᴴ*Dᴴ=Sᴴ*Yᴴ := by
    have h := congrArg Matrix.conjTranspose hRan'
    simpa only [Matrix.conjTranspose_mul] using h
  have hTop : a • (Qᴴ*(Θ*D)*Q) = (a • (Qᴴ*Θ*Y))*S := by
    rw [Matrix.smul_mul]
    have h : Qᴴ*(Θ*D)*Q=(Qᴴ*Θ)*(D*Q) := by simp only [Matrix.mul_assoc]
    rw [h,hRan']
    simp only [Matrix.mul_assoc]
  have hBot : (-star a) • (Qᴴ*(Θ*D)ᴴ*Q)=Sᴴ*((-star a) • (Yᴴ*Θᴴ*Q)) := by
    rw [Matrix.mul_smul,Matrix.conjTranspose_mul]
    have h : Qᴴ*(Dᴴ*Θᴴ)*Q=(Qᴴ*Dᴴ)*Θᴴ*Q := by simp only [Matrix.mul_assoc]
    rw [h,hAdj]
    simp only [Matrix.mul_assoc]
  have hDiag : Qᴴ*(Dᴴ*K*D)*Q=Sᴴ*(Yᴴ*K*Y)*S := by
    have h : Qᴴ*(Dᴴ*K*D)*Q=(Qᴴ*Dᴴ)*K*(D*Q) := by simp only [Matrix.mul_assoc]
    rw [h,hAdj,hRan']
    simp only [Matrix.mul_assoc]
  rw [ginibreSpecialSiteCompressed,ginibreSpecialSiteEdgeCompressed,hTop,hBot,hDiag]
  exact det_ginibreEdgeCongruence _ _ _ _ S

theorem det_ginibreRankCompletion
    {R : Type*} [CommRing R]
    (A : Matrix V V R) (X : Matrix V I R) (Y : Matrix I V R) (C : Matrix I I R)
    (hC : IsUnit C.det) :
    (Matrix.fromBlocks (A+X*Y) (X*C) Y C).det = A.det*C.det := by
  have hS : (Matrix.fromBlocks (A+X*Y) (X*C) Y C).det =
      C.det*(A+X*Y-(X*C)*C⁻¹*Y).det := by
    let : Invertible C := invertibleOfLeftInverse C C⁻¹ (Matrix.nonsing_inv_mul _ hC)
    rw [Matrix.det_fromBlocks₂₂,invOf_eq_left_inv (Matrix.nonsing_inv_mul _ hC)]
  rw [hS,Matrix.mul_assoc X C C⁻¹,Matrix.mul_nonsing_inv _ hC,Matrix.mul_one,add_sub_cancel_right,mul_comm]

end NHBandPoisson
