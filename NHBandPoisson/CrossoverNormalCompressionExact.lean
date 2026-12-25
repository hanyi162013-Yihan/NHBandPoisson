module

public import NHBandPoisson.GinibreNormalCompressionCore

/-! The bordered formula gives the compressed determinant with a
fixed unit-modulus sign. This sign is independent of the perturbation. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators ComplexConjugate

namespace NHBandPoisson

variable {F J : Type*} [Fintype F] [DecidableEq F] [Fintype J] [DecidableEq J]
local notation "I" => F⊕J
local notation "N" => F⊕(F⊕J)
local notation "M" => Matrix I I ℂ

def ginibreNormalBorderPermutation (F J : Type*) : Equiv.Perm (F⊕(F⊕J)) :=
  (Equiv.sumAssoc F F J).symm.trans (((Equiv.sumComm F F).sumCongr (Equiv.refl J)).trans
    (Equiv.sumAssoc F F J))

def ginibreNormalBorderSign (F J : Type*) [Fintype F] [DecidableEq F] [Fintype J] [DecidableEq J] : ℂ :=
  ((Equiv.Perm.sign (ginibreNormalBorderPermutation F J):ℤ):ℂ)

theorem ginibreNormalBorderSign_sq :
    ginibreNormalBorderSign F J^2=1 := by
  unfold ginibreNormalBorderSign
  rcases Int.units_eq_one_or (Equiv.Perm.sign (ginibreNormalBorderPermutation F J)) with h|h
  · simp [h]
  · simp [h]

theorem norm_ginibreNormalBorderSign :
    ‖ginibreNormalBorderSign F J‖=1 := by
  unfold ginibreNormalBorderSign
  rcases Int.units_eq_one_or (Equiv.Perm.sign (ginibreNormalBorderPermutation F J)) with h|h
  · simp [h]
  · simp [h]

private theorem det_ginibreNormalCoordinateBorder (A : M) :
    (ginibreNormalBorder A ginibreNormalCoordinateEmbedding).det =
      ginibreNormalBorderSign F J*(A.submatrix Sum.inr Sum.inr).det := by
  let e := ginibreNormalBorderPermutation F J
  let B := ginibreNormalBorder A ginibreNormalCoordinateEmbedding
  have h : B.submatrix id e =
      Matrix.fromBlocks (1 : Matrix F F ℂ) 0
        (Matrix.fromRows (A.submatrix Sum.inl Sum.inl) (A.submatrix Sum.inr Sum.inl))
        (Matrix.fromBlocks (1 : Matrix F F ℂ) (A.submatrix Sum.inl Sum.inr)
          0 (A.submatrix Sum.inr Sum.inr)) := by
    ext (i|i|i) (j|j|j)
    all_goals try rfl
    all_goals simp [B,e,ginibreNormalBorderPermutation,ginibreNormalBorder,ginibreNormalCoordinateEmbedding,
      Matrix.fromRows,Matrix.conjTranspose_apply]
    · change (star ((1 : Matrix F F ℂ) j i)) = _
      rw [← Matrix.conjTranspose_apply,Matrix.conjTranspose_one]
    · rfl
  have hDet : (B.submatrix id e).det=(A.submatrix Sum.inr Sum.inr).det := by
    rw [h,Matrix.det_fromBlocks_zero₁₂,Matrix.det_fromBlocks_zero₂₁,Matrix.det_one,one_mul,one_mul]
  rw [Matrix.det_permute' e B] at hDet
  change ginibreNormalBorderSign F J*B.det=(A.submatrix Sum.inr Sum.inr).det at hDet
  change B.det=_
  rw [← hDet,← mul_assoc,← pow_two,ginibreNormalBorderSign_sq,one_mul]

theorem det_ginibreNormalBorder_eq_signed_compression (A : M) (U : ComplexUnitary I) :
    (ginibreNormalBorder A (ginibreNormalFrame U)).det =
      ginibreNormalBorderSign F J*((U.valᴴ*A*U.val).submatrix Sum.inr Sum.inr).det := by
  let P := ginibreNormalCoordinateEmbedding (F:=F) (J:=J)
  let W := ginibreNormalFrame U
  let D : Matrix N N ℂ := Matrix.fromBlocks (1:Matrix F F ℂ) 0 0 U.val
  have hW : U.valᴴ*W=P := by
    unfold W ginibreNormalFrame P
    rw [← Matrix.mul_assoc,complexUnitary_conjTranspose_mul U,Matrix.one_mul]
  have hW' : Wᴴ*U.val=Pᴴ := by
    rw [← hW,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose]
  have h : Dᴴ*ginibreNormalBorder A W*D=ginibreNormalBorder (U.valᴴ*A*U.val) P := by
    simp only [D,ginibreNormalBorder,Matrix.fromBlocks_conjTranspose,Matrix.conjTranspose_one,
      Matrix.conjTranspose_zero,Matrix.fromBlocks_multiply,Matrix.mul_zero,Matrix.zero_mul,
      Matrix.one_mul,Matrix.mul_one,zero_add,add_zero,hW,hW']
  have hD : Dᴴ*D=1 := by
    simp [D,Matrix.fromBlocks_conjTranspose,Matrix.fromBlocks_multiply,Matrix.fromBlocks_one,
      complexUnitary_conjTranspose_mul U]
  have hD' := congrArg Matrix.det hD
  rw [Matrix.det_mul,Matrix.det_one] at hD'
  have hDet := congrArg Matrix.det h
  rw [Matrix.det_mul,Matrix.det_mul,mul_right_comm,hD',one_mul,det_ginibreNormalCoordinateBorder] at hDet
  exact hDet

theorem det_ginibreNormalCompression_div_eq_normalized_border
    (A E : M) (U : ComplexUnitary I) (ω : ℂ) (hA : IsUnit A.det) :
    ((U.valᴴ*(A+ω • E)*U.val).submatrix Sum.inr Sum.inr).det/A.det =
      ginibreNormalBorderSign F J*((1:Matrix N N ℂ)+
        ginibreNormalizedBorderMain A E (ginibreNormalFrame U) ω).det := by
  have hEq := ginibreNormalBorder_eq_factor A E 0 (ginibreNormalFrame U) ω hA
  have hZero : ginibreNormalizedBorderReset (F:=F) (J:=J) A 0 ω=0 := by
    simp [ginibreNormalizedBorderReset]
  simp only [add_zero,hZero] at hEq
  have h := congrArg Matrix.det hEq
  rw [det_ginibreNormalBorder_eq_signed_compression,Matrix.det_mul,Matrix.det_fromBlocks_zero₂₁,
    Matrix.det_one,one_mul] at h
  have h' := congrArg (ginibreNormalBorderSign F J * ·) h
  rw [← mul_assoc,← pow_two,ginibreNormalBorderSign_sq,one_mul] at h'
  rw [div_eq_iff hA.ne_zero,h']
  ring

end NHBandPoisson
