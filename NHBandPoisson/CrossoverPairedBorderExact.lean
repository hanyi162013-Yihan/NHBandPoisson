module

public import NHBandPoisson.CrossoverNormalCompressionExact
public import NHBandPoisson.GinibrePairedComplementCompression

/-! A paired normal space has even dimension, so the bordered
determinant is the complex compressed determinant with no sign. -/

@[expose] public noncomputable section

open Matrix

namespace NHBandPoisson

theorem det_ginibreNormalBorder_eq_compression_of_even
    {P N : Type*} [Fintype P] [Fintype N] [DecidableEq P] [DecidableEq N]
    (A : Matrix (N⊕P) (N⊕P) ℂ) (U : ComplexUnitary (N⊕P))
    (hN : Even (Fintype.card N)) :
    (ginibreNormalBorder A (ginibreNormalFrame U)).det=
      ((U.valᴴ*A*U.val).submatrix Sum.inr Sum.inr).det := by
  let W := ginibreNormalFrame U
  have hW : Wᴴ*W=1 := ginibreNormalFrame_adjoint_mul_self U
  have hId : (ginibreNormalBorder (1:Matrix (N⊕P) (N⊕P) ℂ) W).det=1 := by
    rw [ginibreNormalBorder,Matrix.det_fromBlocks_one₂₂,hW,zero_sub,Matrix.det_neg,Matrix.det_one,mul_one]
    exact hN.neg_one_pow
  have hSign := det_ginibreNormalBorder_eq_signed_compression (1:Matrix (N⊕P) (N⊕P) ℂ) U
  rw [hId,Matrix.mul_one,complexUnitary_conjTranspose_mul,Matrix.submatrix_one Sum.inr Sum.inr_injective,
    Matrix.det_one,mul_one] at hSign
  rw [det_ginibreNormalBorder_eq_signed_compression,← hSign,one_mul]

theorem det_ginibrePairedBorder_eq_compression
    {P N : Type*} [Fintype P] [Fintype N] [DecidableEq P] [DecidableEq N]
    (A : Matrix ((P⊕N)⊕(P⊕N)) ((P⊕N)⊕(P⊕N)) ℂ)
    (Q Y : Matrix (P⊕N) P ℂ) (V W : Matrix (P⊕N) N ℂ)
    (hQV : Matrix.fromCols Q V∈Matrix.unitaryGroup (P⊕N) ℂ)
    (hYW : Matrix.fromCols Y W∈Matrix.unitaryGroup (P⊕N) ℂ) :
    let B := Matrix.fromBlocks Q 0 0 Y
    let C := Matrix.fromBlocks V 0 0 W
    (Matrix.fromBlocks (0:Matrix (N⊕N) (N⊕N) ℂ) Cᴴ C A).det=(Bᴴ*A*B).det := by
  intro B C
  let e := ginibrePairedComplementOrder P N
  let T := Matrix.fromBlocks (Matrix.fromCols Q V) 0 0 (Matrix.fromCols Y W)
  have hT : Tᴴ*T=1 := by
    simp only [T,Matrix.fromBlocks_conjTranspose,Matrix.conjTranspose_zero,Matrix.fromBlocks_multiply,
      Matrix.zero_mul,Matrix.mul_zero,add_zero,zero_add,
      show (Matrix.fromCols Q V)ᴴ*Matrix.fromCols Q V=1 from Unitary.star_mul_self_of_mem hQV,
      show (Matrix.fromCols Y W)ᴴ*Matrix.fromCols Y W=1 from Unitary.star_mul_self_of_mem hYW,
      Matrix.fromBlocks_one]
  let U : ComplexUnitary ((N⊕N)⊕(P⊕P)) := ⟨T.submatrix e e,Matrix.mem_unitaryGroup_iff'.mpr (by
    change (T.submatrix e e)ᴴ*(T.submatrix e e)=1
    rw [Matrix.conjTranspose_submatrix,Matrix.submatrix_mul_equiv,hT,Matrix.submatrix_one_equiv])⟩
  have hFrame :
      ginibreNormalFrame U=C.submatrix e id := by
    have hf : U.val = Matrix.fromCols (C.submatrix e id) (B.submatrix e id) := by
      ext ((i|i)|(i|i)) ((j|j)|(j|j)) <;> rfl
    rw [ginibreNormalFrame,hf,ginibreNormalCoordinateEmbedding]
    rw [Matrix.fromCols_mul_fromRows,Matrix.mul_one,Matrix.mul_zero,add_zero]
  have hComp : (U.valᴴ*(A.submatrix e e)*U.val).submatrix Sum.inr Sum.inr=(Bᴴ*A*B) := by
    have hB : U.val.submatrix id Sum.inr=B.submatrix e id := by
      ext (i|i) (j|j)
      all_goals rcases i with i|i <;> rfl
    rw [Matrix.submatrix_mul _ _ Sum.inr id Sum.inr Function.bijective_id,
      Matrix.submatrix_mul _ _ Sum.inr id id Function.bijective_id,
      ← Matrix.conjTranspose_submatrix,hB,Matrix.submatrix_id_id,
      Matrix.conjTranspose_submatrix,Matrix.submatrix_mul_equiv,Matrix.submatrix_mul_equiv,
      Matrix.submatrix_id_id]
  let f := (Equiv.refl (N⊕N)).sumCongr e
  have hBorder :
      (Matrix.fromBlocks (0:Matrix (N⊕N) (N⊕N) ℂ) Cᴴ C A).submatrix f f=
        ginibreNormalBorder (A.submatrix e e) (ginibreNormalFrame U) := by
    rw [hFrame,ginibreNormalBorder,Matrix.conjTranspose_submatrix]
    ext (i|i) (j|j) <;> rfl
  rw [← Matrix.det_submatrix_equiv_self f,hBorder,
    det_ginibreNormalBorder_eq_compression_of_even _ _
      (by rw [Fintype.card_sum]; exact Even.add_self _),hComp]

end NHBandPoisson
