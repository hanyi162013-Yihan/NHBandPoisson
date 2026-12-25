module

public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import NHBandPoisson.UnitaryHaarSymmetries

/-! Jacobi's complementary-minor identity for the compressed special determinant. -/

@[expose] public noncomputable section

open Matrix

namespace NHBandPoisson

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

theorem det_toBlocks₁₁_eq_det_mul_inv_toBlocks₂₂ {R : Type*} [CommRing R]
    (A : Matrix (I ⊕ J) (I ⊕ J) R) (hA : IsUnit A.det) :
    A.toBlocks₁₁.det=A.det*(A⁻¹).toBlocks₂₂.det := by
  let P := Matrix.fromBlocks (1 : Matrix I I R) (0 : Matrix I J R) (0 : Matrix J I R) (0 : Matrix J J R)
  let Q := Matrix.fromBlocks (0 : Matrix I I R) (0 : Matrix I J R) (0 : Matrix J I R) (1 : Matrix J J R)
  have hP : A*P = Matrix.fromBlocks A.toBlocks₁₁ 0 A.toBlocks₂₁ 0 := by
    unfold P
    conv_lhs => rw [← Matrix.fromBlocks_toBlocks A]
    simp only [Matrix.fromBlocks_multiply,Matrix.one_mul,Matrix.mul_one,Matrix.mul_zero,add_zero]
  have hQ : A⁻¹*Q = Matrix.fromBlocks 0 (A⁻¹).toBlocks₁₂ 0 (A⁻¹).toBlocks₂₂ := by
    unfold Q
    conv_lhs => rw [← Matrix.fromBlocks_toBlocks A⁻¹]
    simp only [Matrix.fromBlocks_multiply,Matrix.one_mul,Matrix.mul_one,Matrix.mul_zero,zero_add]
  have hB : A*P+Q = Matrix.fromBlocks A.toBlocks₁₁ 0 A.toBlocks₂₁ 1 := by
    unfold Q
    rw [hP,Matrix.fromBlocks_add]
    simp
  have hC : P+A⁻¹*Q = Matrix.fromBlocks 1 (A⁻¹).toBlocks₁₂ 0 (A⁻¹).toBlocks₂₂ := by
    unfold P
    rw [hQ,Matrix.fromBlocks_add]
    simp
  have hAC : A*(P+A⁻¹*Q)=A*P+Q := by
    rw [Matrix.mul_add,← Matrix.mul_assoc A A⁻¹ Q,Matrix.mul_nonsing_inv _ hA,Matrix.one_mul]
  calc
    _ = (A*P+Q).det := by rw [hB,Matrix.det_fromBlocks_zero₁₂,Matrix.det_one,mul_one]
    _ = (A*(P+A⁻¹*Q)).det := by rw [hAC]
    _ = _ := by rw [Matrix.det_mul,hC,Matrix.det_fromBlocks_zero₂₁,Matrix.det_one,one_mul]

theorem det_toBlocks₁₁_unitaryCompression (A : Matrix (I ⊕ J) (I ⊕ J) ℂ)
    (u : ComplexUnitary (I ⊕ J)) (hA : IsUnit A.det) :
    (u.valᴴ*A*u.val).toBlocks₁₁.det=A.det*(u.valᴴ*A⁻¹*u.val).toBlocks₂₂.det := by
  let B := u.valᴴ*A*u.val
  let C := u.valᴴ*A⁻¹*u.val
  have hU : u.val*u.valᴴ=1 := Unitary.mul_star_self_of_mem u.property
  have hV : u.valᴴ*u.val=1 := Unitary.star_mul_self_of_mem u.property
  have hBC : B*C=1 := by
    calc
      _ = u.valᴴ*A*(u.val*u.valᴴ)*A⁻¹*u.val := by unfold B C; noncomm_ring
      _ = _ := by rw [hU,Matrix.mul_one,Matrix.mul_assoc u.valᴴ A A⁻¹,
        Matrix.mul_nonsing_inv _ hA,Matrix.mul_one,hV]
  have hI : B⁻¹=C := Matrix.inv_eq_right_inv hBC
  have hDet : B.det=A.det := by
    unfold B
    rw [Matrix.det_mul,Matrix.det_mul,mul_right_comm,← Matrix.det_mul,hV,Matrix.det_one,one_mul]
  change B.toBlocks₁₁.det=A.det*C.toBlocks₂₂.det
  rw [det_toBlocks₁₁_eq_det_mul_inv_toBlocks₂₂ B (hDet.symm ▸ hA),hDet,hI]

theorem det_ginibreEdgeCongruence
    (A : Matrix I I ℂ) (B : Matrix I J ℂ) (C : Matrix J I ℂ) (D S : Matrix J J ℂ) :
    (Matrix.fromBlocks A (B*S) (Sᴴ*C) (Sᴴ*D*S)).det =
      (‖S.det‖^2:ℝ) • (Matrix.fromBlocks A B C D).det := by
  let L := Matrix.fromBlocks (1 : Matrix I I ℂ) (0 : Matrix I J ℂ) (0 : Matrix J I ℂ) Sᴴ
  let R := Matrix.fromBlocks (1 : Matrix I I ℂ) (0 : Matrix I J ℂ) (0 : Matrix J I ℂ) S
  have h : L*(Matrix.fromBlocks A B C D)*R = Matrix.fromBlocks A (B*S) (Sᴴ*C) (Sᴴ*D*S) := by
    unfold L R
    simp only [Matrix.fromBlocks_multiply,Matrix.one_mul,Matrix.mul_one,Matrix.mul_zero,
      Matrix.zero_mul,add_zero,zero_add]
  have hL : L.det = (Sᴴ).det := by
    unfold L
    rw [Matrix.det_fromBlocks_zero₂₁,Matrix.det_one,one_mul]
  have hR : R.det = S.det := by
    unfold R
    rw [Matrix.det_fromBlocks_zero₂₁,Matrix.det_one,one_mul]
  rw [← h,Matrix.det_mul,Matrix.det_mul,hL,hR,mul_right_comm,Matrix.det_conjTranspose]
  rw [mul_comm (star S.det),Complex.star_def,Complex.mul_conj,Complex.sq_norm,Complex.real_smul]

end NHBandPoisson
