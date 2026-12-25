module

public import NHBandPoisson.CrossoverStateFeedbackPerturbation

/-! Unequal left and right frame changes act on the two borders
independently, without changing the determinant when the phases cancel. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators

namespace NHBandPoisson

variable {I N : Type*} [Fintype I] [Fintype N] [DecidableEq I] [DecidableEq N]
local notation "M" => Matrix I I ℂ
local notation "D" => Matrix I N ℂ
local notation "B" => Matrix N I ℂ

theorem det_crossoverTwoSidedBorder_submatrix_equiv
    {J : Type*} [Fintype J] [DecidableEq J] (e : J≃I) (A : M) (U : D) (V : B) :
    (Matrix.fromBlocks (0:Matrix N N ℂ) (V.submatrix id e) (U.submatrix e id) (A.submatrix e e)).det=
      (Matrix.fromBlocks (0:Matrix N N ℂ) V U A).det := by
  let q := (Equiv.refl N).sumCongr e
  have h :
      (Matrix.fromBlocks (0:Matrix N N ℂ) V U A).submatrix q q=
        Matrix.fromBlocks (0:Matrix N N ℂ) (V.submatrix id e) (U.submatrix e id) (A.submatrix e e) := by
    ext (i|i) (j|j) <;> rfl
  rw [← h,Matrix.det_submatrix_equiv_self]

theorem det_crossoverTwoSidedBorder_transform
    (A L R : M) (U : D) (V : B) (h : L.det*R.det=1) :
    (Matrix.fromBlocks (0:Matrix N N ℂ) (V*R) (L*U) (L*A*R)).det=
      (Matrix.fromBlocks (0:Matrix N N ℂ) V U A).det := by
  let L₀ := Matrix.fromBlocks (1:Matrix N N ℂ) 0 0 L
  let R₀ := Matrix.fromBlocks (1:Matrix N N ℂ) 0 0 R
  let T := Matrix.fromBlocks (0:Matrix N N ℂ) V U A
  have hT : Matrix.fromBlocks (0:Matrix N N ℂ) (V*R) (L*U) (L*A*R)=L₀*T*R₀ := by
    simp only [L₀,R₀,T,Matrix.fromBlocks_multiply,Matrix.zero_mul,Matrix.mul_zero,
      Matrix.one_mul,Matrix.mul_one,zero_add,add_zero]
  rw [hT,Matrix.det_mul,Matrix.det_mul,show L₀.det=L.det by
    simp only [L₀,Matrix.det_fromBlocks_zero₂₁,Matrix.det_one,one_mul],
    show R₀.det=R.det by simp only [R₀,Matrix.det_fromBlocks_zero₂₁,Matrix.det_one,one_mul]]
  rw [mul_right_comm,h,one_mul]

def crossoverTwoSidedBorderNormalized (A E : M) (U : D) (V : B) :
    Matrix (N⊕I) (N⊕I) ℂ :=
  Matrix.fromBlocks (-(1:Matrix N N ℂ)) V (A⁻¹*U) (A⁻¹*E)

theorem det_crossoverTwoSidedBorder_div_eq
    (A E : M) (U : D) (V : B) (hA : IsUnit A.det) :
    (Matrix.fromBlocks (0:Matrix N N ℂ) V U (A+E)).det/A.det=
      (1+crossoverTwoSidedBorderNormalized A E U V).det := by
  let T := Matrix.fromBlocks (0:Matrix N N ℂ) V U (A+E)
  let L := Matrix.fromBlocks (1:Matrix N N ℂ) 0 0 A
  have hT : L*(1+crossoverTwoSidedBorderNormalized A E U V)=T := by
    rw [← Matrix.fromBlocks_one,crossoverTwoSidedBorderNormalized,Matrix.fromBlocks_add]
    simp only [L,T,Matrix.fromBlocks_multiply,add_neg_cancel,Matrix.zero_mul,Matrix.mul_zero,
      Matrix.one_mul,zero_add,add_zero,Matrix.mul_add,Matrix.mul_one,← Matrix.mul_assoc A,
      Matrix.mul_nonsing_inv _ hA]
  rw [show Matrix.fromBlocks (0:Matrix N N ℂ) V U (A+E)=T from rfl,
    ← hT,Matrix.det_mul,show L.det=A.det by simp only [L,Matrix.det_fromBlocks_zero₂₁,Matrix.det_one,one_mul],
    mul_comm, mul_div_cancel_right₀ _ hA.ne_zero]

theorem trace_crossoverTwoSidedBorderNormalized (A E : M) (U : D) (V : B) :
    (crossoverTwoSidedBorderNormalized A E U V).trace=-(Fintype.card N:ℂ)+(A⁻¹*E).trace := by
  have h :
      (Matrix.fromBlocks (-(1:Matrix N N ℂ)) V (A⁻¹*U) (A⁻¹*E)).trace=
        (-(1:Matrix N N ℂ)).trace+(A⁻¹*E).trace := by
    simp only [Matrix.trace,Matrix.diag_apply,Fintype.sum_sum_type,Matrix.fromBlocks_apply₁₁,
      Matrix.fromBlocks_apply₂₂]
  rw [crossoverTwoSidedBorderNormalized,h,Matrix.trace_neg,Matrix.trace_one]

end NHBandPoisson
