module

public import NHBandPoisson.ComplexGramDeterminantLaplace

/-! Realification of a complex linear map preserves matrix products
and sends the Hermitian adjoint to the real transpose. -/

@[expose] public noncomputable section

open Matrix
open scoped ComplexConjugate ComplexOrder MatrixOrder

namespace NHBandPoisson

def gaussianComplexMatrixRealification {I J : Type*} (A : Matrix I J ℂ) :
    Matrix (I × Fin 2) (J × Fin 2) ℝ :=
  fun p q ↦ if p.2=q.2 then (A p.1 q.1).re
    else if p.2=0 then -(A p.1 q.1).im else (A p.1 q.1).im

theorem gaussianComplexMatrixRealification_eq_realCovariance {I : Type*} [Fintype I]
    [DecidableEq I] (A : Matrix I I ℂ) :
    gaussianComplexMatrixRealification A=realCovarianceOfComplexGram 1 A := by
  ext p q
  simp [gaussianComplexMatrixRealification,realCovarianceOfComplexGram]

theorem gaussianComplexMatrixRealification_zero {I J : Type*} :
    gaussianComplexMatrixRealification (0:Matrix I J ℂ)=0 := by
  ext p q
  simp [gaussianComplexMatrixRealification]

theorem gaussianComplexMatrixRealification_one {I : Type*} [DecidableEq I] :
    gaussianComplexMatrixRealification (1:Matrix I I ℂ)=1 := by
  ext ⟨i,p⟩ ⟨j,q⟩
  fin_cases p <;> fin_cases q <;> by_cases h : i=j <;>
    simp [gaussianComplexMatrixRealification,Matrix.one_apply,Prod.ext_iff,h]

theorem gaussianComplexMatrixRealification_conjTranspose {I J : Type*} (A : Matrix I J ℂ) :
    gaussianComplexMatrixRealification Aᴴ=(gaussianComplexMatrixRealification A)ᵀ := by
  ext ⟨i,p⟩ ⟨j,q⟩
  fin_cases p <;> fin_cases q <;>
    simp [gaussianComplexMatrixRealification,Matrix.conjTranspose_apply,Matrix.transpose_apply]

theorem gaussianComplexMatrixRealification_real_smul {I J : Type*}
    (r : ℝ) (A : Matrix I J ℂ) :
    gaussianComplexMatrixRealification ((r:ℂ) • A)=
      r • gaussianComplexMatrixRealification A := by
  ext p q
  simp only [gaussianComplexMatrixRealification,Matrix.smul_apply,smul_eq_mul,
    Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,zero_add]
  split_ifs <;> ring

theorem gaussianComplexMatrixRealification_mul {I J K : Type*} [Fintype J]
    (A : Matrix I J ℂ) (B : Matrix J K ℂ) :
    gaussianComplexMatrixRealification (A*B)=
      gaussianComplexMatrixRealification A*gaussianComplexMatrixRealification B := by
  ext ⟨i,p⟩ ⟨k,q⟩
  fin_cases p <;> fin_cases q <;>
    simp [gaussianComplexMatrixRealification,Matrix.mul_apply,Complex.re_sum,Complex.im_sum,
      Complex.mul_re,Complex.mul_im,Fintype.sum_prod_type,Fin.sum_univ_two,
      ← Finset.sum_neg_distrib,-Finset.sum_sub_distrib] <;>
    (apply Finset.sum_congr rfl
     intro j _
     ring)

theorem posSemidef_gaussianComplexMatrixRealification {I : Type*} [Fintype I] [DecidableEq I]
    {A : Matrix I I ℂ} (hA : A.PosSemidef) :
    (gaussianComplexMatrixRealification A).PosSemidef := by
  let C := CFC.sqrt A
  have hC : Cᴴ=C := (CFC.sqrt_nonneg A).isSelfAdjoint
  have hAC : C*Cᴴ=A := by rw [hC]; exact CFC.sqrt_mul_sqrt_self A hA.nonneg
  rw [← hAC,gaussianComplexMatrixRealification_mul,gaussianComplexMatrixRealification_conjTranspose,
    ← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact Matrix.posSemidef_self_mul_conjTranspose _

end NHBandPoisson
