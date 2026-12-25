module

public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.Tactic

/-! Summing the flat site regression covariances gives the covariance of the flat cycle. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators

namespace NHBandPoisson

variable {I : Type*} [Fintype I] [DecidableEq I]

def ginibreFlatRegressionCovariance (P : Matrix I I ℂ) (i : I) : Matrix I I ℂ :=
  Matrix.diagonal (P i)-Matrix.of (fun j k ↦ P i j*P i k)

theorem sum_ginibreFlatRegressionCovariance (P : Matrix I I ℂ)
    (hP : ∀ j, ∑ i, P i j=1) :
    (∑ i, ginibreFlatRegressionCovariance P i)=1-P.transpose*P := by
  ext j k
  simp only [ginibreFlatRegressionCovariance,Matrix.sum_apply,Matrix.sub_apply,Matrix.mul_apply,
    Matrix.transpose_apply,Matrix.of_apply,Finset.sum_sub_distrib,Matrix.diagonal_apply,Matrix.one_apply]
  by_cases h : j=k
  · simp only [h,ite_true,hP]
  · simp only [h,ite_false,Finset.sum_const_zero]

theorem sum_ginibreFlatRegressionCovariance_of_symmetric (P : Matrix I I ℂ)
    (hS : P.transpose=P) (hP : ∀ j, ∑ i, P i j=1) :
    (∑ i, ginibreFlatRegressionCovariance P i)=1-P^2 := by
  rw [sum_ginibreFlatRegressionCovariance P hP,hS,pow_two]

end NHBandPoisson
