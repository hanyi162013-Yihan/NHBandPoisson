module

public import NHBandPoisson.GinibreGaussianFourierMoments
public import NHBandPoisson.GinibreUnitaryWrapVandermonde

/-! Monic Hermite polynomials give the same determinant as monomials.
The determinant of the Gaussian Fourier moments is therefore a
Gaussian product times the Vandermonde at the imaginary frequencies. -/

@[expose] public noncomputable section

open Matrix Polynomial
open scoped BigOperators

namespace NHBandPoisson

variable {k : ℕ}
local notation "F" => Fin k
local notation "M" => Matrix F F ℂ

theorem det_ginibreHermiteEvaluation (a : F → ℝ) :
    (Matrix.of fun i (j : F) ↦ ((aeval (a i) (hermite j.val):ℝ):ℂ)).det =
      (Matrix.vandermonde (fun i ↦ (a i:ℂ))).det := by
  let P : M := .of fun i j ↦ ((aeval (a i) (hermite j.val):ℝ):ℂ)
  let V : M := Matrix.vandermonde (fun i ↦ (a i:ℂ))
  let C : M := .of fun i j ↦ ((hermite j.val).coeff i.val:ℂ)
  have hC : C.IsUpperTriangular := by
    intro i j h
    change ((hermite j.val).coeff i.val:ℂ)=0
    rw [coeff_hermite_of_lt (show j.val < i.val from h),Int.cast_zero]
  have hDet : C.det=1 := by
    rw [Matrix.det_of_isUpperTriangular hC]
    simp [C,coeff_hermite_self]
  have hP : P=V*C := by
    ext i j
    have hDegree : (hermite j.val).natDegree < k := by rw [natDegree_hermite]; exact j.isLt
    have h := aeval_eq_sum_range' hDegree (a i)
    change ((aeval (a i) (hermite j.val):ℝ):ℂ)=(V*C) i j
    rw [h,← Fin.sum_univ_eq_sum_range,Complex.ofReal_sum,Matrix.mul_apply]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    change (((hermite j.val).coeff l.val • a i^l.val:ℝ):ℂ) =
      (a i:ℂ)^l.val*((hermite j.val).coeff l.val:ℂ)
    rw [zsmul_eq_mul,Complex.ofReal_mul,Complex.ofReal_intCast,Complex.ofReal_pow,mul_comm]
  exact (congrArg Matrix.det hP).trans (by rw [Matrix.det_mul,hDet,mul_one])

theorem det_ginibreVandermonde_mul_constant (a : F → ℂ) (c : ℂ) :
    (Matrix.vandermonde (fun i ↦ c*a i)).det =
      (Matrix.vandermonde a).det*(∏ j : F, c^j.val) := by
  have h : Matrix.vandermonde (fun i ↦ c*a i) =
      Matrix.vandermonde a * Matrix.diagonal (fun j : F ↦ c^j.val) := by
    ext i j
    rw [Matrix.mul_diagonal,Matrix.vandermonde_apply,Matrix.vandermonde_apply,mul_pow,mul_comm]
  rw [h,Matrix.det_mul,Matrix.det_diagonal]

theorem det_ginibreGaussianFourierMoment (a : F → ℝ) :
    (Matrix.of fun i (j : F) ↦ ginibreGaussianFourierMoment j.val (a i)).det =
      (∏ i : F, (Real.exp (-(a i)^2/2):ℂ)) *
        (Matrix.vandermonde (fun i ↦ Complex.I*(a i:ℂ))).det := by
  let P : M := .of fun i j ↦ ((aeval (a i) (hermite j.val):ℝ):ℂ)
  let D : M := Matrix.diagonal (fun i : F ↦ (Real.exp (-(a i)^2/2):ℂ))
  let E : M := Matrix.diagonal (fun j : F ↦ Complex.I^j.val)
  have h : (Matrix.of fun i (j : F) ↦ ginibreGaussianFourierMoment j.val (a i)) = D*P*E := by
    ext i j
    rw [Matrix.mul_diagonal,Matrix.diagonal_mul,Matrix.of_apply,ginibreGaussianFourierMoment_eq_hermite]
    change _ = (Real.exp (-(a i)^2/2):ℂ)*((aeval (a i) (hermite j.val):ℝ):ℂ)*Complex.I^j.val
    ring
  rw [h,Matrix.det_mul,Matrix.det_mul,det_ginibreVandermonde_mul_constant,← mul_assoc]
  have hP : P.det = (Matrix.vandermonde (fun i ↦ (a i:ℂ))).det := det_ginibreHermiteEvaluation a
  rw [hP,show E.det=(∏ j : F, Complex.I^j.val) from Matrix.det_diagonal,
    show D.det=(∏ i : F, (Real.exp (-(a i)^2/2):ℂ)) from Matrix.det_diagonal]

end NHBandPoisson
