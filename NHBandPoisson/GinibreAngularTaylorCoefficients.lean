module

public import NHBandPoisson.GinibreLocalAngularAlgebra

/-! The trace coefficients of the local angular expansion in Hermitian exponential coordinates. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators ComplexConjugate ComplexOrder Matrix.Norms.Elementwise

namespace NHBandPoisson

variable {k : ℕ}
local notation "F" => Fin k
local notation "M" => Matrix F F ℂ

def ginibreAngularDevLinear (X Y : M) : M := (Complex.I/3) • (X-Y)

def ginibreAngularDevQuadratic (X Y : M) : M := (-(1/6:ℂ)) • (X^2+Y^2)

def ginibreAngularDevCubic (X Y : M) : M := (-(Complex.I/18)) • (X^3-Y^3)

def ginibreAngularLogLinear (q : ℝ) (X Y : M) : ℂ :=
  (1-(q:ℂ))*(ginibreAngularDevLinear X Y).trace

def ginibreAngularLogQuadratic (q : ℝ) (X Y : M) : ℂ :=
  (1-(q:ℂ))*(ginibreAngularDevQuadratic X Y).trace +
    ((q:ℂ)-1/2)*((ginibreAngularDevLinear X Y)^2).trace

def ginibreAngularLogCubic (q : ℝ) (X Y : M) : ℂ :=
  let A := ginibreAngularDevLinear X Y
  let B := ginibreAngularDevQuadratic X Y
  (1-(q:ℂ))*(ginibreAngularDevCubic X Y).trace +
    ((q:ℂ)-1/2)*(A*B+B*A).trace + (1/3-(q:ℂ))*(A^3).trace

theorem ginibreAngularLogLinear_eq (q : ℝ) (X Y : M) :
    ginibreAngularLogLinear q X Y = Complex.I*(1-(q:ℂ))/3*(X.trace-Y.trace) := by
  simp only [ginibreAngularLogLinear,ginibreAngularDevLinear,Matrix.trace_smul,
    Matrix.trace_sub,smul_eq_mul]
  ring

theorem ginibreAngularLogQuadratic_eq (q : ℝ) (X Y : M) :
    ginibreAngularLogQuadratic q X Y =
      -(2-(q:ℂ))/18*((X^2).trace+(Y^2).trace) -
        (1-2*(q:ℂ))/9*(X*Y).trace := by
  have hSq : ((ginibreAngularDevLinear X Y)^2).trace =
      -(1/9:ℂ)*((X^2).trace+(Y^2).trace-2*(X*Y).trace) := by
    unfold ginibreAngularDevLinear
    rw [pow_two, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.trace_smul]
    have h : (Complex.I/3)*(Complex.I/3)=-(1/9:ℂ) := by
      calc
        _ = (Complex.I*Complex.I)/(3*3) := by ring
        _ = _ := by rw [Complex.I_mul_I]; norm_num
    rw [h]
    simp only [Matrix.sub_mul,Matrix.mul_sub,Matrix.trace_sub,Complex.add_re,smul_eq_mul]
    rw [Matrix.trace_mul_comm Y X,pow_two X,pow_two Y]
    ring
  rw [ginibreAngularLogQuadratic,hSq,ginibreAngularDevQuadratic,Matrix.trace_smul,
    Matrix.trace_add,smul_eq_mul]
  ring

theorem conjTranspose_ginibreAngularDevLinear (X Y : M) (hX : X.IsHermitian) (hY : Y.IsHermitian) :
    (ginibreAngularDevLinear X Y)ᴴ = -ginibreAngularDevLinear X Y := by
  unfold ginibreAngularDevLinear
  rw [Matrix.conjTranspose_smul,Matrix.conjTranspose_sub,hX.eq,hY.eq,← neg_smul]
  congr 1
  simp [neg_div]

theorem conjTranspose_ginibreAngularDevQuadratic (X Y : M)
    (hX : X.IsHermitian) (hY : Y.IsHermitian) :
    (ginibreAngularDevQuadratic X Y)ᴴ = ginibreAngularDevQuadratic X Y := by
  simp only [ginibreAngularDevQuadratic,Matrix.conjTranspose_smul,Matrix.conjTranspose_add,
    Matrix.conjTranspose_pow,hX.eq,hY.eq]
  congr 1
  simp

theorem conjTranspose_ginibreAngularDevCubic (X Y : M) (hX : X.IsHermitian) (hY : Y.IsHermitian) :
    (ginibreAngularDevCubic X Y)ᴴ = -ginibreAngularDevCubic X Y := by
  simp only [ginibreAngularDevCubic,Matrix.conjTranspose_smul,Matrix.conjTranspose_sub,
    Matrix.conjTranspose_pow,hX.eq,hY.eq,← neg_smul]
  congr 1
  simp [neg_div]

private theorem trace_re_eq_zero_of_conjTranspose_eq_neg (X : M) (hX : Xᴴ=-X) :
    X.trace.re=0 := by
  have h := congrArg (fun A : M ↦ A.trace.re) hX
  simp only [Matrix.trace_conjTranspose,Complex.star_def,Complex.conj_re,Matrix.trace_neg,Complex.neg_re] at h
  linarith

theorem ginibreAngularLogCubic_re_eq_zero (q : ℝ) (X Y : M) (hX : X.IsHermitian) (hY : Y.IsHermitian) :
    (ginibreAngularLogCubic q X Y).re = 0 := by
  let A := ginibreAngularDevLinear X Y
  let B := ginibreAngularDevQuadratic X Y
  have hA : Aᴴ=-A := conjTranspose_ginibreAngularDevLinear X Y hX hY
  have hB : Bᴴ=B := conjTranspose_ginibreAngularDevQuadratic X Y hX hY
  have h₁ := trace_re_eq_zero_of_conjTranspose_eq_neg _
    (conjTranspose_ginibreAngularDevCubic X Y hX hY)
  have h₂ : (A*B+B*A).trace.re=0 := by
    apply trace_re_eq_zero_of_conjTranspose_eq_neg
    simp only [Matrix.conjTranspose_add,Matrix.conjTranspose_mul,hA,hB,
      Matrix.mul_neg,Matrix.neg_mul,← neg_add]
    rw [add_comm]
  have h₃ : (A^3).trace.re=0 := by
    apply trace_re_eq_zero_of_conjTranspose_eq_neg
    rw [Matrix.conjTranspose_pow,hA]
    simp only [pow_succ,pow_zero,Matrix.one_mul,Matrix.neg_mul,Matrix.mul_neg,neg_neg]
  change ((1-(q:ℂ))*(ginibreAngularDevCubic X Y).trace +
    ((q:ℂ)-1/2)*(A*B+B*A).trace + (1/3-(q:ℂ))*(A^3).trace).re=0
  have hHalf : (1/2:ℂ)=((1/2:ℝ):ℂ) := by norm_num
  have hThird : (1/3:ℂ)=((1/3:ℝ):ℂ) := by norm_num
  rw [hHalf,hThird]
  simp only [Complex.add_re,Complex.mul_re,Complex.sub_re,Complex.sub_im,Complex.one_re,
    Complex.one_im,Complex.ofReal_re,Complex.ofReal_im,sub_self,h₁,h₂,h₃,
    mul_zero,zero_mul,sub_zero,add_zero]

theorem ginibreAngularLogCubic_eq_imaginary (q : ℝ) (X Y : M) (hX : X.IsHermitian) (hY : Y.IsHermitian) :
    ginibreAngularLogCubic q X Y = Complex.I*((ginibreAngularLogCubic q X Y).im:ℂ) := by
  apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im,ginibreAngularLogCubic_re_eq_zero q X Y hX hY]

theorem sum_ginibreAngularLogLinear_eq_zero {J : Type*} [Fintype J]
    (prev : J ≃ J) (q : ℝ) (X : J → M) :
    ∑ i, ginibreAngularLogLinear q (X (prev i)) (X i) = 0 := by
  simp_rw [ginibreAngularLogLinear_eq]
  rw [← Finset.mul_sum,Finset.sum_sub_distrib,prev.sum_comp (fun i ↦ (X i).trace),sub_self,mul_zero]

end NHBandPoisson
