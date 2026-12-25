module

public import NHBandPoisson.GinibreAngularTaylorCoefficients

/-! The pure cubes telescope around the ring. The remaining mixed
cubic is independent of the bulk parameter and odd under sign reversal. -/

@[expose] public noncomputable section

open Matrix

namespace NHBandPoisson

variable {k : ℕ}
local notation "M" => Matrix (Fin k) (Fin k) ℂ

def ginibreAngularMixedCubic (X Y : M) : ℂ := (X*Y^2-X^2*Y).trace

theorem ginibreAngularMixedCubic_neg_neg (X Y : M) :
    ginibreAngularMixedCubic (-X) (-Y)=-ginibreAngularMixedCubic X Y := by
  unfold ginibreAngularMixedCubic
  rw [neg_sq,neg_sq,Matrix.neg_mul,Matrix.mul_neg,neg_sub_neg,← Matrix.trace_neg]
  congr 1
  abel

private theorem trace_ginibreAngularCubic_difference (X Y : M) :
    ((X-Y)^3).trace=(X^3).trace-(Y^3).trace+3*ginibreAngularMixedCubic X Y := by
  have h : (X-Y)^3=X^3-(X^2*Y+X*Y*X+Y*X^2)+(X*Y^2+Y*X*Y+Y^2*X)-Y^3 := by
    noncomm_ring
  have hX : (X*Y*X).trace=(X^2*Y).trace := by
    rw [Matrix.trace_mul_comm (X*Y) X,← Matrix.mul_assoc,pow_two]
  have hY : (Y*X*Y).trace=(X*Y^2).trace := by
    rw [Matrix.trace_mul_cycle Y X Y,← pow_two,Matrix.trace_mul_comm (Y^2) X]
  rw [h,ginibreAngularMixedCubic]
  simp only [Matrix.trace_sub,Matrix.trace_add,hX,hY,Matrix.trace_mul_comm Y (X^2),
    Matrix.trace_mul_comm (Y^2) X]
  ring

private theorem trace_ginibreAngularCubic_mixed (X Y : M) :
    let A := ginibreAngularDevLinear X Y
    let B := ginibreAngularDevQuadratic X Y
    (A*B+B*A).trace = -(Complex.I/9)*((X^3).trace-(Y^3).trace+ginibreAngularMixedCubic X Y) := by
  intro A B
  rw [Matrix.trace_add,Matrix.trace_mul_comm B A]
  unfold A B ginibreAngularDevLinear ginibreAngularDevQuadratic
  simp only [Matrix.smul_mul,Matrix.mul_smul,smul_smul,Matrix.trace_smul,smul_eq_mul]
  have h : (X-Y)*(X^2+Y^2)=X^3-Y^3+(X*Y^2-X^2*Y)+(X^2*Y-Y*X^2) := by
    noncomm_ring
  rw [h,ginibreAngularMixedCubic]
  simp only [Matrix.trace_add,Matrix.trace_sub,Matrix.trace_mul_comm Y (X^2),sub_self,add_zero]
  ring

theorem ginibreAngularLogCubic_eq_mixed (q : ℝ) (X Y : M) :
    ginibreAngularLogCubic q X Y =
      (-(2+3*(q:ℂ))*Complex.I/162)*((X^3).trace-(Y^3).trace)+
        (Complex.I/54)*ginibreAngularMixedCubic X Y := by
  have hPow : ((ginibreAngularDevLinear X Y)^3).trace=
      (-(Complex.I/27))*(((X^3).trace-(Y^3).trace)+3*ginibreAngularMixedCubic X Y) := by
    unfold ginibreAngularDevLinear
    rw [smul_pow,Matrix.trace_smul,trace_ginibreAngularCubic_difference]
    change (Complex.I/3)^3*_=_
    have hI : Complex.I^3=-Complex.I := by
      rw [pow_succ,pow_two,Complex.I_mul_I,neg_one_mul]
    rw [div_pow,hI,neg_div]
    norm_num
  unfold ginibreAngularLogCubic
  dsimp only
  rw [trace_ginibreAngularCubic_mixed,hPow]
  simp only [ginibreAngularDevCubic,Matrix.trace_smul,Matrix.trace_sub,smul_eq_mul]
  ring

theorem sum_ginibreAngularLogCubic_eq_mixed {J : Type*} [Fintype J]
    (prev : J ≃ J) (q : ℝ) (X : J → M) :
    (∑ j, ginibreAngularLogCubic q (X (prev j)) (X j)) =
      (Complex.I/54)*∑ j, ginibreAngularMixedCubic (X (prev j)) (X j) := by
  simp only [ginibreAngularLogCubic_eq_mixed,Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_sub_distrib]
  rw [prev.sum_comp (fun j ↦ ((X j)^3).trace),sub_self,mul_zero,zero_add]

end NHBandPoisson
