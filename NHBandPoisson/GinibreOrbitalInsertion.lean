module

public import NHBandPoisson.GinibreDeterminantTraceBound
public import NHBandPoisson.UnitaryHaarSymmetries

/-! The normalized common-angle insertion is stable under centering and has modulus at most one. -/

@[expose] public noncomputable section

open Matrix

namespace NHBandPoisson

variable {I : Type*} [Fintype I] [DecidableEq I]
local notation "M" => Matrix I I ℂ

def ginibreOrbitalExponent (D : M) (u : ComplexUnitary I) : ℂ :=
  ((u.valᴴ*D*u.val-D)*Dᴴ).trace

def ginibreOrbitalInsertion (D : M) (u : ComplexUnitary I) : ℂ :=
  Complex.exp (ginibreOrbitalExponent D u)

theorem ginibreOrbitalExponent_eq_trace_sub (D : M) (u : ComplexUnitary I) :
    ginibreOrbitalExponent D u=(u.valᴴ*D*u.val*Dᴴ).trace-(Dᴴ*D).trace := by
  rw [ginibreOrbitalExponent,Matrix.sub_mul,Matrix.trace_sub,Matrix.trace_mul_comm D Dᴴ]

private theorem ginibre_trace_unitary_conjugate (A : M) (u : ComplexUnitary I) :
    (u.valᴴ*A*u.val).trace=A.trace := by
  have h : u.val*u.valᴴ=1 := Unitary.mul_star_self_of_mem u.property
  rw [Matrix.trace_mul_comm (u.valᴴ*A) u.val,← Matrix.mul_assoc,h,Matrix.one_mul]

theorem ginibreOrbitalExponent_re (D : M) (u : ComplexUnitary I) :
    (ginibreOrbitalExponent D u).re =
      -ginibreComplexFrobeniusSq (u.valᴴ*D*u.val-D)/2 := by
  let E := u.valᴴ*D*u.val
  have hu : u.val*u.valᴴ=1 := Unitary.mul_star_self_of_mem u.property
  have hE : Eᴴ*E=u.valᴴ*(Dᴴ*D)*u.val := by
    calc
      _ = u.valᴴ*Dᴴ*(u.val*u.valᴴ)*D*u.val := by
        simp only [E,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,Matrix.mul_assoc]
      _ = _ := by rw [hu,Matrix.mul_one,Matrix.mul_assoc u.valᴴ Dᴴ D]
  have hED : (Dᴴ*E).trace.re=(Eᴴ*D).trace.re := by
    rw [← Complex.conj_re (Eᴴ*D).trace,← Complex.star_def,← Matrix.trace_conjTranspose,
      Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose]
  have hT : (E*Dᴴ).trace.re=(Dᴴ*E).trace.re := by rw [Matrix.trace_mul_comm]
  have hSame : (Eᴴ*E).trace.re=(Dᴴ*D).trace.re := by
    rw [hE,ginibre_trace_unitary_conjugate]
  rw [ginibreOrbitalExponent_eq_trace_sub]
  change (E*Dᴴ).trace.re-(Dᴴ*D).trace.re =
    -ginibreComplexFrobeniusSq (E-D)/2
  rw [ginibreComplexFrobeniusSq_eq_trace_re,Matrix.conjTranspose_sub,Matrix.sub_mul,
    Matrix.mul_sub,Matrix.mul_sub,Matrix.trace_sub,Matrix.trace_sub,Matrix.trace_sub,
    Complex.sub_re,Complex.sub_re,Complex.sub_re,hSame,hT,hED]
  ring

theorem norm_ginibreOrbitalInsertion_le_one (D : M) (u : ComplexUnitary I) :
    ‖ginibreOrbitalInsertion D u‖≤1 := by
  rw [ginibreOrbitalInsertion,Complex.norm_exp,← Real.exp_zero,Real.exp_le_exp,
    ginibreOrbitalExponent_re]
  have h := ginibreComplexFrobeniusSq_nonneg (u.valᴴ*D*u.val-D)
  linarith

theorem ginibreOrbitalExponent_center (D : M) (u : ComplexUnitary I) (a : ℂ) :
    ginibreOrbitalExponent (D+a • (1:M)) u=ginibreOrbitalExponent D u := by
  let E := u.valᴴ*D*u.val-D
  have hu : u.valᴴ*u.val=1 := Unitary.star_mul_self_of_mem u.property
  have hE : E.trace=0 := by
    unfold E
    rw [Matrix.trace_sub,ginibre_trace_unitary_conjugate,sub_self]
  have h1 : u.valᴴ*(D+a • (1:M))*u.val-(D+a • (1:M))=E := by
    rw [Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul,hu]
    unfold E
    abel
  unfold ginibreOrbitalExponent
  rw [h1,Matrix.conjTranspose_add,Matrix.conjTranspose_smul,Matrix.conjTranspose_one,
    Matrix.mul_add,Matrix.mul_smul,Matrix.mul_one,Matrix.trace_add,Matrix.trace_smul,hE,smul_zero,add_zero]

end NHBandPoisson
