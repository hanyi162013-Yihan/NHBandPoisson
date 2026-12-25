module

public import NHBandPoisson.GinibreSummedAngularLog

/-! The quartic trace expansion separates the two cyclic words
with two copies of each letter. -/

@[expose] public noncomputable section

open Matrix
open scoped Matrix.Norms.Operator

namespace NHBandPoisson

local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ

private theorem crossover_traceFour_cycle {k : ℕ} (A B C D : M[k]) :
    (A*B*C*D).trace=(D*A*B*C).trace := by
  rw [Matrix.trace_mul_comm (A*B*C) D]
  simp only [Matrix.mul_assoc]

theorem crossover_trace_even_fourth_sum {k : ℕ} (A B : M[k]) :
    ((A+B)^4).trace+((A-B)^4).trace=
      2*((A^4).trace+(B^4).trace+4*((A^2)*(B^2)).trace+2*((A*B)^2).trace) := by
  let C : M[k] := A^4+B^4+A*A*B*B+A*B*A*B+A*B*B*A+B*A*A*B+B*A*B*A+B*B*A*A
  have hExp : (A+B)^4+(A-B)^4=C+C := by
    unfold C
    noncomm_ring
  have h1 : (A*A*B*B).trace=((A^2)*(B^2)).trace := by simp only [pow_two,Matrix.mul_assoc]
  have h2 : (A*B*A*B).trace=((A*B)^2).trace := by simp only [pow_two,Matrix.mul_assoc]
  have h3 : (A*B*B*A).trace=((A^2)*(B^2)).trace :=
    (crossover_traceFour_cycle A B B A).trans h1
  have h4 : (B*A*A*B).trace=((A^2)*(B^2)).trace :=
    (crossover_traceFour_cycle A A B B).symm.trans h1
  have h5 : (B*A*B*A).trace=((A*B)^2).trace :=
    (crossover_traceFour_cycle B A B A).trans h2
  have h6 : (B*B*A*A).trace=((A^2)*(B^2)).trace :=
    (crossover_traceFour_cycle B B A A).trans h3
  rw [← Matrix.trace_add,hExp]
  simp only [C,Matrix.trace_add,h1,h2,h3,h4,h5,h6]
  ring

theorem crossover_trace_sub_fourth {k : ℕ} (A B : M[k]) :
    ((A-B)^4).trace=
      (A^4).trace+(B^4).trace-4*((A^3*B).trace+(A*B^3).trace)+
        4*((A^2*B^2).trace)+2*((A*B)^2).trace := by
  let C : M[k] := A^4+B^4+A*A*B*B+A*B*A*B+A*B*B*A+B*A*A*B+B*A*B*A+B*B*A*A
  let D : M[k] := A*A*A*B+A*A*B*A+A*B*A*A+B*A*A*A+
    A*B*B*B+B*A*B*B+B*B*A*B+B*B*B*A
  have hExp : (A-B)^4=C-D := by unfold C D; noncomm_ring
  have h1 : (A*A*B*B).trace=((A^2)*(B^2)).trace := by simp only [pow_two,Matrix.mul_assoc]
  have h2 : (A*B*A*B).trace=((A*B)^2).trace := by simp only [pow_two,Matrix.mul_assoc]
  have h3 : (A*B*B*A).trace=((A^2)*(B^2)).trace :=
    (crossover_traceFour_cycle A B B A).trans h1
  have h4 : (B*A*A*B).trace=((A^2)*(B^2)).trace :=
    (crossover_traceFour_cycle A A B B).symm.trans h1
  have h5 : (B*A*B*A).trace=((A*B)^2).trace :=
    (crossover_traceFour_cycle B A B A).trans h2
  have h6 : (B*B*A*A).trace=((A^2)*(B^2)).trace :=
    (crossover_traceFour_cycle B B A A).trans h3
  have h7 : (A*A*A*B).trace=(A^3*B).trace := by rw [show (3:ℕ)=2+1 by decide,pow_succ,pow_two]
  have h8 : (A*A*B*A).trace=(A^3*B).trace := (crossover_traceFour_cycle A A B A).trans h7
  have h9 : (A*B*A*A).trace=(A^3*B).trace := (crossover_traceFour_cycle A B A A).trans h8
  have h10 : (B*A*A*A).trace=(A^3*B).trace := (crossover_traceFour_cycle B A A A).trans h9
  have h11 : (A*B*B*B).trace=(A*B^3).trace := by
    rw [show (3:ℕ)=2+1 by decide,pow_succ,pow_two,← Matrix.mul_assoc,← Matrix.mul_assoc]
  have h12 : (B*A*B*B).trace=(A*B^3).trace := (crossover_traceFour_cycle A B B B).symm.trans h11
  have h13 : (B*B*A*B).trace=(A*B^3).trace := (crossover_traceFour_cycle B A B B).symm.trans h12
  have h14 : (B*B*B*A).trace=(A*B^3).trace := (crossover_traceFour_cycle B B A B).symm.trans h13
  rw [hExp]
  simp only [C,D,Matrix.trace_add,Matrix.trace_sub,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14]
  ring

theorem crossover_trace_re_alternating_fourth {k : ℕ} (A B : M[k]) (hA : A.IsHermitian) (hB : B.IsHermitian) :
    (((A*B)^2).trace).re=
      (((A^2)*(B^2)).trace).re-(1/2:ℝ)*ginibreHilbertSchmidtSq (A*B-B*A) := by
  let K := A*B-B*A
  have hK : Kᴴ= -K := by
    simp only [K,Matrix.conjTranspose_sub,Matrix.conjTranspose_mul,hA.eq,hB.eq,neg_sub]
  have hExp : K^2=A*B*A*B-A*B*B*A-B*A*A*B+B*A*B*A := by unfold K; noncomm_ring
  have h1 : (A*A*B*B).trace=((A^2)*(B^2)).trace := by simp only [pow_two,Matrix.mul_assoc]
  have h2 : (A*B*A*B).trace=((A*B)^2).trace := by simp only [pow_two,Matrix.mul_assoc]
  have h3 : (A*B*B*A).trace=((A^2)*(B^2)).trace :=
    (crossover_traceFour_cycle A B B A).trans h1
  have h4 : (B*A*A*B).trace=((A^2)*(B^2)).trace :=
    (crossover_traceFour_cycle A A B B).symm.trans h1
  have h5 : (B*A*B*A).trace=((A*B)^2).trace :=
    (crossover_traceFour_cycle B A B A).trans h2
  change (((A*B)^2).trace).re=(((A^2)*(B^2)).trace).re-(1/2:ℝ)*ginibreHilbertSchmidtSq K
  rw [ginibreHilbertSchmidtSq,hK,Matrix.neg_mul,Matrix.trace_neg,Complex.neg_re,← pow_two K,hExp]
  simp only [Matrix.trace_add,Matrix.trace_sub,h2,h3,h4,h5,Complex.add_re,Complex.sub_re]
  ring

end NHBandPoisson
