module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.LinearAlgebra.Matrix.Trace

/-! Dimension-independent Hilbert–Schmidt estimates for complex matrices. -/

@[expose] public noncomputable section

open Matrix
open scoped Matrix.Norms.L2Operator

namespace NHBandPoisson

variable {J : Type*} [Fintype J]
local notation "M" => Matrix J J ℂ

def ginibreComplexFrobeniusSq (A : M) : ℝ :=
  ∑ j, ∑ i, ‖A i j‖^2

theorem ginibreComplexFrobeniusSq_nonneg (A : M) : 0≤ginibreComplexFrobeniusSq A :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

theorem ginibreComplexFrobeniusSq_mul_le [DecidableEq J] (A B : M) :
    ginibreComplexFrobeniusSq (A*B)≤‖A‖^2*ginibreComplexFrobeniusSq B := by
  unfold ginibreComplexFrobeniusSq
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  let x : EuclideanSpace ℂ J := (EuclideanSpace.equiv J ℂ).symm (B.col j)
  have h := pow_le_pow_left₀ (norm_nonneg _) (Matrix.l2_opNorm_mulVec A x) 2
  rw [mul_pow,EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq] at h
  exact h

theorem sq_norm_trace_mul_le_ginibreComplexFrobeniusSq (A B : M) :
    ‖(A*B).trace‖^2≤ginibreComplexFrobeniusSq A*ginibreComplexFrobeniusSq B := by
  let x (p : J × J) := ‖A p.2 p.1‖
  let y (p : J × J) := ‖B p.1 p.2‖
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ x y
  have hA : (∑ p, (x p)^2)=ginibreComplexFrobeniusSq A := Fintype.sum_prod_type _
  have hB : (∑ p, (y p)^2)=ginibreComplexFrobeniusSq B := by
    rw [Fintype.sum_prod_type,ginibreComplexFrobeniusSq]
    exact Finset.sum_comm
  have hT : (∑ p : J × J, A p.2 p.1*B p.1 p.2)=(A*B).trace := by
    rw [Fintype.sum_prod_type,Matrix.trace]
    exact Finset.sum_comm
  have hb : ‖(A*B).trace‖≤∑ p, x p*y p := by
    rw [← hT]
    simpa only [norm_mul,x,y] using
      norm_sum_le (Finset.univ : Finset (J × J)) (fun p ↦ A p.2 p.1*B p.1 p.2)
  rw [hA,hB] at h
  exact (pow_le_pow_left₀ (norm_nonneg _) hb 2).trans h

theorem norm_trace_ginibreComplexFrobeniusSq_bound [DecidableEq J] (A E : M) :
    ‖(A*E*E).trace‖≤‖A‖*ginibreComplexFrobeniusSq E := by
  have hF := ginibreComplexFrobeniusSq_nonneg E
  have h := (sq_norm_trace_mul_le_ginibreComplexFrobeniusSq (A*E) E).trans
    (mul_le_mul_of_nonneg_right (ginibreComplexFrobeniusSq_mul_le A E) hF)
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) hF)).mp
  rw [mul_pow]
  nlinarith only [h]

theorem ginibreComplexFrobeniusSq_adj (A : M) :
    ginibreComplexFrobeniusSq Aᴴ=ginibreComplexFrobeniusSq A := by
  simp only [ginibreComplexFrobeniusSq,Matrix.conjTranspose_apply,Complex.star_def,Complex.norm_conj]
  exact Finset.sum_comm

theorem ginibreComplexFrobeniusSq_add_le (A B : M) :
    ginibreComplexFrobeniusSq (A+B)≤2*(ginibreComplexFrobeniusSq A+ginibreComplexFrobeniusSq B) := by
  simp only [ginibreComplexFrobeniusSq,Matrix.add_apply,← Finset.sum_add_distrib,Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun i _ ↦ ?_
  exact (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans
    (by nlinarith [sq_nonneg (‖A i j‖-‖B i j‖)])

theorem norm_trace_mul_le_ginibreFrobenius_mean (A B : M) :
    ‖(A*B).trace‖≤(ginibreComplexFrobeniusSq A+ginibreComplexFrobeniusSq B)/2 := by
  have hA := ginibreComplexFrobeniusSq_nonneg A
  have hB := ginibreComplexFrobeniusSq_nonneg B
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  exact (sq_norm_trace_mul_le_ginibreComplexFrobeniusSq A B).trans
    (by nlinarith [sq_nonneg (ginibreComplexFrobeniusSq A-ginibreComplexFrobeniusSq B)])

end NHBandPoisson
