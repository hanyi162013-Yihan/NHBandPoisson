module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.LinearAlgebra.Matrix.Trace

/-! Dimension-independent Frobenius estimates for the angular Jacobian. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators Matrix.Norms.L2Operator

namespace NHBandPoisson

variable {J : Type*} [Fintype J]

def ginibreRealFrobeniusSq (A : Matrix J J ℝ) : ℝ :=
  ∑ j, ∑ i, (A i j)^2

theorem ginibreRealFrobeniusSq_nonneg (A : Matrix J J ℝ) :
    0≤ginibreRealFrobeniusSq A := by
  unfold ginibreRealFrobeniusSq
  exact Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun i _ ↦ sq_nonneg (A i j)

theorem ginibreRealFrobeniusSq_mul_le [DecidableEq J] (A B : Matrix J J ℝ) :
    ginibreRealFrobeniusSq (A*B)≤‖A‖^2*ginibreRealFrobeniusSq B := by
  unfold ginibreRealFrobeniusSq
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  let x : EuclideanSpace ℝ J := (EuclideanSpace.equiv J ℝ).symm (B.col j)
  have h := Matrix.l2_opNorm_mulVec A x
  have h' := pow_le_pow_left₀ (norm_nonneg _) h 2
  rw [mul_pow,EuclideanSpace.real_norm_sq_eq,EuclideanSpace.real_norm_sq_eq] at h'
  change (∑ i, ((A*B) i j)^2) ≤ ‖A‖^2*∑ i, (B i j)^2 at h'
  exact h'

theorem sq_trace_mul_le_ginibreRealFrobeniusSq (A B : Matrix J J ℝ) :
    ((A*B).trace)^2≤ginibreRealFrobeniusSq A*ginibreRealFrobeniusSq B := by
  let x (p : J × J) := A p.2 p.1
  let y (p : J × J) := B p.1 p.2
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ x y
  have hA : (∑ p, (x p)^2)=ginibreRealFrobeniusSq A := Fintype.sum_prod_type _
  have hB : (∑ p, (y p)^2)=ginibreRealFrobeniusSq B := by
    rw [Fintype.sum_prod_type,ginibreRealFrobeniusSq]
    exact Finset.sum_comm
  have hT : (∑ p, x p*y p)=(A*B).trace := by
    rw [Fintype.sum_prod_type,Matrix.trace]
    exact Finset.sum_comm
  rwa [hA,hB,hT] at h

theorem abs_trace_ginibreRealFrobeniusSq_bound [DecidableEq J] (A E : Matrix J J ℝ) :
    |(A*E*E).trace|≤‖A‖*ginibreRealFrobeniusSq E := by
  have hF := ginibreRealFrobeniusSq_nonneg E
  have h := (sq_trace_mul_le_ginibreRealFrobeniusSq (A*E) E).trans
    (mul_le_mul_of_nonneg_right (ginibreRealFrobeniusSq_mul_le A E) hF)
  apply (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (norm_nonneg _) hF)).mp
  rw [sq_abs,mul_pow]
  nlinarith only [h]

end NHBandPoisson
