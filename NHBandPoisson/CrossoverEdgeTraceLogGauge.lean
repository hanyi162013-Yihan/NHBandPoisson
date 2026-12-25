module

public import NHBandPoisson.CrossoverEdgeFrobeniusContraction

/-! The quadratic trace-log is invariant under the first two jets of
a matrix similarity. -/

@[expose] public noncomputable section

open Matrix

namespace NHBandPoisson

variable {I : Type*} [Fintype I] [DecidableEq I]
local notation "M" => Matrix I I ℂ

def crossoverEdgeLinearGauge (A P : M) : M := A*P-P*A

def crossoverEdgeQuadraticGauge (A B P : M) : M :=
  B*P-P*B+(1/2:ℂ) • (A*P^2)-P*A*P+(1/2:ℂ) • (P^2*A)

set_option maxHeartbeats 9500000 in
theorem crossoverEdgeTraceLogCoefficient_gauge (A B C P : M) (hA : IsUnit A.det) :
    crossoverEdgeTraceLogCoefficient A (B+crossoverEdgeLinearGauge A P)
      (C+crossoverEdgeQuadraticGauge A B P)=crossoverEdgeTraceLogCoefficient A B C := by
  let X := A⁻¹*B
  let Y := A⁻¹*P*A
  have hLeft : A⁻¹*A=1 := Matrix.nonsing_inv_mul _ hA
  have hRight : A*A⁻¹=1 := Matrix.mul_nonsing_inv _ hA
  have hFirst : A⁻¹*crossoverEdgeLinearGauge A P=P-Y := by
    unfold crossoverEdgeLinearGauge Y
    rw [Matrix.mul_sub,← Matrix.mul_assoc,hLeft,Matrix.one_mul,Matrix.mul_assoc]
  have hY₂ : Y^2=A⁻¹*P^2*A := by
    calc
      _ = A⁻¹*P*(A*A⁻¹)*P*A := by unfold Y; noncomm_ring
      _ = _ := by rw [hRight,Matrix.mul_one]; noncomm_ring
  have hYB : Y*X=A⁻¹*P*B := by
    calc
      _ = A⁻¹*P*(A*A⁻¹)*B := by unfold Y X; noncomm_ring
      _ = _ := by rw [hRight,Matrix.mul_one]
  have hSecond : A⁻¹*crossoverEdgeQuadraticGauge A B P=
      X*P-Y*X+(1/2:ℂ) • P^2-Y*P+(1/2:ℂ) • Y^2 := by
    unfold crossoverEdgeQuadraticGauge
    simp only [Matrix.mul_add,Matrix.mul_sub,Matrix.mul_smul,← Matrix.mul_assoc]
    rw [hLeft,Matrix.one_mul,hY₂,hYB]
  unfold crossoverEdgeTraceLogCoefficient
  change (A⁻¹*(C+crossoverEdgeQuadraticGauge A B P)).trace-
      ((A⁻¹*(B+crossoverEdgeLinearGauge A P))^2).trace/2=(A⁻¹*C).trace-(X^2).trace/2
  rw [Matrix.mul_add,Matrix.mul_add,hFirst,hSecond]
  change ((A⁻¹*C)+(X*P-Y*X+(1/2:ℂ) • P^2-Y*P+(1/2:ℂ) • Y^2)).trace-
      ((X+(P-Y))^2).trace/2=_
  simp only [pow_two,Matrix.mul_add,Matrix.add_mul,Matrix.mul_sub,Matrix.sub_mul,
    Matrix.trace_add,Matrix.trace_sub,Matrix.trace_smul,smul_eq_mul]
  rw [Matrix.trace_mul_comm P X,Matrix.trace_mul_comm Y X,Matrix.trace_mul_comm P Y]
  ring

theorem crossoverEdgeTraceLogCoefficient_pure_gauge (A P : M) (hA : IsUnit A.det) :
    crossoverEdgeTraceLogCoefficient A (crossoverEdgeLinearGauge A P) (crossoverEdgeQuadraticGauge A 0 P)=0 := by
  have h := crossoverEdgeTraceLogCoefficient_gauge A 0 0 P hA
  simpa only [zero_add,crossoverEdgeTraceLogCoefficient,Matrix.mul_zero,Matrix.trace_zero,zero_pow (by decide : (2:ℕ)≠0),
    zero_div,sub_zero] using h

end NHBandPoisson
