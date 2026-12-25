module

public import NHBandPoisson.CrossoverScalarEdgeTraceLog
public import NHBandPoisson.CrossoverSourceScalarContraction
public import NHBandPoisson.GinibreFlatShiftedTrace

/-! The trace-log coefficients of a single Hermitian direction lift by
the trace of its square and the dimension of the spectator factor. -/

@[expose] public noncomputable section

open Matrix
open scoped Kronecker

namespace NHBandPoisson

variable {S : Type*} [Fintype S] [DecidableEq S]
local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ
local notation "P[" k "]" => Matrix (Fin k × Fin k) (Fin k × Fin k) ℂ

/-- The degree-two coefficient of `log det` for a matrix jet
`G + t • A + t² • B`. -/
def crossoverEdgeTraceLogCoefficient (G A B : Matrix S S ℂ) : ℂ :=
  (G⁻¹ * B).trace - ((G⁻¹ * A)^2).trace / 2

theorem crossoverEdgeTraceLogCoefficient_kronecker_left
    {k : ℕ} (G A B : Matrix S S ℂ) (hG : IsUnit G.det) (H : M[k]) :
    crossoverEdgeTraceLogCoefficient (G ⊗ₖ (1 : P[k])) (A ⊗ₖ (H ⊗ₖ (1 : M[k])))
      (B ⊗ₖ ((H^2) ⊗ₖ (1 : M[k]))) =
      (k : ℂ) * (H^2).trace * crossoverEdgeTraceLogCoefficient G A B := by
  rw [crossoverEdgeTraceLogCoefficient, (ginibreKronecker_one_det_inv G hG).2]
  simp only [← Matrix.mul_kronecker_mul, Matrix.one_mul, pow_two,
    Matrix.trace_kronecker, Matrix.trace_one, Fintype.card_fin,
    crossoverEdgeTraceLogCoefficient]
  ring

theorem crossoverEdgeTraceLogCoefficient_kronecker_right
    {k : ℕ} (G A B : Matrix S S ℂ) (hG : IsUnit G.det) (H : M[k]) :
    crossoverEdgeTraceLogCoefficient (G ⊗ₖ (1 : P[k])) (A ⊗ₖ ((1 : M[k]) ⊗ₖ H))
      (B ⊗ₖ ((1 : M[k]) ⊗ₖ (H^2))) =
      (k : ℂ) * (H^2).trace * crossoverEdgeTraceLogCoefficient G A B := by
  rw [crossoverEdgeTraceLogCoefficient, (ginibreKronecker_one_det_inv G hG).2]
  simp only [← Matrix.mul_kronecker_mul, Matrix.one_mul, pow_two,
    Matrix.trace_kronecker, Matrix.trace_one, Fintype.card_fin,
    crossoverEdgeTraceLogCoefficient]
  ring

theorem sum_trace_crossoverCompactHermitianBasis_sq (k : ℕ) :
    (∑ p : Fin k × Fin k, (crossoverCompactHermitianBasis k p ^ 2).trace) = (k : ℂ)^2 := by
  rw [← Matrix.trace_sum, sum_crossoverCompactHermitianBasis_sq,
    Matrix.trace_smul, smul_eq_mul, Matrix.trace_one, Fintype.card_fin, pow_two]

/-- Summing the two pure trace-log coefficients against isotropic
Frobenius covariance multiplies the scalar coefficient by `k³`. -/
theorem sum_crossoverEdgeTraceLogCoefficient_kronecker
    (k : ℕ) (G A B C D : Matrix S S ℂ) (hG : IsUnit G.det) :
    let H := crossoverCompactHermitianBasis k
    let K := G ⊗ₖ (1 : P[k])
    (∑ p : Fin k × Fin k, (crossoverEdgeTraceLogCoefficient K (A ⊗ₖ (H p ⊗ₖ (1 : M[k])))
        (B ⊗ₖ ((H p ^ 2) ⊗ₖ (1 : M[k]))) +
      crossoverEdgeTraceLogCoefficient K (C ⊗ₖ ((1 : M[k]) ⊗ₖ H p))
        (D ⊗ₖ ((1 : M[k]) ⊗ₖ (H p ^ 2))))) =
      (k : ℂ)^3 * (crossoverEdgeTraceLogCoefficient G A B +
        crossoverEdgeTraceLogCoefficient G C D) := by
  intro H K
  simp only [K, crossoverEdgeTraceLogCoefficient_kronecker_left G A B hG,
    crossoverEdgeTraceLogCoefficient_kronecker_right G C D hG,
    ← mul_add, ← Finset.sum_mul, ← Finset.mul_sum, H,
    sum_trace_crossoverCompactHermitianBasis_sq]
  ring

end NHBandPoisson
