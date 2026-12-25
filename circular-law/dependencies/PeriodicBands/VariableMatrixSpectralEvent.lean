module

public import PeriodicBands.VariableFlatBlockAlgebra
public import PeriodicBands.MatrixSingularContinuity

/-! # Intrinsic matrix H0 and the Borel C.10 exceptional event -/

@[expose] public section
noncomputable section
open MeasureTheory
open scoped Matrix.Norms.L2Operator
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 5000000

def variableMatrixScale (v : ℕ → ℕ) (r M : ℕ)
    (A : Matrix (VariableBlockIndex v r) (VariableBlockIndex v r) ℂ) : ℝ :=
  coarseHilbertSchmidtScale M (variableCrossEnergy v r (variableOutsideDataOfMatrix v r A))

theorem variableMatrixScale_measurable (v : ℕ → ℕ) (r M : ℕ) : Measurable (variableMatrixScale v r M) :=
  (coarseHilbertSchmidtScale_measurable M).comp
    ((variableCrossEnergy_measurable v r).comp (variableOutsideDataOfMatrix_measurable v r))

theorem variableMatrixScale_ambient {Ω : Type*} (M : ℕ) (v : ℕ → ℕ)
    (θ : (k : ℕ) → Fin (v k) → Fin (v k) → ℝ) (r : ℕ)
    (off : Ω → VariableBlockOutsideData v r) (z : VariableBlockSamples Ω v r) :
    variableMatrixScale v r M (ambientNormalizedVariableMatrix M v θ r off z) =
      variableOutsideScale v r M off (variableOutside v r z) := by
  unfold variableMatrixScale variableOutsideScale ambientNormalizedVariableMatrix
  rw [variableOriginalMatrix_cross_energy]

def VariableMatrixSpectralFailure (v : ℕ → ℕ) (r M a d : ℕ) (K : ℝ) :
    Set (Matrix (VariableBlockIndex v r) (VariableBlockIndex v r) ℂ) :=
  {A | matrixSingularValues A (M - 1) < 1 / (M : ℝ) ^ a ∨
    ∃ j : Fin M, (M : ℝ) ^ (1 / 4 : ℝ) ≤ j.val ∧
      matrixSingularValues A (M - j.val - 1) <
        (1 / (K * variableMatrixScale v r M A ^ d)) * ((j.val : ℝ) / M) ^ d}

theorem variableMatrixSpectralFailure_measurableSet (v : ℕ → ℕ) (r M a d : ℕ) (K : ℝ) :
    MeasurableSet (VariableMatrixSpectralFailure v r M a d K) := by
  have hLeast : MeasurableSet {A : Matrix (VariableBlockIndex v r) (VariableBlockIndex v r) ℂ |
      matrixSingularValues A (M - 1) < 1 / (M : ℝ) ^ a} :=
    measurableSet_lt (matrix_singular_measurable _) measurable_const
  have hQuant : MeasurableSet {A : Matrix (VariableBlockIndex v r) (VariableBlockIndex v r) ℂ |
      ∃ j : Fin M, (M : ℝ) ^ (1 / 4 : ℝ) ≤ j.val ∧
        matrixSingularValues A (M - j.val - 1) <
          (1 / (K * variableMatrixScale v r M A ^ d)) * ((j.val : ℝ) / M) ^ d} := by
    classical
    simp only [Set.ofPred_exists]
    apply MeasurableSet.iUnion
    intro j
    by_cases hj : (M : ℝ) ^ (1 / 4 : ℝ) ≤ j.val
    · have hScale := variableMatrixScale_measurable v r M
      have hBound : Measurable (fun A => (1 / (K * variableMatrixScale v r M A ^ d)) * ((j.val : ℝ) / M) ^ d) := by
        fun_prop
      simpa only [hj, true_and] using measurableSet_lt (matrix_singular_measurable (M - j.val - 1)) hBound
    · simp only [hj, false_and, Set.ofPred_false, MeasurableSet.empty]
  exact hLeast.union hQuant

end PeriodicBands
