module

public import PeriodicBands.ScalarCoordinateBoundaryColumns
public import PeriodicBands.ComplexNoisePolynomialCutoff

/-! # The literal coordinate completion coefficient is a continuous polynomial of the physical entry array -/

@[expose] public section
noncomputable section
open Matrix Set.powersetCard EllipticLaw.Section4
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3000000

theorem complex_scalar_word_minor_polynomial_continuous {w n m r : ℕ}
    (θ : Fin n → Fin (2 * w + 1) → ℂ) (z : ℂ)
    (e : Fin (2 * w) ≃ (Fin m ⊕ Fin r))
    (I : Set.powersetCard (Fin (2 * w)) m) (J : Set.powersetCard (Fin (2 * w)) r) :
    Continuous (fun x => scalarWordMinorPolynomial (complexRectangularNoise θ x) z e I J) := by
  simp_rw [scalarWordMinorPolynomial, scalar_boundary_completion_stacked]
  apply Continuous.matrix_det
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  cases i with
  | inl i => exact continuous_const
  | inr i =>
    change Continuous (fun x => scalarFiniteRecurrenceMatrix (complexRectangularNoise θ x) z i (finSumFinEquiv j))
    unfold scalarFiniteRecurrenceMatrix scalarFiniteWindowCoefficient
    split_ifs <;> (try simp only [complexRectangularNoise]) <;> fun_prop

end PeriodicBands
