module

public import PeriodicBands.ComplexAugmentedMultilinearMoments
public import PeriodicBands.ComplexScalarWordGaussianPolynomial

/-! # Exact law-independent second moments of all literal completion coefficients under arbitrary original finite-variance row patterns -/

@[expose] public section
noncomputable section
open Matrix MeasureTheory Set.powersetCard
open scoped BigOperators
open EllipticLaw.Section4
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3000000

theorem complex_word_coefficient_second_moment {w n m r : ℕ}
    (laws : Fin n → Fin (2 * w + 1) → CenteredUnitLaw)
    (θ : Fin n → Fin (2 * w + 1) → ℂ) (z : ℂ)
    (e : Fin (2 * w) ≃ (Fin m ⊕ Fin r))
    (I : Set.powersetCard (Fin (2 * w)) m) (J : Set.powersetCard (Fin (2 * w)) r) :
    Integrable (fun x => ‖scalarWordMinorPolynomial (complexRectangularNoise θ x) z e I J‖ ^ 2)
      (Measure.pi (fun i => Measure.pi (fun j => (laws i j).law))) ∧
    (∫ x, ‖scalarWordMinorPolynomial (complexRectangularNoise θ x) z e I J‖ ^ 2
      ∂Measure.pi (fun i => Measure.pi (fun j => (laws i j).law))) =
      ∑ a : Fin n → Option (Fin (2 * w + 1)), ‖complexScalarWordGaussianCoefficients θ z e a (I, J)‖ ^ 2 := by
  have h := complex_augmented_multilinear_second_moment laws (complexScalarWordMinorMultilinearForm θ z e I J)
  simp_rw [complexScalar_word_minor_multilinear_evaluation] at h
  exact h

def complexScalarWordCoefficientEnergy {w n m r : ℕ}
    (θ : Fin n → Fin (2 * w + 1) → ℂ) (z : ℂ) (e : Fin (2 * w) ≃ (Fin m ⊕ Fin r)) : ℝ :=
  ∑ I, ∑ J, ∑ a : Fin n → Option (Fin (2 * w + 1)), ‖complexScalarWordGaussianCoefficients θ z e a (I, J)‖ ^ 2

theorem complex_word_coefficient_energy_moment {w n m r : ℕ}
    (laws : Fin n → Fin (2 * w + 1) → CenteredUnitLaw)
    (θ : Fin n → Fin (2 * w + 1) → ℂ) (z : ℂ) (e : Fin (2 * w) ≃ (Fin m ⊕ Fin r)) :
    Integrable (fun x => EllipticLaw.matrixFrobeniusSq (scalarWordMinorPolynomial (complexRectangularNoise θ x) z e))
      (Measure.pi (fun i => Measure.pi (fun j => (laws i j).law))) ∧
    (∫ x, EllipticLaw.matrixFrobeniusSq (scalarWordMinorPolynomial (complexRectangularNoise θ x) z e)
      ∂Measure.pi (fun i => Measure.pi (fun j => (laws i j).law))) = complexScalarWordCoefficientEnergy θ z e := by
  have hi (I : Set.powersetCard (Fin (2 * w)) m) (J : Set.powersetCard (Fin (2 * w)) r) :=
    (complex_word_coefficient_second_moment laws θ z e I J).1
  constructor
  · exact integrable_finsetSum Finset.univ (fun I _ => integrable_finsetSum Finset.univ (fun J _ => hi I J))
  · unfold EllipticLaw.matrixFrobeniusSq
    rw [integral_finsetSum _ (fun I _ => integrable_finsetSum Finset.univ (fun J _ => hi I J))]
    simp_rw [integral_finsetSum _ (fun J _ => hi _ J), (complex_word_coefficient_second_moment laws θ z e _ _).2]
    rfl

theorem complex_word_coefficient_energy_law_invariant {w n m r : ℕ}
    (laws laws' : Fin n → Fin (2 * w + 1) → CenteredUnitLaw)
    (θ : Fin n → Fin (2 * w + 1) → ℂ) (z : ℂ) (e : Fin (2 * w) ≃ (Fin m ⊕ Fin r)) :
    (∫ x, EllipticLaw.matrixFrobeniusSq (scalarWordMinorPolynomial (complexRectangularNoise θ x) z e)
      ∂Measure.pi (fun i => Measure.pi (fun j => (laws i j).law))) =
    (∫ x, EllipticLaw.matrixFrobeniusSq (scalarWordMinorPolynomial (complexRectangularNoise θ x) z e)
      ∂Measure.pi (fun i => Measure.pi (fun j => (laws' i j).law))) := by
  rw [(complex_word_coefficient_energy_moment laws θ z e).2, (complex_word_coefficient_energy_moment laws' θ z e).2]

end PeriodicBands
