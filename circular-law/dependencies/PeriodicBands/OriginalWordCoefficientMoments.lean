module

public import PeriodicBands.OriginalAugmentedMultilinearMoments
public import PeriodicBands.ScalarWordGaussianPolynomial

/-! # Exact law-independent second moments of all literal completion coefficients under arbitrary original finite-variance row patterns -/

@[expose] public section
noncomputable section
open Matrix MeasureTheory Set.powersetCard
open scoped BigOperators
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3000000

theorem original_word_coefficient_second_moment {w n m r : ℕ}
    (laws : Fin n → Fin (2 * w + 1) → RealEntryLaw)
    (θ : Fin n → Fin (2 * w + 1) → ℝ) (z : ℂ)
    (e : Fin (2 * w) ≃ (Fin m ⊕ Fin r))
    (I : Set.powersetCard (Fin (2 * w)) m) (J : Set.powersetCard (Fin (2 * w)) r) :
    Integrable (fun x => ‖scalarWordMinorPolynomial (originalRectangularNoise θ x) z e I J‖ ^ 2)
      (Measure.pi (fun i => Measure.pi (fun j => (laws i j).law))) ∧
    (∫ x, ‖scalarWordMinorPolynomial (originalRectangularNoise θ x) z e I J‖ ^ 2
      ∂Measure.pi (fun i => Measure.pi (fun j => (laws i j).law))) =
      ∑ a : Fin n → Option (Fin (2 * w + 1)), ‖scalarWordGaussianCoefficients θ z e a (I, J)‖ ^ 2 := by
  have h := original_augmented_multilinear_second_moment laws (scalarWordMinorMultilinearForm θ z e I J)
  simp_rw [scalar_word_minor_multilinear_evaluation] at h
  exact h

def scalarWordCoefficientEnergy {w n m r : ℕ}
    (θ : Fin n → Fin (2 * w + 1) → ℝ) (z : ℂ) (e : Fin (2 * w) ≃ (Fin m ⊕ Fin r)) : ℝ :=
  ∑ I, ∑ J, ∑ a : Fin n → Option (Fin (2 * w + 1)), ‖scalarWordGaussianCoefficients θ z e a (I, J)‖ ^ 2

theorem original_word_coefficient_energy_moment {w n m r : ℕ}
    (laws : Fin n → Fin (2 * w + 1) → RealEntryLaw)
    (θ : Fin n → Fin (2 * w + 1) → ℝ) (z : ℂ) (e : Fin (2 * w) ≃ (Fin m ⊕ Fin r)) :
    Integrable (fun x => EllipticLaw.matrixFrobeniusSq (scalarWordMinorPolynomial (originalRectangularNoise θ x) z e))
      (Measure.pi (fun i => Measure.pi (fun j => (laws i j).law))) ∧
    (∫ x, EllipticLaw.matrixFrobeniusSq (scalarWordMinorPolynomial (originalRectangularNoise θ x) z e)
      ∂Measure.pi (fun i => Measure.pi (fun j => (laws i j).law))) = scalarWordCoefficientEnergy θ z e := by
  have hi (I : Set.powersetCard (Fin (2 * w)) m) (J : Set.powersetCard (Fin (2 * w)) r) :=
    (original_word_coefficient_second_moment laws θ z e I J).1
  constructor
  · exact integrable_finsetSum Finset.univ (fun I _ => integrable_finsetSum Finset.univ (fun J _ => hi I J))
  · unfold EllipticLaw.matrixFrobeniusSq
    rw [integral_finsetSum _ (fun I _ => integrable_finsetSum Finset.univ (fun J _ => hi I J))]
    simp_rw [integral_finsetSum _ (fun J _ => hi _ J), (original_word_coefficient_second_moment laws θ z e _ _).2]
    rfl

theorem original_word_coefficient_energy_law_invariant {w n m r : ℕ}
    (laws laws' : Fin n → Fin (2 * w + 1) → RealEntryLaw)
    (θ : Fin n → Fin (2 * w + 1) → ℝ) (z : ℂ) (e : Fin (2 * w) ≃ (Fin m ⊕ Fin r)) :
    (∫ x, EllipticLaw.matrixFrobeniusSq (scalarWordMinorPolynomial (originalRectangularNoise θ x) z e)
      ∂Measure.pi (fun i => Measure.pi (fun j => (laws i j).law))) =
    (∫ x, EllipticLaw.matrixFrobeniusSq (scalarWordMinorPolynomial (originalRectangularNoise θ x) z e)
      ∂Measure.pi (fun i => Measure.pi (fun j => (laws' i j).law))) := by
  rw [(original_word_coefficient_energy_moment laws θ z e).2, (original_word_coefficient_energy_moment laws' θ z e).2]

end PeriodicBands
