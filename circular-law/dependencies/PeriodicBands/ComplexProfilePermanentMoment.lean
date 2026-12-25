module

public import PeriodicBands.ComplexProfileAnnealedPotential
public import PeriodicBands.OriginalProfilePermanentMoment

/-! # Arbitrary independent complex entry patterns have the exact profile permanent center -/

@[expose] public section
noncomputable section
open Matrix MeasureTheory EllipticLaw EllipticLaw.Section4
namespace PeriodicBands

theorem complex_profile_second_moment_permanent {M : ℕ}
    (laws : Fin M → Fin M → CenteredUnitLaw)
    (S : Matrix (Fin M) (Fin M) ℝ) (hS : ∀ i j, 0 ≤ S i j) (z : ℂ) :
    (∫ x : Fin M → Fin M → ℂ, ‖(randomMatrix S x - z • 1).det‖ ^ 2
      ∂Measure.pi (fun i => Measure.pi (fun j => (laws i j).law))) =
      (S + ‖z‖ ^ 2 • 1).permanent := by
  rw [complex_profile_determinant_second_moment_eq,
    ← original_profile_determinant_second_moment_eq (fun _ _ => standardGaussianRealEntryLaw) S z]
  exact original_profile_second_moment_permanent standardGaussianRealEntryLaw S hS z

theorem complex_profile_annealed_eq_permanent_pressure {M : ℕ}
    (laws : Fin M → Fin M → CenteredUnitLaw)
    (S : Matrix (Fin M) (Fin M) ℝ) (hS : ∀ i j, 0 ≤ S i j) (z : ℂ) :
    complexProfileAnnealedLogDet laws S z / M = permanentPressure S (fun _ => 0) z := by
  rw [complex_profile_annealed_eq_real_reference]
  exact original_profile_annealed_eq_permanent_pressure standardGaussianRealEntryLaw S hS z

end PeriodicBands
