module

public import PeriodicBands.ComplexProfileAnnealedPotential

/-! # Local integrability and positivity of the actual complex profile annealed center -/

@[expose] public section
noncomputable section
open Matrix MeasureTheory EllipticLaw.Section4
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem complex_profile_annealed_log_det_integrableOn {M : ℕ}
    (laws : Fin M → Fin M → CenteredUnitLaw) (S : Matrix (Fin M) (Fin M) ℝ)
    (hDiag : ∀ i, 0 < S i i) (s : Set ℂ) {R : ℝ} (hBound : ∀ z ∈ s, ‖z‖ ≤ R) :
    IntegrableOn (complexProfileAnnealedLogDet laws S) s := by
  have hEq := funext (complex_profile_annealed_eq_real_reference laws S)
  rw [hEq]
  exact original_profile_annealed_log_det_integrableOn _ S hDiag s hBound

theorem complex_profile_determinant_second_moment_positive {M : ℕ}
    (laws : Fin M → Fin M → CenteredUnitLaw) (S : Matrix (Fin M) (Fin M) ℝ)
    (hDiag : ∀ i, 0 < S i i) (z : ℂ) :
    0 < ∫ x : Fin M → Fin M → ℂ, ‖(randomMatrix S x - z • 1).det‖ ^ 2
      ∂Measure.pi (fun i => Measure.pi (fun j => (laws i j).law)) := by
  rw [complex_profile_determinant_second_moment_eq,
    ← original_profile_determinant_second_moment_eq (fun _ _ => standardGaussianRealEntryLaw) S z]
  exact original_profile_determinant_second_moment_positive _ S hDiag z

end PeriodicBands
