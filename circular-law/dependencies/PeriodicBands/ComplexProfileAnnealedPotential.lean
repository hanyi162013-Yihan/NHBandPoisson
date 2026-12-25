module

public import PeriodicBands.ComplexDeterminantSecondMoment
public import PeriodicBands.OriginalProfileAnnealedPotential
public import PeriodicBands.StandardGaussianRealEntry

/-! # The actual complex profile annealed potential agrees with the real Gaussian reference -/

@[expose] public section
noncomputable section
open Matrix MeasureTheory EllipticLaw EllipticLaw.Section4
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000

def complexProfileAnnealedLogDet {M : ℕ} (laws : Fin M → Fin M → CenteredUnitLaw)
    (S : Matrix (Fin M) (Fin M) ℝ) (z : ℂ) : ℝ :=
  (1 / 2) * Real.log (∫ x : Fin M → Fin M → ℂ, ‖(randomMatrix S x - z • 1).det‖ ^ 2
    ∂Measure.pi (fun i => Measure.pi (fun j => (laws i j).law)))

theorem complex_profile_determinant_second_moment_eq {M : ℕ}
    (laws : Fin M → Fin M → CenteredUnitLaw) (S : Matrix (Fin M) (Fin M) ℝ) (z : ℂ) :
    (∫ x : Fin M → Fin M → ℂ, ‖(randomMatrix S x - z • 1).det‖ ^ 2
      ∂Measure.pi (fun i => Measure.pi (fun j => (laws i j).law))) =
      determinantRowChoiceEnergy (fun i j => (Real.sqrt (S i j) : ℂ)) (-z • 1) := by
  have hMatrix (x : Fin M → Fin M → ℂ) : randomMatrix S x - z • 1 =
      fun i j => (Real.sqrt (S i j) : ℂ) * x i j + (-z • (1 : Matrix (Fin M) (Fin M) ℂ)) i j := by
    ext i j
    simp only [randomMatrix, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  simp_rw [hMatrix]
  exact complex_deformed_determinant_second_moment laws _ _

theorem complex_profile_annealed_eq_real_reference {M : ℕ}
    (laws : Fin M → Fin M → CenteredUnitLaw) (S : Matrix (Fin M) (Fin M) ℝ) (z : ℂ) :
    complexProfileAnnealedLogDet laws S z =
      originalProfileAnnealedLogDet (fun _ _ => standardGaussianRealEntryLaw) S z := by
  rw [complexProfileAnnealedLogDet, originalProfileAnnealedLogDet,
    complex_profile_determinant_second_moment_eq, original_profile_determinant_second_moment_eq]

theorem complex_profile_annealed_log_det_continuous {M : ℕ}
    (laws : Fin M → Fin M → CenteredUnitLaw) (S : Matrix (Fin M) (Fin M) ℝ)
    (hDiag : ∀ i, 0 < S i i) : Continuous (complexProfileAnnealedLogDet laws S) := by
  have hEq : complexProfileAnnealedLogDet laws S =
      originalProfileAnnealedLogDet (fun _ _ => standardGaussianRealEntryLaw) S :=
    funext (complex_profile_annealed_eq_real_reference laws S)
  rw [hEq]
  exact original_profile_annealed_log_det_continuous _ S hDiag

end PeriodicBands
