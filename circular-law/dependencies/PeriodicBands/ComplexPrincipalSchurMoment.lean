module

public import PeriodicBands.PrincipalSchurArea
public import PeriodicBands.ComplexDenseSquareLogMean
public import PeriodicBands.ComplexSquareUpperLogLoss
public import PeriodicBands.PrincipalSchurDeterminant

/-! # Exact principal Schur factorization and the literal common interior second moment -/

@[expose] public section
noncomputable section
open Matrix MeasureTheory EllipticLaw.Section4
open scoped BigOperators Matrix.Norms.Elementwise
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 5000000

theorem principal_complex_conditional_second_moment {w m : ℕ}
    (laws : Fin w → Fin w → CenteredUnitLaw) (θ : Fin w → Fin w → ℂ)
    (B : Matrix (Fin w) (Fin m) ℂ) (C : Matrix (Fin m) (Fin w) ℂ)
    (E : Matrix (Fin m) (Fin m) ℂ) (z : ℂ) (hE : IsUnit (E - Matrix.scalar (Fin m) z)) :
    let μ := Measure.pi (fun i => Measure.pi (fun j => (laws i j).law))
    let f := fun x => ‖(Matrix.fromBlocks (complexRectangularNoise θ x) B C E - Matrix.scalar (Fin w ⊕ Fin m) z).det‖ ^ 2
    Integrable f μ ∧ (∫ x, f x ∂μ) =
      ‖(E - Matrix.scalar (Fin m) z).det‖ ^ 2 * complexDenseSquareMeanEnergy θ (principalSchurDeformation B C E z) := by
  have hFun : (fun x => ‖(Matrix.fromBlocks (complexRectangularNoise θ x) B C E - Matrix.scalar (Fin w ⊕ Fin m) z).det‖ ^ 2) =
      (fun x => ‖(E - Matrix.scalar (Fin m) z).det‖ ^ 2 * ‖(complexRectangularNoise θ x + principalSchurDeformation B C E z).det‖ ^ 2) := by
    funext x
    rw [principal_shifted_block_det_norm _ B C E z hE, mul_pow]
  dsimp only
  rw [hFun]
  refine ⟨(complex_noise_deformed_det_square_integrable laws θ _).const_mul _, ?_⟩
  rw [integral_const_mul, complex_dense_square_mean_energy_actual]

end PeriodicBands
