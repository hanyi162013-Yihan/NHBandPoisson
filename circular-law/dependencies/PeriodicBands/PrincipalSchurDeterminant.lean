module

public import PeriodicBands.PrincipalSchurArea
public import PeriodicBands.DenseSquareLogMean

/-! # Exact principal Schur factorization and the literal common interior second moment -/

@[expose] public section
noncomputable section
open Matrix MeasureTheory
open scoped BigOperators Matrix.Norms.Elementwise
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 5000000

theorem principal_shifted_block_matrix {w m : ℕ}
    (Z : Matrix (Fin w) (Fin w) ℂ) (B : Matrix (Fin w) (Fin m) ℂ)
    (C : Matrix (Fin m) (Fin w) ℂ) (E : Matrix (Fin m) (Fin m) ℂ) (z : ℂ) :
    Matrix.fromBlocks Z B C E - Matrix.scalar (Fin w ⊕ Fin m) z =
      Matrix.fromBlocks (Z - Matrix.scalar (Fin w) z) B C (E - Matrix.scalar (Fin m) z) := by
  ext i j
  rcases i with i | i <;> rcases j with j | j <;>
    simp [Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply]

theorem principal_shifted_block_det_norm {w m : ℕ}
    (Z : Matrix (Fin w) (Fin w) ℂ) (B : Matrix (Fin w) (Fin m) ℂ)
    (C : Matrix (Fin m) (Fin w) ℂ) (E : Matrix (Fin m) (Fin m) ℂ) (z : ℂ)
    (hE : IsUnit (E - Matrix.scalar (Fin m) z)) :
    ‖(Matrix.fromBlocks Z B C E - Matrix.scalar (Fin w ⊕ Fin m) z).det‖ =
      ‖(E - Matrix.scalar (Fin m) z).det‖ * ‖(Z + principalSchurDeformation B C E z).det‖ := by
  letI : Invertible (E - Matrix.scalar (Fin m) z) := hE.invertible
  have hDet := Matrix.det_fromBlocks₂₂ (Z - Matrix.scalar (Fin w) z) B C (E - Matrix.scalar (Fin m) z)
  rw [Matrix.invOf_eq_nonsing_inv] at hDet
  have hSchur : Z - Matrix.scalar (Fin w) z - B * (E - Matrix.scalar (Fin m) z)⁻¹ * C =
      Z + principalSchurDeformation B C E z := by
    unfold principalSchurDeformation
    abel
  rw [hSchur] at hDet
  rw [principal_shifted_block_matrix, hDet, norm_mul]

theorem principal_shifted_block_log_norm {w m : ℕ}
    (Z : Matrix (Fin w) (Fin w) ℂ) (B : Matrix (Fin w) (Fin m) ℂ)
    (C : Matrix (Fin m) (Fin w) ℂ) (E : Matrix (Fin m) (Fin m) ℂ) (z : ℂ)
    (hE : IsUnit (E - Matrix.scalar (Fin m) z)) (hZ : (Z + principalSchurDeformation B C E z).det ≠ 0) :
    Real.log ‖(Matrix.fromBlocks Z B C E - Matrix.scalar (Fin w ⊕ Fin m) z).det‖ =
      Real.log ‖(E - Matrix.scalar (Fin m) z).det‖ + Real.log ‖(Z + principalSchurDeformation B C E z).det‖ := by
  rw [principal_shifted_block_det_norm Z B C E z hE]
  exact Real.log_mul (norm_ne_zero_iff.mpr ((Matrix.isUnit_iff_isUnit_det _).mp hE).ne_zero)
    (norm_ne_zero_iff.mpr hZ)

theorem principal_original_conditional_second_moment {w m : ℕ}
    (laws : Fin w → Fin w → RealEntryLaw) (θ : Fin w → Fin w → ℝ)
    (B : Matrix (Fin w) (Fin m) ℂ) (C : Matrix (Fin m) (Fin w) ℂ)
    (E : Matrix (Fin m) (Fin m) ℂ) (z : ℂ) (hE : IsUnit (E - Matrix.scalar (Fin m) z)) :
    let μ := Measure.pi (fun i => Measure.pi (fun j => (laws i j).law))
    let f := fun x => ‖(Matrix.fromBlocks (originalRectangularNoise θ x) B C E - Matrix.scalar (Fin w ⊕ Fin m) z).det‖ ^ 2
    Integrable f μ ∧ (∫ x, f x ∂μ) =
      ‖(E - Matrix.scalar (Fin m) z).det‖ ^ 2 * denseSquareMeanEnergy θ (principalSchurDeformation B C E z) := by
  have hFun : (fun x => ‖(Matrix.fromBlocks (originalRectangularNoise θ x) B C E - Matrix.scalar (Fin w ⊕ Fin m) z).det‖ ^ 2) =
      (fun x => ‖(E - Matrix.scalar (Fin m) z).det‖ ^ 2 * ‖(originalRectangularNoise θ x + principalSchurDeformation B C E z).det‖ ^ 2) := by
    funext x
    rw [principal_shifted_block_det_norm _ B C E z hE, mul_pow]
  dsimp only
  rw [hFun]
  refine ⟨(original_noise_deformed_det_square_integrable laws θ _).const_mul _, ?_⟩
  rw [integral_const_mul, dense_square_mean_energy_actual]

end PeriodicBands
