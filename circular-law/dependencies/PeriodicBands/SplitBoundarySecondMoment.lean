module

public import PeriodicBands.BoundaryCompoundCoefficientEnergy
public import PeriodicBands.BoundaryCoefficientEnergy

/-! # The exact boundary determinant second moment for the actual independent normalized entry panels -/

@[expose] public section
noncomputable section
open Matrix MeasureTheory BernoulliLinearAlgebra
open scoped BigOperators ComplexConjugate Matrix.Norms.Elementwise
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2800000

theorem original_split_boundary_coefficient_evaluation {m r d : ℕ}
    (h : r + m = Fintype.card (Fin d)) (e : Fin d ≃ (Fin m ⊕ Fin r))
    (P : Matrix (Fin d) (Fin d) ℂ)
    (p : (Fin m → Fin d → ℝ) × (Fin r → Fin d → ℝ)) :
    ((Matrix.fromRows (originalRectangularNoise (fun _ _ => 1) p.1)
      (originalRectangularNoise (fun _ _ => 1) p.2 * P)).submatrix e id).det =
      boundaryCoefficientEvaluation (boundaryCompoundCoefficient h e P) p := by
  simpa only [boundaryCoefficientEvaluation, boundaryMinorTensor, Fintype.sum_prod_type,
    originalNormalizedPanelMinor] using boundary_determinant_minor_expansion h e P
      (originalRectangularNoise (fun _ _ => 1) p.1) (originalRectangularNoise (fun _ _ => 1) p.2)

theorem original_split_boundary_second_moment {m r d : ℕ}
    (h : r + m = Fintype.card (Fin d)) (e : Fin d ≃ (Fin m ⊕ Fin r))
    (P : Matrix (Fin d) (Fin d) ℂ)
    (lawsX : Fin m → Fin d → RealEntryLaw) (lawsY : Fin r → Fin d → RealEntryLaw) :
    let μ := (Measure.pi (fun i => Measure.pi (fun k => (lawsX i k).law))).prod
      (Measure.pi (fun j => Measure.pi (fun k => (lawsY j k).law)))
    let D := fun p => ((Matrix.fromRows (originalRectangularNoise (fun _ _ => 1) p.1)
      (originalRectangularNoise (fun _ _ => 1) p.2 * P)).submatrix e id).det
    Integrable (fun p => ‖D p‖ ^ 2) μ ∧
      (∫ p, ‖D p‖ ^ 2 ∂μ) =
        boundaryMinorCovarianceConstant m r d * EllipticLaw.matrixFrobeniusSq (compound r P) := by
  dsimp only
  simp_rw [original_split_boundary_coefficient_evaluation h e P]
  have hMoment := original_boundary_coefficient_second_moment lawsX lawsY (boundaryCompoundCoefficient h e P)
  rw [boundary_compound_coefficient_energy h e P] at hMoment
  exact hMoment

end PeriodicBands
