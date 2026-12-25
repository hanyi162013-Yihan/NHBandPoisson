module

public import PeriodicBands.BoundaryMinorTensorGram
public import PeriodicBands.FiniteOrthogonalCoefficientEnergy
public import EllipticLaw.Appendix.MatrixFrobeniusMoment

/-! # Exact actual boundary-polynomial second moments from the physical minor coefficient matrix -/

@[expose] public section
noncomputable section
open Matrix MeasureTheory
open scoped BigOperators ComplexConjugate Matrix.Norms.Elementwise
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2800000

def boundaryCoefficientEvaluation {m r d : ℕ}
    (c : Matrix (Set.powersetCard (Fin d) m) (Set.powersetCard (Fin d) r) ℂ)
    (p : (Fin m → Fin d → ℝ) × (Fin r → Fin d → ℝ)) : ℂ :=
  ∑ a : Set.powersetCard (Fin d) m × Set.powersetCard (Fin d) r,
    c a.1 a.2 * boundaryMinorTensor a.1 a.2 p

theorem original_boundary_coefficient_second_moment {m r d : ℕ}
    (lawsX : Fin m → Fin d → RealEntryLaw) (lawsY : Fin r → Fin d → RealEntryLaw)
    (c : Matrix (Set.powersetCard (Fin d) m) (Set.powersetCard (Fin d) r) ℂ) :
    let μ := (Measure.pi (fun i => Measure.pi (fun k => (lawsX i k).law))).prod
      (Measure.pi (fun j => Measure.pi (fun k => (lawsY j k).law)))
    Integrable (fun p => ‖boundaryCoefficientEvaluation c p‖ ^ 2) μ ∧
      (∫ p, ‖boundaryCoefficientEvaluation c p‖ ^ 2 ∂μ) =
        boundaryMinorCovarianceConstant m r d * EllipticLaw.matrixFrobeniusSq c := by
  have hGram (a b : Set.powersetCard (Fin d) m × Set.powersetCard (Fin d) r) :
      (∫ p, boundaryMinorTensor a.1 a.2 p * conj (boundaryMinorTensor b.1 b.2 p)
        ∂(Measure.pi (fun i => Measure.pi (fun k => (lawsX i k).law))).prod
          (Measure.pi (fun j => Measure.pi (fun k => (lawsY j k).law)))) =
        if a = b then (boundaryMinorCovarianceConstant m r d : ℂ) else 0 := by
    simpa only [Prod.ext_iff] using boundary_minor_tensor_gram lawsX lawsY a.1 b.1 a.2 b.2
  have h := finite_orthogonal_coefficient_energy _ (fun a : Set.powersetCard (Fin d) m × Set.powersetCard (Fin d) r => c a.1 a.2)
    (fun a p => boundaryMinorTensor a.1 a.2 p) (boundaryMinorCovarianceConstant m r d)
    (fun a b => boundary_minor_tensor_gram_integrable lawsX lawsY a.1 b.1 a.2 b.2) hGram
  simpa only [boundaryCoefficientEvaluation, EllipticLaw.matrixFrobeniusSq, Fintype.sum_prod_type] using h

end PeriodicBands
