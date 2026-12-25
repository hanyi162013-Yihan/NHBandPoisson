module

public import PeriodicBands.ComplexGaussianMatrixIsotropy
public import PeriodicBands.NormalizedFrameExterior

/-! # The Gaussian-normalized exterior probe has its actual unitary-invariant sampling law -/

@[expose] public section
noncomputable section
open Matrix BernoulliLinearAlgebra MeasureTheory
open scoped BigOperators Matrix.Norms.Elementwise
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000

def gaussianExteriorProbeLaw (d r : ℕ) : Measure (EuclideanSpace ℂ (Set.powersetCard (Fin d) r)) :=
  Measure.map normalizedFrameExterior (complexGaussianMatrixLaw d r)

instance gaussianExteriorProbeLaw_probability (d r : ℕ) : IsProbabilityMeasure (gaussianExteriorProbeLaw d r) :=
  (Measure.isProbabilityMeasure_map_iff (normalizedFrameExterior_measurable d r).aemeasurable).mpr inferInstance

theorem gaussian_exterior_probe_measurePreserving (d r : ℕ) :
    MeasurePreserving normalizedFrameExterior (complexGaussianMatrixLaw d r) (gaussianExteriorProbeLaw d r) :=
  ⟨normalizedFrameExterior_measurable d r, rfl⟩

theorem gaussian_exterior_probe_unitary_measurePreserving {d r : ℕ}
    (U : EuclideanSpace ℂ (Fin d) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin d)) :
    MeasurePreserving (compound r (complexUnitaryMatrix U)).toEuclideanLin
      (gaussianExteriorProbeLaw d r) (gaussianExteriorProbeLaw d r) := by
  let T := (compound r (complexUnitaryMatrix U)).toEuclideanLin
  have hT : Measurable T := by
    change Measurable (fun x : EuclideanSpace ℂ (Set.powersetCard (Fin d) r) => WithLp.toLp 2
      (fun I => ∑ J, compound r (complexUnitaryMatrix U) I J * x J))
    fun_prop
  have hNorm := normalizedFrameExterior_measurable d r
  have hMul := complex_gaussian_matrix_unitary_measurePreserving (r := r) U
  refine ⟨hT, ?_⟩
  change Measure.map T (Measure.map normalizedFrameExterior (complexGaussianMatrixLaw d r)) =
    Measure.map normalizedFrameExterior (complexGaussianMatrixLaw d r)
  rw [Measure.map_map hT hNorm]
  have hComposition : T ∘ normalizedFrameExterior =
      normalizedFrameExterior ∘ (fun Y : Matrix (Fin d) (Fin r) ℂ => complexUnitaryMatrix U * Y) := by
    funext Y
    exact (normalized_frame_exterior_unitary_action _ (complex_unitary_matrix_gram U) Y).symm
  rw [hComposition, ← Measure.map_map hNorm hMul.measurable, hMul.map_eq]

end PeriodicBands
