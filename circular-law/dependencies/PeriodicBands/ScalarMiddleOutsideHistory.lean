module

public import PeriodicBands.OriginalScalarEndpointPivots

/-! # The actual outside labels determine almost surely invertible middle panels -/

@[expose] public section
noncomputable section
open Matrix MeasureTheory
open scoped BigOperators Matrix.Norms.Elementwise
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

theorem measurePreserving_ae_target_of_ae_comp {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {μ : Measure Ω} {ν : Measure Ξ} {f : Ω → Ξ} (hf : MeasurePreserving f μ ν)
    (P : Ξ → Prop) (hP : MeasurableSet {y | P y}) (hSource : ∀ᵐ x ∂μ, P (f x)) : ∀ᵐ y ∂ν, P y := by
  have h := (ae_map_iff hf.measurable.aemeasurable hP).mpr hSource
  rwa [hf.map_eq] at h

theorem original_scalar_middle_outside_panels_isUnit_ae {w : ℕ}
    (laws : Fin w → Fin (2 * w + 1) → RealEntryLaw) (θ : Fin w → Fin (2 * w + 1) → ℝ)
    (hθ : ∀ i j, θ i j ≠ 0)
    (hNoAtom : ∀ i, (laws i ⟨0, by omega⟩).law {0} = 0 ∧ (laws i ⟨2 * w, by omega⟩).law {0} = 0) :
    ∀ᵐ outside ∂(Measure.pi (fun i => Measure.pi (fun j =>
      (laws i (untestedColumnEmbedding (scalarMiddleSquareColumns w i) j)).law))),
      IsUnit (scalarMiddleLeftPanel (originalRectangularNoise θ
        (assembleRowwiseTestedColumns (scalarMiddleSquareColumns w) outside 0))) ∧
      IsUnit (scalarMiddleRightPanel (originalRectangularNoise θ
        (assembleRowwiseTestedColumns (scalarMiddleSquareColumns w) outside 0))) := by
  let μ := Measure.pi (fun i => Measure.pi (fun j => (laws i j).law))
  let μO := Measure.pi (fun i => Measure.pi (fun j =>
    (laws i (untestedColumnEmbedding (scalarMiddleSquareColumns w i) j)).law))
  let μF := Measure.pi (fun i => Measure.pi (fun j => (laws i (scalarMiddleSquareColumns w i j)).law))
  let C := fun outside : Fin w → Fin (2 * w + 1 - w) → ℝ => scalarMiddleLeftPanel (originalRectangularNoise θ
    (assembleRowwiseTestedColumns (scalarMiddleSquareColumns w) outside 0))
  let B := fun outside : Fin w → Fin (2 * w + 1 - w) → ℝ => scalarMiddleRightPanel (originalRectangularNoise θ
    (assembleRowwiseTestedColumns (scalarMiddleSquareColumns w) outside 0))
  have hSplit := splitRowwiseTestedColumns_measurePreserving (fun i j => (laws i j).law) (scalarMiddleSquareColumns w)
  have hMP : MeasurePreserving (fun x => (splitRowwiseTestedColumns (scalarMiddleSquareColumns w) x).1) μ μO :=
    (measurePreserving_fst (μ := μO) (ν := μF)).comp hSplit
  have hMeas := scalar_middle_original_outside_panels_measurable θ
  have hSet : MeasurableSet {outside | IsUnit (C outside) ∧ IsUnit (B outside)} :=
    (hMeas.1 matrix_isUnit_measurableSet).inter (hMeas.2 matrix_isUnit_measurableSet)
  apply measurePreserving_ae_target_of_ae_comp hMP (fun outside => IsUnit (C outside) ∧ IsUnit (B outside)) hSet
  filter_upwards [original_scalar_middle_panels_isUnit_ae laws θ hθ hNoAtom] with x hx
  have hReadout := scalar_middle_original_panels_outside_readout θ x
  rw [hReadout.1, hReadout.2] at hx
  exact hx

end PeriodicBands
