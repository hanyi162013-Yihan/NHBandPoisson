module

public import PeriodicBands.FiniteArrayC10
public import PeriodicBands.MatrixSuccessLogSquare

/-! # Integrability of the actual flat-array H0 squared

This records integrability explicitly, in addition to the numerical moment
bound. No coefficient bound or comparable-width assumption is needed.
-/

@[expose] public section
noncomputable section
open MeasureTheory
open scoped BigOperators Matrix.Norms.L2Operator
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 6000000

instance finiteOriginalArrayLaw_isProbabilityMeasure {F : Type*} (laws : F → RealEntryLaw) {M : ℕ}
    (outside : Fin M → Fin M → RealEntryLaw) (v : ℕ → ℕ)
    (tags : (k : ℕ) → Fin (v k) → Fin (v k) → F) (r : ℕ)
    (e : VariableBlockIndex v r ≃ Fin M) :
    IsProbabilityMeasure (finiteOriginalArrayLaw laws outside v tags r e) := by
  unfold finiteOriginalArrayLaw
  infer_instance

theorem finiteMatrixScale_measurable {M : ℕ} (v : ℕ → ℕ) (r : ℕ)
    (e : VariableBlockIndex v r ≃ Fin M) : Measurable (finiteMatrixScale v r e) :=
  (variableMatrixScale_measurable v r M).comp (matrix_submatrix_measurable e e)

theorem original_array_C10_scale_square_integrable {F : Type*} (laws : F → RealEntryLaw) {M : ℕ}
    (outside : Fin M → Fin M → RealEntryLaw) (v : ℕ → ℕ)
    (tags : (k : ℕ) → Fin (v k) → Fin (v k) → F)
    (θ : (k : ℕ) → Fin (v k) → Fin (v k) → ℝ) (η : Fin M → Fin M → ℝ)
    (D : Matrix (Fin M) (Fin M) ℂ) (r : ℕ) (e : VariableBlockIndex v r ≃ Fin M) :
    Integrable (fun x => finiteMatrixScale v r e (finiteOriginalMatrix v θ η D r e x) ^ 2)
      (finiteOriginalArrayLaw laws outside v tags r e) := by
  let μ := finiteOriginalArrayLaw laws outside v tags r e
  let A := finiteOriginalMatrix v θ η D r e
  let E := fun x => variableCrossEnergy v r (variableOutsideDataOfMatrix v r ((A x).submatrix e e))
  have hA : Measurable A := finiteOriginalMatrix_measurable v θ η D r e
  have hE : Measurable E := (variableCrossEnergy_measurable v r).comp
    ((variableOutsideDataOfMatrix_measurable v r).comp ((matrix_submatrix_measurable e e).comp hA))
  have hFull : Integrable (fun x => ∑ i, ∑ j, ‖A x i j‖ ^ 2) μ :=
    original_shifted_energy_integrable (finiteOriginalEntryLaw laws outside v tags r e)
      ((variableFlatWeights v θ η r e.toEmbedding).submatrix e.symm e.symm) D
  have hEInt : Integrable E μ := by
    apply hFull.mono_nonneg hE.aestronglyMeasurable
      (ae_of_all μ (fun x => variableCrossEnergy_nonneg v r _))
    apply ae_of_all
    intro x
    change variableCrossEnergy v r (variableOutsideDataOfMatrix v r ((A x).submatrix e e)) ≤ _
    calc
      _ ≤ variableOutsideEnergy v r (variableOutsideDataOfMatrix v r ((A x).submatrix e e)) :=
        variableCrossEnergy_le_full v r _
      _ = ∑ i, ∑ j, ‖A x i j‖ ^ 2 := by
        rw [variableOutsideDataOfMatrix_energy]
        exact matrix_entry_energy_equiv e (A x)
  exact coarse_scale_square_integrable μ M E hE hEInt (fun x => variableCrossEnergy_nonneg v r _)

end PeriodicBands
