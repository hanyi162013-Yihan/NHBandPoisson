module

public import PeriodicBands.MaskedPivotNoise
public import PeriodicBands.ConditionalDeterminantTail
public import PeriodicBands.MatrixReindexSingularValues

/-! # Exact original-law bounds for all noise exposed before the Schur square -/

@[expose] public section
noncomputable section
open Matrix MeasureTheory
open scoped BigOperators Matrix.Norms.L2Operator
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 5000000

theorem original_pivot_exposure_norm_tail {N r s : ℕ} (hN : 0 < N)
    (laws : Fin N → Fin N → RealEntryLaw) (rows cols : (Fin r ⊕ Fin s) ≃ Fin N)
    (θ : Fin N → Fin N → ℝ) {B : ℝ} (hB : 0 ≤ B) (hθ : ∀ i j, θ i j ^ 2 ≤ B) :
    (originalPivotOutsideLaw laws rows cols).real
      {outside | (N : ℝ) ^ 2 < ‖pivotExposedNoise N (fun i j => θ (rows i) (cols j)) outside‖} ≤
      B / (N : ℝ) ^ 3 := by
  let Z := originalRectangularNoise (pivotTouchingWeights rows cols θ)
  let readout := fun x : Fin N → Fin N → ℝ => (splitPivotSquare (fun i j => x (rows i) (cols j))).1
  let H := pivotExposedNoise N (fun i j => θ (rows i) (cols j))
  let E := {outside | (N : ℝ) ^ 2 < ‖H outside‖}
  have hE : MeasurableSet E := measurableSet_lt measurable_const (pivot_exposed_noise_measurable N _).norm
  have hMP := original_pivot_outside_readout_measurePreserving laws rows cols
  have hEq := congrArg ENNReal.toReal (hMP.measure_preimage hE.nullMeasurableSet)
  have hSet : readout ⁻¹' E = {x | (N : ℝ) ^ 2 < ‖Z x‖} := by
    ext x
    change (N : ℝ) ^ 2 < ‖H (readout x)‖ ↔ (N : ℝ) ^ 2 < ‖Z x‖
    rw [show H (readout x) = (Z x).submatrix rows cols from (masked_original_noise_eq_pivot_exposure rows cols θ x).symm,
      matrix_operator_norm_reindex_equiv]
  have hEqReal : (Measure.pi (fun i => Measure.pi (fun j => (laws i j).law))).real (readout ⁻¹' E) =
      (originalPivotOutsideLaw laws rows cols).real E := hEq
  change (originalPivotOutsideLaw laws rows cols).real E ≤ _
  rw [← hEqReal, hSet]
  have hNReal : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hRaw := original_noise_operator_norm_tail_from_row_variance laws (pivotTouchingWeights rows cols θ)
    hB (by positivity : 0 < (N : ℝ) ^ 2) (pivot_touching_weights_row_budget hN rows cols θ hB hθ)
  apply hRaw.trans_eq
  field_simp

theorem original_pivot_exposure_graph_tail {N r s : ℕ} (hN : 0 < N)
    (laws : Fin N → Fin N → RealEntryLaw) (rows cols : (Fin r ⊕ Fin s) ≃ Fin N)
    (θ : Fin N → Fin N → ℝ) {B : ℝ} (hB : 0 ≤ B) (hθ : ∀ i j, θ i j ^ 2 ≤ B) :
    (originalPivotOutsideLaw laws rows cols).real
      {outside | (N : ℝ) * (1 + Real.log (1 + B)) / 2 <
        graphLogVolume (pivotExposedNoise N (fun i j => θ (rows i) (cols j)) outside)} ≤
      Real.exp (-(N : ℝ)) := by
  let Z := originalRectangularNoise (pivotTouchingWeights rows cols θ)
  let readout := fun x : Fin N → Fin N → ℝ => (splitPivotSquare (fun i j => x (rows i) (cols j))).1
  let H := pivotExposedNoise N (fun i j => θ (rows i) (cols j))
  let E := {outside | (N : ℝ) * (1 + Real.log (1 + B)) / 2 < graphLogVolume (H outside)}
  have hE : MeasurableSet E := measurableSet_lt measurable_const
    (graphLogVolume_measurable.comp (pivot_exposed_noise_measurable N _))
  have hMP := original_pivot_outside_readout_measurePreserving laws rows cols
  have hEq := congrArg ENNReal.toReal (hMP.measure_preimage hE.nullMeasurableSet)
  have hSet : readout ⁻¹' E = {x | (N : ℝ) * (1 + Real.log (1 + B)) / 2 < rectangularGraphLogVolume (Z x)} := by
    ext x
    change (N : ℝ) * (1 + Real.log (1 + B)) / 2 < graphLogVolume (H (readout x)) ↔
      (N : ℝ) * (1 + Real.log (1 + B)) / 2 < rectangularGraphLogVolume (Z x)
    rw [show H (readout x) = (Z x).submatrix rows cols from (masked_original_noise_eq_pivot_exposure rows cols θ x).symm,
      graph_log_volume_reindex_equivs, rectangularGraphLogVolume_square_eq]
  have hEqReal : (Measure.pi (fun i => Measure.pi (fun j => (laws i j).law))).real (readout ⁻¹' E) =
      (originalPivotOutsideLaw laws rows cols).real E := hEq
  change (originalPivotOutsideLaw laws rows cols).real E ≤ _
  rw [← hEqReal, hSet]
  exact original_noise_graph_volume_exponential_tail laws (pivotTouchingWeights rows cols θ)
    hB (pivot_touching_weights_row_budget hN rows cols θ hB hθ)

theorem original_pivot_exposure_combined_tail {N r s : ℕ} (hN : 0 < N)
    (laws : Fin N → Fin N → RealEntryLaw) (rows cols : (Fin r ⊕ Fin s) ≃ Fin N)
    (θ : Fin N → Fin N → ℝ) {B : ℝ} (hB : 0 ≤ B) (hθ : ∀ i j, θ i j ^ 2 ≤ B) :
    (originalPivotOutsideLaw laws rows cols).real
      {outside | (N : ℝ) ^ 2 < ‖pivotExposedNoise N (fun i j => θ (rows i) (cols j)) outside‖ ∨
        (N : ℝ) * (1 + Real.log (1 + B)) / 2 <
          graphLogVolume (pivotExposedNoise N (fun i j => θ (rows i) (cols j)) outside)} ≤
      B / (N : ℝ) ^ 3 + Real.exp (-(N : ℝ)) := by
  apply (measureReal_union_le _ _).trans
  exact add_le_add (original_pivot_exposure_norm_tail hN laws rows cols θ hB hθ)
    (original_pivot_exposure_graph_tail hN laws rows cols θ hB hθ)

end PeriodicBands
