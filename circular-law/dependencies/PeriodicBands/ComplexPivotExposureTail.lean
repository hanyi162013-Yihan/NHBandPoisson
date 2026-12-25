module

public import PeriodicBands.MaskedComplexPivotNoise
public import PeriodicBands.ConditionalDeterminantTail
public import PeriodicBands.MatrixReindexSingularValues

/-! # Exact original-law bounds for all noise exposed before the Schur square -/

@[expose] public section
noncomputable section
open Matrix MeasureTheory EllipticLaw.Section4
open scoped BigOperators Matrix.Norms.L2Operator
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 5000000

theorem complex_pivot_exposure_norm_tail {N r s : ℕ} (hN : 0 < N)
    (laws : Fin N → Fin N → CenteredUnitLaw) (rows cols : (Fin r ⊕ Fin s) ≃ Fin N)
    (θ : Fin N → Fin N → ℂ) {B : ℝ} (hB : 0 ≤ B) (hθ : ∀ i j, ‖θ i j‖ ^ 2 ≤ B) :
    (complexPivotOutsideLaw laws rows cols).real
      {outside | (N : ℝ) ^ 2 < ‖complexPivotExposedNoise N (fun i j => θ (rows i) (cols j)) outside‖} ≤
      B / (N : ℝ) ^ 3 := by
  let Z := complexRectangularNoise (complexPivotTouchingWeights rows cols θ)
  let readout := fun x : Fin N → Fin N → ℂ => (splitPivotSquare (fun i j => x (rows i) (cols j))).1
  let H := complexPivotExposedNoise N (fun i j => θ (rows i) (cols j))
  let E := {outside | (N : ℝ) ^ 2 < ‖H outside‖}
  have hE : MeasurableSet E := measurableSet_lt measurable_const (complex_pivot_exposed_noise_measurable N _).norm
  have hMP := complex_pivot_outside_readout_measurePreserving laws rows cols
  have hEq := congrArg ENNReal.toReal (hMP.measure_preimage hE.nullMeasurableSet)
  have hSet : readout ⁻¹' E = {x | (N : ℝ) ^ 2 < ‖Z x‖} := by
    ext x
    change (N : ℝ) ^ 2 < ‖H (readout x)‖ ↔ (N : ℝ) ^ 2 < ‖Z x‖
    rw [show H (readout x) = (Z x).submatrix rows cols from (masked_complex_noise_eq_pivot_exposure rows cols θ x).symm,
      matrix_operator_norm_reindex_equiv]
  have hEqReal : (Measure.pi (fun i => Measure.pi (fun j => (laws i j).law))).real (readout ⁻¹' E) =
      (complexPivotOutsideLaw laws rows cols).real E := hEq
  change (complexPivotOutsideLaw laws rows cols).real E ≤ _
  rw [← hEqReal, hSet]
  exact complex_noise_polynomial_norm_cutoff hN (le_refl N) laws
    (complexPivotTouchingWeights rows cols θ) hB
    (complex_pivot_touching_weights_square_bound rows cols θ hB hθ)

theorem complex_pivot_exposure_graph_tail {N r s : ℕ} (hN : 0 < N)
    (laws : Fin N → Fin N → CenteredUnitLaw) (rows cols : (Fin r ⊕ Fin s) ≃ Fin N)
    (θ : Fin N → Fin N → ℂ) {B : ℝ} (hB : 0 ≤ B) (hθ : ∀ i j, ‖θ i j‖ ^ 2 ≤ B) :
    (complexPivotOutsideLaw laws rows cols).real
      {outside | (N : ℝ) * (1 + Real.log (1 + B)) / 2 <
        graphLogVolume (complexPivotExposedNoise N (fun i j => θ (rows i) (cols j)) outside)} ≤
      Real.exp (-(N : ℝ)) := by
  let Z := complexRectangularNoise (complexPivotTouchingWeights rows cols θ)
  let readout := fun x : Fin N → Fin N → ℂ => (splitPivotSquare (fun i j => x (rows i) (cols j))).1
  let H := complexPivotExposedNoise N (fun i j => θ (rows i) (cols j))
  let E := {outside | (N : ℝ) * (1 + Real.log (1 + B)) / 2 < graphLogVolume (H outside)}
  have hE : MeasurableSet E := measurableSet_lt measurable_const
    (graphLogVolume_measurable.comp (complex_pivot_exposed_noise_measurable N _))
  have hMP := complex_pivot_outside_readout_measurePreserving laws rows cols
  have hEq := congrArg ENNReal.toReal (hMP.measure_preimage hE.nullMeasurableSet)
  have hSet : readout ⁻¹' E = {x | (N : ℝ) * (1 + Real.log (1 + B)) / 2 < rectangularGraphLogVolume (Z x)} := by
    ext x
    change (N : ℝ) * (1 + Real.log (1 + B)) / 2 < graphLogVolume (H (readout x)) ↔
      (N : ℝ) * (1 + Real.log (1 + B)) / 2 < rectangularGraphLogVolume (Z x)
    rw [show H (readout x) = (Z x).submatrix rows cols from (masked_complex_noise_eq_pivot_exposure rows cols θ x).symm,
      graph_log_volume_reindex_equivs, rectangularGraphLogVolume_square_eq]
  have hEqReal : (Measure.pi (fun i => Measure.pi (fun j => (laws i j).law))).real (readout ⁻¹' E) =
      (complexPivotOutsideLaw laws rows cols).real E := hEq
  change (complexPivotOutsideLaw laws rows cols).real E ≤ _
  rw [← hEqReal, hSet]
  exact complex_noise_graph_volume_exponential_tail laws (complexPivotTouchingWeights rows cols θ)
    hB (complex_pivot_touching_weights_row_budget hN rows cols θ hB hθ)

theorem complex_pivot_exposure_combined_tail {N r s : ℕ} (hN : 0 < N)
    (laws : Fin N → Fin N → CenteredUnitLaw) (rows cols : (Fin r ⊕ Fin s) ≃ Fin N)
    (θ : Fin N → Fin N → ℂ) {B : ℝ} (hB : 0 ≤ B) (hθ : ∀ i j, ‖θ i j‖ ^ 2 ≤ B) :
    (complexPivotOutsideLaw laws rows cols).real
      {outside | (N : ℝ) ^ 2 < ‖complexPivotExposedNoise N (fun i j => θ (rows i) (cols j)) outside‖ ∨
        (N : ℝ) * (1 + Real.log (1 + B)) / 2 <
          graphLogVolume (complexPivotExposedNoise N (fun i j => θ (rows i) (cols j)) outside)} ≤
      B / (N : ℝ) ^ 3 + Real.exp (-(N : ℝ)) := by
  apply (measureReal_union_le _ _).trans
  exact add_le_add (complex_pivot_exposure_norm_tail hN laws rows cols θ hB hθ)
    (complex_pivot_exposure_graph_tail hN laws rows cols θ hB hθ)

end PeriodicBands
