module

public import PeriodicBands.ScalarWordRetainedMinor
public import PeriodicBands.ScalarGaussianGlobalRecurrence
public import PeriodicBands.ScalarWordMinorContinuous
public import EllipticLaw.Appendix.IndependentCoordinateMaps

/-! # Exact moment transfer from every literal Gaussian physical-word coefficient to its independent retained affine square -/

@[expose] public section
noncomputable section
open Matrix MeasureTheory ProbabilityTheory EllipticLaw EllipticLaw.Section4 Set.powersetCard
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3500000

theorem scalar_word_minor_gaussian_moment_integral {w n m r : ℕ}
    (hLength : 2 * w ≤ n) (hSize : m + r = 2 * w)
    (θ : Fin n → Fin (2 * w + 1) → ℝ) (z : ℂ)
    (e : Fin (2 * w) ≃ (Fin m ⊕ Fin r))
    (I : Set.powersetCard (Fin (2 * w)) m) (J : Set.powersetCard (Fin (2 * w)) r) (k : ℕ) :
    let columns := ofFinEmbEquiv.symm (recurrenceRetainedColumns hLength hSize I J)
    let shift := matchingGaussianShift scalarGaussianCenterColumn columns z
    let noise := (scalarRecurrenceNoiseCoefficient θ).submatrix id columns
    (∫ x, ‖scalarWordMinorPolynomial (originalRectangularNoise θ x) z e I J‖ ^ k
      ∂Measure.pi (fun _ : Fin n => Measure.pi (fun _ : Fin (2 * w + 1) => gaussianReal 0 1))) =
    (∫ x, ‖independentPhaseValue (determinantPhases (Fin n)) (singleShiftAffineFamily shift noise) x‖ ^ k
      ∂Measure.pi (fun _ : Fin n => Measure.pi (fun _ : Fin n => standardGaussianRealEntryLaw.complexLaw))) := by
  let columns := ofFinEmbEquiv.symm (recurrenceRetainedColumns hLength hSize I J)
  let shift := matchingGaussianShift scalarGaussianCenterColumn columns z
  let noise := (scalarRecurrenceNoiseCoefficient θ).submatrix id columns
  let P := independentPhaseValue (determinantPhases (Fin n)) (singleShiftAffineFamily shift noise)
  let Q := fun x => scalarWordMinorPolynomial (originalRectangularNoise θ x) z e I J
  have hP : Continuous P := gaussian_affine_phase_continuous _ _ _
  have hQ : Continuous Q := scalar_word_minor_polynomial_continuous θ z e I J
  have hLift : Continuous (gaussianRealComplexArray (ι := Fin n)) := by
    unfold gaussianRealComplexArray
    fun_prop
  have hReal : Continuous (fun x => P (gaussianRealComplexArray x)) := hP.comp hLift
  have hPhysical := integral_comp_measurePreserving (scalar_gaussian_physical_readout_measurePreserving w n)
    (hQ.norm.pow k).measurable.aestronglyMeasurable
  have hSelected := integral_comp_measurePreserving
    (scalar_gaussian_retained_readout_measurePreserving columns columns.injective)
    ((hReal.norm.pow k).measurable.aestronglyMeasurable)
  have hGlobal (x : Fin n → Fin (n + 2 * w) → ℝ) :
      ‖Q (scalarGaussianPhysicalReadout x)‖ = ‖P (gaussianRealComplexArray (fun i j => x i (columns j)))‖ := by
    change ‖scalarWordMinorPolynomial _ z e I J‖ = _
    rw [scalar_word_minor_retained_determinant_norm hLength hSize,
      scalar_gaussian_global_retained_phase θ z x columns]
  calc
    _ = ∫ x, ‖Q (scalarGaussianPhysicalReadout x)‖ ^ k
        ∂Measure.pi (fun _ : Fin n => Measure.pi (fun _ : Fin (n + 2 * w) => gaussianReal 0 1)) := hPhysical.symm
    _ = ∫ x, ‖P (gaussianRealComplexArray (fun i j => x i (columns j)))‖ ^ k
        ∂Measure.pi (fun _ : Fin n => Measure.pi (fun _ : Fin (n + 2 * w) => gaussianReal 0 1)) :=
      integral_congr_ae (Filter.Eventually.of_forall (fun x => congrArg (fun t : ℝ => t ^ k) (hGlobal x)))
    _ = ∫ x, ‖P (gaussianRealComplexArray x)‖ ^ k
        ∂Measure.pi (fun _ : Fin n => Measure.pi (fun _ : Fin n => gaussianReal 0 1)) := hSelected
    _ = _ := gaussian_affine_real_moment_integral _ _ _ k

end PeriodicBands
