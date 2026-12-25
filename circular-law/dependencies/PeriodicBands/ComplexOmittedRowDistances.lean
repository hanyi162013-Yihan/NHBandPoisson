module

public import PeriodicBands.ComplexConditionalProjection
public import PeriodicBands.OriginalOmittedRowProbability
public import PeriodicBands.OmittedRowProjection

/-! # Actual complex omitted-row distances at an independent physical variance scale -/

@[expose] public section
noncomputable section
open MeasureTheory EllipticLaw.Section4 ContinuousLinearMap
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4000000

theorem ComplexWeightedOrthogonalRowBound.omitted_row_probability_at_scale
    {F : Type*} {laws : F → CenteredUnitLaw} {ell L a : ℝ}
    (hSmall : ComplexWeightedOrthogonalRowBound laws ell L a) {n k : ℕ} {s : ℝ} (hs : 0 < s)
    (tags : Fin (k + 1) → Fin n → F) (θ : Fin (k + 1) → Fin n → ℂ)
    (hθ : ∀ i j, ‖θ i j‖ ∈ Set.Icc ell L) (D : Matrix (Fin (k + 1)) (Fin n) ℂ) (i : Fin (k + 1)) :
    (Measure.pi (fun i : Fin (k + 1) => Measure.pi (fun j => (laws (tags i j)).law))).real
      {x | ‖greedyProjectionResidual
        (fullOmittedRowProjection (fun i => complexPhysicalRow s (θ i) (D i)) i x)
        (complexPhysicalRow s (θ i) (D i) (x i))‖ <
          a * Real.sqrt (((n - k : ℕ) : ℝ) / s)} ≤ 3 * Real.exp (-a * (n - k : ℕ)) := by
  let row := fun i => complexPhysicalRow s (θ i) (D i)
  let μ := fun i : Fin (k + 1) => Measure.pi (fun j => (laws (tags i j)).law)
  let ν := Measure.pi (fun j => μ (i.succAbove j))
  let R := fun y : Fin k → Fin n → ℂ => 1 - omittedRowProjection row i y
  have hRow : ∀ j, Measurable (row j) := fun j => (complex_physical_row_continuous _ _ _).measurable
  have hR : Measurable R := measurable_const.sub (omittedRowProjection_measurable row hRow i)
  let E : Set ((Fin k → Fin n → ℂ) × (Fin n → ℂ)) :=
    {z | ‖R z.1 (complexPhysicalRow s (θ i) (D i) z.2)‖ < a * Real.sqrt (((n - k : ℕ) : ℝ) / s)}
  have hE : MeasurableSet E := complex_physical_projection_trial_measurableSet _ _ _ R hR _
  have hMP := omittedRowPair_measurePreserving μ i
  have hEq := congrArg ENNReal.toReal (hMP.measure_preimage hE.nullMeasurableSet)
  have hEvent : {x : Fin (k + 1) → Fin n → ℂ | ‖greedyProjectionResidual (fullOmittedRowProjection row i x)
      (row i (x i))‖ < a * Real.sqrt (((n - k : ℕ) : ℝ) / s)} = omittedRowPair i ⁻¹' E := by
    ext x
    rfl
  rw [hEvent, show (Measure.pi μ).real (omittedRowPair i ⁻¹' E) = (ν.prod (μ i)).real E from hEq]
  exact hSmall.independent_outside_projection ν hs n (tags i) (θ i) (hθ i) (D i)
    R hR (ae_of_all _ (fun y => (omittedRowProjection_is_projection row i y).one_sub)) (n - k)
    (ae_of_all _ (fun y => omittedRowProjection_complement_finrank row i y))

def BadComplexScaledRowDistances {n k : ℕ} (s a : ℝ) (θ : Fin (k + 1) → Fin n → ℂ)
    (D : Matrix (Fin (k + 1)) (Fin n) ℂ) : Set (Fin (k + 1) → Fin n → ℂ) :=
  {x | ∃ i : Fin (k + 1), ‖greedyProjectionResidual
    (fullOmittedRowProjection (fun i => complexPhysicalRow s (θ i) (D i)) i x)
    (complexPhysicalRow s (θ i) (D i) (x i))‖ < a * Real.sqrt (((n - k : ℕ) : ℝ) / s)}

theorem badComplexScaledRowDistances_measurableSet {n k : ℕ} (s a : ℝ) (θ : Fin (k + 1) → Fin n → ℂ)
    (D : Matrix (Fin (k + 1)) (Fin n) ℂ) : MeasurableSet (BadComplexScaledRowDistances s a θ D) := by
  classical
  let row := fun i => complexPhysicalRow s (θ i) (D i)
  have hRow : ∀ i, Measurable (row i) := fun i => (complex_physical_row_continuous _ _ _).measurable
  unfold BadComplexScaledRowDistances
  simp only [Set.ofPred_exists]
  apply MeasurableSet.iUnion
  intro i
  have hPair : Measurable (fun x : Fin (k + 1) → Fin n → ℂ =>
      (fullOmittedRowProjection row i x, row i (x i))) :=
    (fullOmittedRowProjection_measurable row hRow i).prodMk ((hRow i).comp (measurable_pi_apply i))
  exact measurableSet_lt (((greedyProjectionResidual_continuous n).measurable.comp hPair).norm) measurable_const

theorem ComplexWeightedOrthogonalRowBound.scaled_row_failure_probability
    {F : Type*} {laws : F → CenteredUnitLaw} {ell L a : ℝ}
    (hSmall : ComplexWeightedOrthogonalRowBound laws ell L a) {n k : ℕ} {s : ℝ} (hs : 0 < s)
    (tags : Fin (k + 1) → Fin n → F) (θ : Fin (k + 1) → Fin n → ℂ)
    (hθ : ∀ i j, ‖θ i j‖ ∈ Set.Icc ell L) (D : Matrix (Fin (k + 1)) (Fin n) ℂ) :
    (Measure.pi (fun i : Fin (k + 1) => Measure.pi (fun j => (laws (tags i j)).law))).real
      (BadComplexScaledRowDistances s a θ D) ≤ (k + 1 : ℕ) * (3 * Real.exp (-a * (n - k : ℕ))) := by
  classical
  let E := fun i : Fin (k + 1) => {x : Fin (k + 1) → Fin n → ℂ | ‖greedyProjectionResidual
    (fullOmittedRowProjection (fun i => complexPhysicalRow s (θ i) (D i)) i x)
    (complexPhysicalRow s (θ i) (D i) (x i))‖ < a * Real.sqrt (((n - k : ℕ) : ℝ) / s)}
  change (Measure.pi _).real {x | ∃ i, x ∈ E i} ≤ _
  simp only [Set.ofPred_exists]
  apply (measureReal_iUnion_fintype_le E).trans
  have hSum := Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => hSmall.omitted_row_probability_at_scale hs tags θ hθ D i)
  simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using hSum

end PeriodicBands
