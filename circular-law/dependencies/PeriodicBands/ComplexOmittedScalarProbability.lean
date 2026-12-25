module

public import PeriodicBands.ComplexOmittedSparseNormal
public import PeriodicBands.ComplexProjectedScalarSmallBall
public import PeriodicBands.ComplexConditionalProjection
public import PeriodicBands.ProductEventFailureBudget
public import PeriodicBands.OriginalOmittedRowProbability

/-! # The final complex scalar distance test after all other rows are revealed -/

@[expose] public section
noncomputable section
open MeasureTheory EllipticLaw.Section4 ContinuousLinearMap
open scoped Matrix.Norms.L2Operator
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4000000

theorem ComplexWeightedScalarConcentration.omitted_row_scalar_probability
    {F : Type*} {laws : F → CenteredUnitLaw} {ell c C : ℝ}
    (hSmall : ComplexWeightedScalarConcentration laws ell c C) (hC : 0 ≤ C)
    {n w k : ℕ} (hn : n < w) (hk : 0 < k) {s γ M : ℝ}
    (hs : 0 < s) (hγ : 0 < γ) (hM : 0 ≤ M)
    (tags : Fin (n + 1) → Fin w → F) (θ : Fin (n + 1) → Fin w → ℂ)
    (hθ : ∀ i j, ell ≤ ‖θ i j‖) (D : Matrix (Fin (n + 1)) (Fin w) ℂ) (i : Fin (n + 1))
    (Good : Set (Fin n → Fin w → ℂ)) (hGood : MeasurableSet Good)
    (hSparse : ∀ y ∈ Good, SparseImageLowerBound
      ((omittedComplexPhysicalMatrix s θ D i y).toEuclideanLin.toContinuousLinearMap) k γ)
    (hNorm : ∀ y ∈ Good, ‖omittedComplexPhysicalMatrix s θ D i y‖ ≤ M) :
    (Measure.pi (fun i : Fin (n + 1) => Measure.pi (fun j => (laws (tags i j)).law))).real
      {x | ‖greedyProjectionResidual
        (fullOmittedRowProjection (fun j => complexPhysicalRow s (θ j) (D j)) i x)
        (complexPhysicalRow s (θ i) (D i) (x i))‖ <
          c * sparseNormalScale w γ M / Real.sqrt s} ≤
      (Measure.pi (fun j : Fin n => Measure.pi (fun l => (laws (tags (i.succAbove j) l)).law))).real Goodᶜ +
        C / Real.sqrt k := by
  have hw : 0 < w := by omega
  let row := fun j => complexPhysicalRow s (θ j) (D j)
  let μ := fun j : Fin (n + 1) => Measure.pi (fun l => (laws (tags j l)).law)
  let ν := Measure.pi (fun j : Fin n => μ (i.succAbove j))
  let R := fun y : Fin n → Fin w → ℂ => 1 - omittedRowProjection row i y
  have hRow : ∀ j, Measurable (row j) := fun j => (complex_physical_row_continuous _ _ _).measurable
  have hR : Measurable R := measurable_const.sub (omittedRowProjection_measurable row hRow i)
  let E : Set ((Fin n → Fin w → ℂ) × (Fin w → ℂ)) :=
    {z | ‖R z.1 (complexPhysicalRow s (θ i) (D i) z.2)‖ < c * sparseNormalScale w γ M / Real.sqrt s}
  have hE : MeasurableSet E := complex_physical_projection_trial_measurableSet s (θ i) (D i) R hR _
  have hMP := omittedRowPair_measurePreserving μ i
  have hEq := congrArg ENNReal.toReal (hMP.measure_preimage hE.nullMeasurableSet)
  have hEvent : {x : Fin (n + 1) → Fin w → ℂ | ‖greedyProjectionResidual
      (fullOmittedRowProjection row i x) (row i (x i))‖ < c * sparseNormalScale w γ M / Real.sqrt s} =
      omittedRowPair i ⁻¹' E := rfl
  rw [hEvent, show (Measure.pi μ).real (omittedRowPair i ⁻¹' E) = (ν.prod (μ i)).real E from hEq]
  apply product_event_real_le_bad_plus_bound ν (μ i) hE hGood.compl (by positivity)
  intro y hy
  have hyGood : y ∈ Good := by simpa only [Set.mem_compl_iff, not_not] using hy
  have hNormal := omitted_complex_physical_sparse_large_normal hn s θ D i y hγ hM
    (hSparse y hyGood) (hNorm y hyGood)
  exact hSmall.projected_row_with_large_normal_count hC hk hs (sparseNormalScale_pos hw hγ hM)
    (tags i) (θ i) (hθ i) (D i) (R y) (omittedRowProjection_is_projection row i y).one_sub hNormal

end PeriodicBands
