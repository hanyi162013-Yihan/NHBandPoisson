module

public import PeriodicBands.ConditionalLargeNormalRow
public import PeriodicBands.FullArrayChronologicalRow

/-! # An actual chronological scalar test on a good past event -/

@[expose] public section
noncomputable section
open MeasureTheory ContinuousLinearMap
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4000000

theorem WeightedComplexPatternConcentration.chronological_scalar_row_probability
    {F : Type*} {laws : F → RealEntryLaw} {ell c C : ℝ}
    (hSmall : WeightedComplexPatternConcentration laws ell c C) (hC : 0 ≤ C)
    {w k : ℕ} (hw : 0 < w) (hk : 0 < k) {β : ℝ} (hβ : 0 < β)
    (tags : ℕ → Fin w → F) (θ : ℕ → Fin w → ℝ) (hθ : ∀ n j, ell ≤ θ n j)
    (D : ℕ → Fin w → ℂ) (n : ℕ)
    (Good : Set (Fin n → (Fin w → ℝ))) (hGood : MeasurableSet Good)
    (hNormal : ∀ x ∈ Good, LargeCoordinateNormal
      (1 - chronologicalProjection (fun m => physicalOriginalRow (w : ℝ) (θ m) (D m)) n x) β k) :
    (Measure.pi (fun i : Fin (n + 1) => Measure.pi (fun j => (laws (tags i.val j)).law))).real
      {x | finitePrefix x ∈ Good ∧
        ‖chronologicalRowResidual (fun m => physicalOriginalRow (w : ℝ) (θ m) (D m)) n x‖ <
          c * β / Real.sqrt w} ≤ C / Real.sqrt k := by
  let μ := fun m => Measure.pi (fun j => (laws (tags m j)).law)
  let row := fun m => physicalOriginalRow (w : ℝ) (θ m) (D m)
  let R := fun x : Fin n → (Fin w → ℝ) => 1 - chronologicalProjection row n x
  have hRow : ∀ m, Measurable (row m) := fun m => (physicalOriginalRow_continuous _ (θ m) (D m)).measurable
  have hRMeas : Measurable R := measurable_const.sub (chronologicalProjection_measurable row hRow n)
  let E : Set ((Fin n → (Fin w → ℝ)) × (Fin w → ℝ)) :=
    {z | z.1 ∈ Good ∧ ‖R z.1 (row n z.2)‖ < c * β / Real.sqrt w}
  have hE : MeasurableSet E := (measurable_fst hGood).inter
    (physical_projection_trial_measurableSet _ (θ n) (D n) R hRMeas _)
  have hBound := hSmall.good_projection_scalar_probability hC (Measure.pi (fun i : Fin n => μ i.val))
    hk (by exact_mod_cast hw : (0 : ℝ) < w) hβ (tags n) (θ n) (hθ n) (D n) R hRMeas Good hGood
    (fun x hx => ⟨(chronologicalProjection_is_projection row n x).one_sub, hNormal x hx⟩)
  have hMP := prefixLastPair_measurePreserving μ n
  have hEq := congrArg ENNReal.toReal (hMP.measure_preimage hE.nullMeasurableSet)
  change (Measure.pi (fun i : Fin (n + 1) => μ i.val)).real (prefixLastPair ⁻¹' E) ≤ _
  rw [show (Measure.pi (fun i : Fin (n + 1) => μ i.val)).real (prefixLastPair ⁻¹' E) =
    ((Measure.pi (fun i : Fin n => μ i.val)).prod (μ n)).real E from hEq]
  exact hBound

theorem WeightedComplexPatternConcentration.full_array_scalar_row_probability
    {F : Type*} {laws : F → RealEntryLaw} {ell c C : ℝ}
    (hSmall : WeightedComplexPatternConcentration laws ell c C) (hC : 0 ≤ C)
    {w k : ℕ} (hw : 0 < w) (hk : 0 < k) {β : ℝ} (hβ : 0 < β)
    (tags : ℕ → Fin w → F) (θ : ℕ → Fin w → ℝ) (hθ : ∀ n j, ell ≤ θ n j)
    (D : ℕ → Fin w → ℂ) {n N : ℕ} (hn : n + 1 ≤ N)
    (Good : Set (Fin n → (Fin w → ℝ))) (hGood : MeasurableSet Good)
    (hNormal : ∀ x ∈ Good, LargeCoordinateNormal
      (1 - chronologicalProjection (fun m => physicalOriginalRow (w : ℝ) (θ m) (D m)) n x) β k) :
    (Measure.pi (fun i : Fin N => Measure.pi (fun j => (laws (tags i.val j)).law))).real
      {x | finitePrefix (finiteHistoryPrefix hn x) ∈ Good ∧
        ‖chronologicalRowResidual (fun m => physicalOriginalRow (w : ℝ) (θ m) (D m)) n
          (finiteHistoryPrefix hn x)‖ < c * β / Real.sqrt w} ≤ C / Real.sqrt k := by
  let μ := fun m => Measure.pi (fun j => (laws (tags m j)).law)
  let row := fun m => physicalOriginalRow (w : ℝ) (θ m) (D m)
  let E : Set (Fin (n + 1) → (Fin w → ℝ)) :=
    {x | finitePrefix x ∈ Good ∧ ‖chronologicalRowResidual row n x‖ < c * β / Real.sqrt w}
  have hResidual := chronologicalRowResidual_measurable row
    (fun m => (physicalOriginalRow_continuous _ (θ m) (D m)).measurable) n
  have hE : MeasurableSet E := ((finitePrefix_measurable n) hGood).inter
    (measurableSet_lt hResidual.norm measurable_const)
  have hMP := finiteHistoryPrefix_measurePreserving μ hn
  have hEq := congrArg ENNReal.toReal (hMP.measure_preimage hE.nullMeasurableSet)
  change (Measure.pi (fun i : Fin N => μ i.val)).real (finiteHistoryPrefix hn ⁻¹' E) ≤ _
  rw [show (Measure.pi (fun i : Fin N => μ i.val)).real (finiteHistoryPrefix hn ⁻¹' E) =
    (Measure.pi (fun i : Fin (n + 1) => μ i.val)).real E from hEq]
  exact hSmall.chronological_scalar_row_probability hC hw hk hβ tags θ hθ D n Good hGood hNormal

end PeriodicBands
