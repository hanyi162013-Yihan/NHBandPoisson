module

public import NHBandPoisson.BulkJointNearestPairShrinkingGap
public import NHBandPoisson.ConditionedObservationNestedEvent

/-! The same shrinking displacement works for either single-view
conditioning event and for the simultaneous change event. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped Topology symmDiff

set_option synthInstance.maxSize 1024

namespace NHBandPoisson

def bandJointNearestPairGapOnViewChange {W L : ℕ} (s : ℝ) (z : ℂ) (r : ℝ) (view : Bool) :
    ProbabilityMeasure (NearestGapCoordinates × NearestGapCoordinates) :=
  let h := PlanarPoissonSample.measurable_nearestPairGapCoordinates r
  conditionedObservationLaw (matrixLaw W L)
    ((h.comp (measurable_bandNearestPairAtUnfoldedSeparation s z r false)).prodMk
      (h.comp (measurable_bandNearestPairAtUnfoldedSeparation s z r true)))
    (bandDistinctNearestPairEvent s z r view)

private def nearestGapView (view : Bool) (p : NearestGapCoordinates × NearestGapCoordinates) :=
  if view then p.2 else p.1

private theorem continuous_nearestGapView (view : Bool) : Continuous (nearestGapView view) := by
  cases view
  · exact continuous_fst
  · exact continuous_snd

private theorem map_diagonalNearestGapProbability_view (ν : ProbabilityMeasure NearestGapCoordinates) (view : Bool) :
    (diagonalNearestGapProbability ν).map (nearestGapView view) = ν := by
  have hDiag : Measurable (fun p : NearestGapCoordinates ↦ (p, p)) :=
    measurable_id.prodMk measurable_id
  apply ProbabilityMeasure.toMeasure_injective
  rw [ProbabilityMeasure.toMeasure_map, diagonalNearestGapProbability, ProbabilityMeasure.toMeasure_map,
    Measure.map_map (continuous_nearestGapView view).measurable hDiag]
  cases view <;> exact Measure.map_id

private theorem map_bandJointNearestPairGapOnViewChange {W L : ℕ} (s : ℝ) (z : ℂ) (r : ℝ) (view : Bool)
    (h : 0 < (matrixLaw W L).real (bandDistinctNearestPairEvent s z r view)) :
    (bandJointNearestPairGapOnViewChange (W := W) (L := L) s z r view).map (nearestGapView view) =
      bandConditionalNearestPairGapProbability (W := W) (L := L) s z r view := by
  let E := bandDistinctNearestPairEvent (W := W) (L := L) s z r view
  let μ := matrixLaw W L
  let H := PlanarPoissonSample.nearestPairGapCoordinates r
  let F v := H ∘ bandNearestPairAtUnfoldedSeparation (W := W) (L := L) s z r v
  have hF v : Measurable (F v) := (PlanarPoissonSample.measurable_nearestPairGapCoordinates r).comp
    (measurable_bandNearestPairAtUnfoldedSeparation s z r v)
  have hNE : μ E ≠ 0 := fun hz ↦ h.ne' (by simpa [measureReal_def, μ, E] using congrArg ENNReal.toReal hz)
  apply ProbabilityMeasure.toMeasure_injective
  change Measure.map (nearestGapView view)
    (conditionedObservationLaw μ ((hF false).prodMk (hF true)) E : Measure _) =
    (conditionedObservationLaw μ (hF view) E : Measure _)
  rw [conditionedObservationLaw_toMeasure_of_ne_zero μ _ hNE,
    conditionedObservationLaw_toMeasure_of_ne_zero μ _ hNE,
    Measure.map_map (continuous_nearestGapView view).measurable ((hF false).prodMk (hF true))]
  cases view <;> rfl

set_option maxHeartbeats 19500000 in
theorem exists_bandNearestPairShrinkingGap_allConditionings
    (hCoupling : BulkMovingClusteredRingOpenRankCoincidenceCoupling.{0})
    {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1)
    (W L : ℕ → ℕ) (hW : ∀ n, 1 ≤ W n) (hL : ∀ n, 4 ≤ L n)
    (hN : Tendsto (fun n ↦ W n*L n) atTop atTop)
    (hScale : Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n*L n)) atTop (𝓝 0))
    (z : ℕ → ℂ) (hz : ∀ n, z n ∈ bulk δ) :
    let s n := Real.sqrt (((W n*L n : ℕ) : ℝ)*bulkMeanDensityLimit (W n) (z n))
    let Q : ProbabilityMeasure NearestGapCoordinates := ⟨PlanarPoissonSample.nearestPairGapLimitLaw, inferInstance⟩
    ∃ r : ℕ → ℝ, (∀ n, 0 < r n) ∧ Tendsto r atTop (𝓝 0) ∧
      (∀ᶠ n in atTop, 0 < (matrixLaw (W n) (L n)).real (bandBothDistinctNearestPairEvent (s n) (z n) (r n))) ∧
      Tendsto (fun n ↦ (matrixLaw (W n) (L n)).real
        (bandBothDistinctNearestPairEvent (s n) (z n) (r n)) / r n) atTop (𝓝 (4/Real.pi)) ∧
      Tendsto (fun n ↦ (matrixLaw (W n) (L n)).real
        (bandDifferentNearestPairEvents (s n) (z n) (r n)) / r n) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ bandJointConditionalNearestPairGapProbability (W := W n) (L := L n) (s n) (z n) (r n))
        atTop (𝓝 (diagonalNearestGapProbability Q)) ∧ ∀ view : Bool,
      (∀ᶠ n in atTop, 0 < (matrixLaw (W n) (L n)).real (bandDistinctNearestPairEvent (s n) (z n) (r n) view)) ∧
      Tendsto (fun n ↦ (matrixLaw (W n) (L n)).real
        (bandDistinctNearestPairEvent (s n) (z n) (r n) view) / r n) atTop (𝓝 (4/Real.pi)) ∧
      Tendsto (fun n ↦ bandJointNearestPairGapOnViewChange (W := W n) (L := L n) (s n) (z n) (r n) view)
        atTop (𝓝 (diagonalNearestGapProbability Q)) ∧
      Tendsto (fun n ↦ bandConditionalNearestPairGapProbability (W := W n) (L := L n) (s n) (z n) (r n) view)
        atTop (𝓝 Q) := by
  intro s Q
  obtain ⟨r, hr, hr₀, hPos, hBoth, hOther, hJoint⟩ :=
    exists_bandJointNearestPairShrinkingGap hCoupling hδ hδ' W L hW hL hN hScale z hz
  refine ⟨r, hr, hr₀, hPos, hBoth, hOther, hJoint, ?_⟩
  let μ n := matrixLaw (W n) (L n)
  let E n view := bandDistinctNearestPairEvent (W := W n) (L := L n) (s n) (z n) (r n) view
  let D n := bandBothDistinctNearestPairEvent (W := W n) (L := L n) (s n) (z n) (r n)
  let B n := bandDifferentNearestPairEvents (W := W n) (L := L n) (s n) (z n) (r n)
  have hE n view : MeasurableSet (E n view) := measurableSet_bandDistinctNearestPairEvent _ _ _ _
  have hD n : MeasurableSet (D n) := (hE n false).inter (hE n true)
  intro view
  have hDE n : D n ⊆ E n view := by
    cases view
    · exact inter_subset_left
    · exact inter_subset_right
  have hSide n : E n view \ D n ⊆ B n := by
    intro A h
    cases view
    · exact Or.inl ⟨h.1, fun h' ↦ h.2 ⟨h.1, h'⟩⟩
    · exact Or.inr ⟨h.1, fun h' ↦ h.2 ⟨h', h.1⟩⟩
  have hPosE : ∀ᶠ n in atTop, 0 < (μ n).real (E n view) :=
    hPos.mono fun n hn ↦ hn.trans_le (measureReal_mono (hDE n))
  have hSideRate : Tendsto (fun n ↦ (μ n).real (E n view \ D n) / r n) atTop (𝓝 0) :=
    squeeze_zero (fun n ↦ div_nonneg measureReal_nonneg (hr n).le)
      (fun n ↦ div_le_div_of_nonneg_right (measureReal_mono (hSide n)) (hr n).le) hOther
  have hRate : Tendsto (fun n ↦ (μ n).real (E n view) / r n) atTop (𝓝 (4/Real.pi)) := by
    have h := hBoth.add hSideRate
    rw [add_zero] at h
    apply h.congr
    intro n
    change (μ n).real (D n) / r n + (μ n).real (E n view \ D n) / r n = (μ n).real (E n view) / r n
    rw [measureReal_sdiff (hDE n) (hD n), ← add_div]
    ring
  have hRel : Tendsto (fun n ↦ (μ n).real (E n view \ D n) / (μ n).real (E n view)) atTop (𝓝 0) := by
    have h := hSideRate.div hRate (show 4/Real.pi ≠ 0 by positivity)
    rw [zero_div] at h
    apply h.congr
    intro n
    exact div_div_div_cancel_right₀ (hr n).ne' _ _
  let hF n v := (PlanarPoissonSample.measurable_nearestPairGapCoordinates (r n)).comp
    (measurable_bandNearestPairAtUnfoldedSeparation (W := W n) (L := L n) (s n) (z n) (r n) v)
  have hJointView : Tendsto (fun n ↦ bandJointNearestPairGapOnViewChange (W := W n) (L := L n)
      (s n) (z n) (r n) view) atTop (𝓝 (diagonalNearestGapProbability Q)) :=
    tendsto_conditionedObservationLaw_of_nested_event_relative_mass μ
      (fun n ↦ (hF n false).prodMk (hF n true)) hD (fun n ↦ hE n view) hDE hPos hRel hJoint
  refine ⟨hPosE, hRate, hJointView, ?_⟩
  have hMap : Continuous (fun ν : ProbabilityMeasure (NearestGapCoordinates × NearestGapCoordinates) ↦
      ν.map (nearestGapView view)) := ProbabilityMeasure.continuous_map (continuous_nearestGapView view)
  have h := hMap.continuousAt.tendsto.comp hJointView
  change Tendsto (fun n ↦ (bandJointNearestPairGapOnViewChange (W := W n) (L := L n)
    (s n) (z n) (r n) view).map (nearestGapView view)) atTop
    (𝓝 ((diagonalNearestGapProbability Q).map (nearestGapView view))) at h
  rw [map_diagonalNearestGapProbability_view] at h
  apply h.congr'
  filter_upwards [hPosE] with n hn
  exact map_bandJointNearestPairGapOnViewChange _ _ _ view hn

end NHBandPoisson
