module

public import NHBandPoisson.BulkJointNearestPairGapAtSeparation
public import NHBandPoisson.FullSequenceLabelCoupling
public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric

/-! Along a common shrinking displacement, almost every nearest
change at the scale of its probability occurs in both matrix views. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Metric Set TopologicalSpace
open scoped Topology

set_option synthInstance.maxSize 1024

namespace NHBandPoisson

set_option maxHeartbeats 19500000 in
theorem exists_bandJointNearestPairShrinkingGap_with
    (hCoupling : BulkMovingClusteredRingOpenRankCoincidenceCoupling.{0})
    {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1)
    (W L : ℕ → ℕ) (hW : ∀ n, 1 ≤ W n) (hL : ∀ n, 4 ≤ L n)
    (hN : Tendsto (fun n ↦ W n*L n) atTop atTop)
    (hScale : Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n*L n)) atTop (𝓝 0))
    (z : ℕ → ℂ) (hz : ∀ n, z n ∈ bulk δ)
    (V : ℝ → ℕ → Prop) (hV : ∀ r, 0 < r → r ≤ 1 → ∀ᶠ n in atTop, V r n) :
    let s n := Real.sqrt (((W n*L n : ℕ) : ℝ)*bulkMeanDensityLimit (W n) (z n))
    ∃ r : ℕ → ℝ, (∀ n, 0 < r n) ∧ Tendsto r atTop (𝓝 0) ∧
      (∀ᶠ n in atTop, 0 < (matrixLaw (W n) (L n)).real (bandBothDistinctNearestPairEvent (s n) (z n) (r n))) ∧
      Tendsto (fun n ↦ (matrixLaw (W n) (L n)).real
        (bandBothDistinctNearestPairEvent (s n) (z n) (r n)) / r n) atTop (𝓝 (4/Real.pi)) ∧
      Tendsto (fun n ↦ (matrixLaw (W n) (L n)).real
        (bandDifferentNearestPairEvents (s n) (z n) (r n)) / r n) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ bandJointConditionalNearestPairGapProbability (W := W n) (L := L n) (s n) (z n) (r n))
        atTop (𝓝 (diagonalNearestGapProbability ⟨PlanarPoissonSample.nearestPairGapLimitLaw, inferInstance⟩)) ∧
      (∀ᶠ n in atTop, V (r n) n) := by
  intro s
  let X := ProbabilityMeasure (NearestGapCoordinates × NearestGapCoordinates)
  let : PseudoMetricSpace X := pseudoMetrizableSpacePseudoMetric X
  let a (j : ℕ) : ℝ := 1/((j : ℝ)+1)
  have ha (j : ℕ) : 0 < a j := by unfold a; positivity
  have ha₀ : Tendsto a atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have haRight : Tendsto a atTop (𝓝[>] (0 : ℝ)) := tendsto_nhdsWithin_iff.mpr ⟨ha₀, Eventually.of_forall ha⟩
  let F (j n : ℕ) :=
    bandJointConditionalNearestPairGapProbability (W := W n) (L := L n) (s n) (z n) (a j)
  let M (j n : ℕ) := (matrixLaw (W n) (L n)).real (bandBothDistinctNearestPairEvent (s n) (z n) (a j))
  let B (j n : ℕ) := (matrixLaw (W n) (L n)).real (bandDifferentNearestPairEvents (s n) (z n) (a j))
  let G (j : ℕ) := diagonalNearestGapProbability (PlanarPoissonSample.conditionalNearestPairGapProbability (a j))
  let q (j : ℕ) := PlanarPoissonSample.nearestAtomDistanceDisagreement (a j) / a j
  let T (j n : ℕ) : Prop :=
    0 < M j n ∧ dist (q j) (M j n / a j) < a j ∧ dist (0 : ℝ) (B j n / a j) < a j ∧
      dist (G j) (F j n) < a j
  have hT (j : ℕ) : ∀ᶠ n in atTop, T j n := by
    have h := tendsto_bandJointConditionalNearestPairGapProbability hCoupling hδ hδ' W L hW hL hN hScale z hz (ha j)
    have hF : Tendsto (fun n ↦ F j n) atTop (𝓝 (G j)) := h.2.2.2
    have hM : Tendsto (fun n ↦ M j n / a j) atTop (𝓝 (q j)) := h.1.div_const _
    have hB : Tendsto (fun n ↦ B j n / a j) atTop (𝓝 0) := by
      simpa only [zero_div] using h.2.1.div_const (a j)
    have hPos : ∀ᶠ n in atTop, 0 < M j n := h.2.2.1
    filter_upwards [hPos, Metric.tendsto_nhds.mp hM (a j) (ha j),
      Metric.tendsto_nhds.mp hB (a j) (ha j), Metric.tendsto_nhds.mp hF (a j) (ha j)]
      with n hn hMass hDiff hLaw
    exact ⟨hn, by simpa only [dist_comm] using hMass,
      by simpa only [dist_comm] using hDiff, by simpa only [dist_comm] using hLaw⟩
  have haLe (j : ℕ) : a j ≤ 1 := (div_le_one (by positivity : 0 < (j : ℝ)+1)).mpr
    (by linarith [Nat.cast_nonneg (α := ℝ) j])
  obtain ⟨k, hk, hTogether⟩ := exists_tendsto_diagonal
    (fun j ↦ (hT j).and (hV (a j) (ha j) (haLe j)))
  have hStage := hTogether.mono fun _ h ↦ h.1
  let r (n : ℕ) := a (k n)
  have hr₀ : Tendsto r atTop (𝓝 0) := ha₀.comp hk
  have hq : Tendsto (fun n ↦ q (k n)) atTop (𝓝 (4/Real.pi)) :=
    PlanarPoissonSample.tendsto_nearestAtomDistanceDisagreement_div_zero_pos.comp (haRight.comp hk)
  have hDiag : Continuous diagonalNearestGapProbability :=
    ProbabilityMeasure.continuous_map (continuous_id.prodMk continuous_id)
  have hG : Tendsto (fun n ↦ G (k n)) atTop
      (𝓝 (diagonalNearestGapProbability ⟨PlanarPoissonSample.nearestPairGapLimitLaw, inferInstance⟩)) :=
    hDiag.continuousAt.tendsto.comp (PlanarPoissonSample.tendsto_conditionalNearestPairGapProbability.comp (haRight.comp hk))
  refine ⟨r, fun n ↦ ha (k n), hr₀, hStage.mono (fun _ h ↦ h.1), ?_, ?_, ?_, hTogether.mono (fun _ h ↦ h.2)⟩
  · apply hq.congr_dist
    exact squeeze_zero' (Eventually.of_forall fun _ ↦ dist_nonneg) (hStage.mono fun _ h ↦ h.2.1.le) hr₀
  · apply (tendsto_const_nhds (x := (0 : ℝ))).congr_dist
    exact squeeze_zero' (Eventually.of_forall fun _ ↦ dist_nonneg) (hStage.mono fun _ h ↦ h.2.2.1.le) hr₀
  · change Tendsto (fun n ↦ F (k n) n) atTop _
    refine Filter.Tendsto.congr_dist (α := X) hG ?_
    exact squeeze_zero' (Eventually.of_forall fun _ ↦ dist_nonneg)
      (hStage.mono fun _ h ↦ (h).2.2.2.le) hr₀


theorem exists_bandJointNearestPairShrinkingGap
    (hCoupling : BulkMovingClusteredRingOpenRankCoincidenceCoupling.{0})
    {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1)
    (W L : ℕ → ℕ) (hW : ∀ n, 1 ≤ W n) (hL : ∀ n, 4 ≤ L n)
    (hN : Tendsto (fun n ↦ W n*L n) atTop atTop)
    (hScale : Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n*L n)) atTop (𝓝 0))
    (z : ℕ → ℂ) (hz : ∀ n, z n ∈ bulk δ) :
    let s n := Real.sqrt (((W n*L n : ℕ) : ℝ)*bulkMeanDensityLimit (W n) (z n))
    ∃ r : ℕ → ℝ, (∀ n, 0 < r n) ∧ Tendsto r atTop (𝓝 0) ∧
      (∀ᶠ n in atTop, 0 < (matrixLaw (W n) (L n)).real (bandBothDistinctNearestPairEvent (s n) (z n) (r n))) ∧
      Tendsto (fun n ↦ (matrixLaw (W n) (L n)).real
        (bandBothDistinctNearestPairEvent (s n) (z n) (r n)) / r n) atTop (𝓝 (4/Real.pi)) ∧
      Tendsto (fun n ↦ (matrixLaw (W n) (L n)).real
        (bandDifferentNearestPairEvents (s n) (z n) (r n)) / r n) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ bandJointConditionalNearestPairGapProbability (W := W n) (L := L n) (s n) (z n) (r n))
        atTop (𝓝 (diagonalNearestGapProbability ⟨PlanarPoissonSample.nearestPairGapLimitLaw, inferInstance⟩)) := by
  intro s
  obtain ⟨r, hr, hr₀, hPos, hRate, hOther, hLaw, _⟩ :=
    exists_bandJointNearestPairShrinkingGap_with hCoupling hδ hδ' W L hW hL hN hScale z hz
      (fun _ _ ↦ True) (fun _ _ _ ↦ Eventually.of_forall fun _ ↦ trivial)
  exact ⟨r, hr, hr₀, hPos, hRate, hOther, hLaw⟩

end NHBandPoisson
