module

public import NHBandPoisson.BulkNearestPairGapAtSeparation
public import NHBandPoisson.FullSequenceLabelCoupling
public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric

/-! A common sequence of shrinking positive displacements retains
both the exact disagreement rate and the conditioned polar gap law. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Metric Set TopologicalSpace
open scoped Topology

set_option synthInstance.maxSize 1024

namespace NHBandPoisson

set_option maxHeartbeats 18000000 in
theorem exists_bandNearestPairShrinkingGap
    (hCoupling : BulkMovingClusteredRingOpenRankCoincidenceCoupling.{0})
    {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1)
    (W L : ℕ → ℕ) (hW : ∀ n, 1 ≤ W n) (hL : ∀ n, 4 ≤ L n)
    (hN : Tendsto (fun n ↦ W n*L n) atTop atTop)
    (hScale : Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n*L n)) atTop (𝓝 0))
    (z : ℕ → ℂ) (hz : ∀ n, z n ∈ bulk δ) :
    let s n := Real.sqrt (((W n*L n : ℕ) : ℝ)*bulkMeanDensityLimit (W n) (z n))
    ∃ r : ℕ → ℝ, (∀ n, 0 < r n) ∧ Tendsto r atTop (𝓝 0) ∧ ∀ view : Bool,
      (∀ᶠ n in atTop, 0 < (matrixLaw (W n) (L n)).real (bandDistinctNearestPairEvent (s n) (z n) (r n) view)) ∧
      Tendsto (fun n ↦ (matrixLaw (W n) (L n)).real
        (bandDistinctNearestPairEvent (s n) (z n) (r n) view) / r n) atTop (𝓝 (4/Real.pi)) ∧
      Tendsto (fun n ↦ bandConditionalNearestPairGapProbability (W := W n) (L := L n) (s n) (z n) (r n) view)
        atTop (𝓝 (⟨PlanarPoissonSample.nearestPairGapLimitLaw, inferInstance⟩ :
          ProbabilityMeasure ((ℝ × ℝ) × (ℝ × ℝ)))) := by
  intro s
  let X := ProbabilityMeasure ((ℝ × ℝ) × (ℝ × ℝ))
  let : PseudoMetricSpace X := pseudoMetrizableSpacePseudoMetric X
  let a (j : ℕ) : ℝ := 1/((j : ℝ)+1)
  have ha (j : ℕ) : 0 < a j := by unfold a; positivity
  have ha₀ : Tendsto a atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have haRight : Tendsto a atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨ha₀, Eventually.of_forall ha⟩
  let F (j n : ℕ) (view : Bool) :=
    bandConditionalNearestPairGapProbability (W := W n) (L := L n) (s n) (z n) (a j) view
  let M (j n : ℕ) (view : Bool) :=
    (matrixLaw (W n) (L n)).real (bandDistinctNearestPairEvent (s n) (z n) (a j) view)
  let Q (j : ℕ) := PlanarPoissonSample.conditionalNearestPairGapProbability (a j)
  let q (j : ℕ) := PlanarPoissonSample.nearestAtomDistanceDisagreement (a j) / a j
  let T (j n : ℕ) : Prop :=
    ∀ view : Bool, 0 < M j n view ∧ dist (q j) (M j n view / a j) < a j ∧ dist (Q j) (F j n view) < a j
  have hT (j : ℕ) : ∀ᶠ n in atTop, T j n := by
    apply eventually_all.mpr
    intro view
    have h := tendsto_bandConditionalNearestPairGapProbability hCoupling hδ hδ' W L hW hL hN hScale
      z hz (ha j) view
    have hQ : Tendsto (fun n ↦ F j n view) atTop (𝓝 (Q j)) := h.2.2
    have hM : Tendsto (fun n ↦ M j n view / a j) atTop (𝓝 (q j)) := h.1.div_const _
    have hPos : ∀ᶠ n in atTop, 0 < M j n view := h.2.1
    filter_upwards [hPos, Metric.tendsto_nhds.mp hM (a j) (ha j),
      Metric.tendsto_nhds.mp hQ (a j) (ha j)] with n hn hMass hLaw
    exact ⟨hn, by simpa only [dist_comm] using hMass, by simpa only [dist_comm] using hLaw⟩
  obtain ⟨k, hk, hStage⟩ := exists_tendsto_diagonal hT
  let r (n : ℕ) := a (k n)
  have hr₀ : Tendsto r atTop (𝓝 0) := ha₀.comp hk
  have hq : Tendsto (fun n ↦ q (k n)) atTop (𝓝 (4/Real.pi)) :=
    PlanarPoissonSample.tendsto_nearestAtomDistanceDisagreement_div_zero_pos.comp (haRight.comp hk)
  have hQ : Tendsto (fun n ↦ Q (k n)) atTop
      (𝓝 (⟨PlanarPoissonSample.nearestPairGapLimitLaw, inferInstance⟩ : X)) :=
    PlanarPoissonSample.tendsto_conditionalNearestPairGapProbability.comp (haRight.comp hk)
  refine ⟨r, fun n ↦ ha (k n), hr₀, fun view ↦ ⟨hStage.mono (fun _ h ↦ (h view).1), ?_, ?_⟩⟩
  · apply hq.congr_dist
    exact squeeze_zero' (Eventually.of_forall fun _ ↦ dist_nonneg)
      (hStage.mono fun _ h ↦ (h view).2.1.le) hr₀
  · change Tendsto (fun n ↦ F (k n) n view) atTop _
    refine Filter.Tendsto.congr_dist (α := X) hQ ?_
    exact squeeze_zero' (Eventually.of_forall fun _ ↦ dist_nonneg)
      (hStage.mono fun _ h ↦ (h view).2.2.le) hr₀

end NHBandPoisson
