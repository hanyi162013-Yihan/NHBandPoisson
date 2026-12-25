module

public import NHBandPoisson.BulkNearestPairShrinkingGapMarginals
public import NHBandPoisson.PoissonNearestPairBisector
public import NHBandPoisson.WeakObservationMovingReadout

/-! On the same shrinking displacement the endpoint bisector
readouts have a common uniform limit in the two matrix views. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped Topology

namespace NHBandPoisson

open PlanarPoissonSample

def diagonalOpenUnitUniform : ProbabilityMeasure (ℝ × ℝ) :=
  ProbabilityMeasure.map (⟨openUnitUniform, inferInstance⟩ : ProbabilityMeasure ℝ) (fun x ↦ (x,x))

def jointNearestPairGapBisectorFraction (r : ℝ) (p : NearestGapCoordinates × NearestGapCoordinates) : ℝ × ℝ :=
  (nearestPairGapBisectorFraction r p.1, nearestPairGapBisectorFraction r p.2)

private def jointNearestPairGapFraction (p : NearestGapCoordinates × NearestGapCoordinates) : ℝ × ℝ :=
  (nearestPairGapFraction p.1, nearestPairGapFraction p.2)

private theorem measurable_jointNearestPairGapBisectorFraction (r : ℝ) :
    Measurable (jointNearestPairGapBisectorFraction r) :=
  let h := measurable_nearestPairGapBisectorFraction r
  (h.comp measurable_fst).prodMk (h.comp measurable_snd)

private theorem measurable_jointNearestPairGapFraction : Measurable jointNearestPairGapFraction :=
  let h := measurable_nearestPairGapFraction
  (h.comp measurable_fst).prodMk (h.comp measurable_snd)

theorem tendsto_map_jointNearestPairGapBisectorFraction
    (P : ℕ → ProbabilityMeasure (NearestGapCoordinates × NearestGapCoordinates)) {r : ℕ → ℝ}
    (hr : Tendsto r atTop (𝓝 0))
    (hP : Tendsto P atTop (𝓝 (diagonalNearestGapProbability ⟨nearestPairGapLimitLaw, inferInstance⟩))) :
    Tendsto (fun n ↦ (P n).map (jointNearestPairGapBisectorFraction (r n))) atTop (𝓝 diagonalOpenUnitUniform) := by
  let Q : ProbabilityMeasure NearestGapCoordinates := ⟨nearestPairGapLimitLaw, inferInstance⟩
  let ν := diagonalNearestGapProbability Q
  let J (p : NearestGapCoordinates) := (p,p)
  let U (x : ℝ) := (x,x)
  have hJ : Measurable J := measurable_id.prodMk measurable_id
  have hU : Measurable U := measurable_id.prodMk measurable_id
  have hQ : ν.map jointNearestPairGapFraction = diagonalOpenUnitUniform := by
    apply ProbabilityMeasure.toMeasure_injective
    change Measure.map jointNearestPairGapFraction (nearestPairGapLimitLaw.map J) =
      Measure.map U openUnitUniform
    rw [Measure.map_map measurable_jointNearestPairGapFraction hJ, ← map_nearestPairGapLimitLaw_fraction,
      Measure.map_map hU measurable_nearestPairGapFraction]
    rfl
  let S : Set NearestGapCoordinates :=
    {p | 0 < p.1.1 ∧ 0 < p.2.1 ∧ p.2.1 < Real.cos p.2.2-Real.cos p.1.2}
  have hS : MeasurableSet S :=
    (isOpen_lt continuous_const continuous_fst.fst).measurableSet.inter
      ((isOpen_lt continuous_const continuous_snd.fst).measurableSet.inter
        (isOpen_lt continuous_snd.fst ((Real.continuous_cos.comp continuous_snd.snd).sub
          (Real.continuous_cos.comp continuous_fst.snd))).measurableSet)
  have hGood : ∀ᵐ p ∂(ν : Measure _), p ∈ S ×ˢ S := by
    change ∀ᵐ p ∂nearestPairGapLimitLaw.map J, p ∈ S ×ˢ S
    exact (ae_map_iff hJ.aemeasurable (hS.prod hS)).mpr
      (ae_nearestPairGapLimitLaw_posRange.mono fun p hp ↦ ⟨hp,hp⟩)
  have hRead := tendsto_probabilityMeasure_map_of_ae_movingReadout P ν
    (fun n ↦ measurable_jointNearestPairGapBisectorFraction (r n))
    measurable_jointNearestPairGapFraction hP
  rw [hQ] at hRead
  apply hRead
  filter_upwards [hGood] with p hp
  intro u hu
  have hOne (q : NearestGapCoordinates) (hq : q ∈ S) {f : ℕ → NearestGapCoordinates}
      (hf : Tendsto f atTop (𝓝 q)) :
      Tendsto (fun n ↦ nearestPairGapBisectorFraction (r n) (f n)) atTop (𝓝 (nearestPairGapFraction q)) := by
    have h' := (continuousAt_nearestPairGapBisectorFraction hq.1 (hq.2.1.trans hq.2.2)).tendsto.comp
      (hr.prodMk_nhds hf)
    change Tendsto (fun n ↦ nearestPairGapBisectorFraction (r n) (f n)) atTop
      (𝓝 (nearestPairGapBisectorFraction 0 q)) at h'
    simpa only [nearestPairGapBisectorFraction_zero hq.1] using h'
  have h₀ : Tendsto (fun n ↦ (u n).1) atTop (𝓝 p.1) :=
    (continuous_fst.tendsto p).comp hu
  have h₁ : Tendsto (fun n ↦ (u n).2) atTop (𝓝 p.2) :=
    (continuous_snd.tendsto p).comp hu
  exact (hOne p.1 hp.1 h₀).prodMk_nhds (hOne p.2 hp.2 h₁)

set_option maxHeartbeats 14500000 in
theorem exists_bandJointNearestPairShrinkingBisector
    (hCoupling : BulkMovingClusteredRingOpenRankCoincidenceCoupling.{0})
    {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1)
    (W L : ℕ → ℕ) (hW : ∀ n, 1 ≤ W n) (hL : ∀ n, 4 ≤ L n)
    (hN : Tendsto (fun n ↦ W n*L n) atTop atTop)
    (hScale : Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n*L n)) atTop (𝓝 0))
    (z : ℕ → ℂ) (hz : ∀ n, z n ∈ bulk δ) :
    let s n := Real.sqrt (((W n*L n : ℕ) : ℝ)*bulkMeanDensityLimit (W n) (z n))
    ∃ r : ℕ → ℝ, (∀ n, 0 < r n) ∧ Tendsto r atTop (𝓝 0) ∧
      (∀ᶠ n in atTop, 0 < (matrixLaw (W n) (L n)).real (bandBothDistinctNearestPairEvent (s n) (z n) (r n))) ∧
      Tendsto (fun n ↦ (bandJointConditionalNearestPairGapProbability (W := W n) (L := L n) (s n) (z n) (r n)).map
        (jointNearestPairGapBisectorFraction (r n))) atTop (𝓝 diagonalOpenUnitUniform) ∧
      ∀ view : Bool,
        Tendsto (fun n ↦ (bandJointNearestPairGapOnViewChange (W := W n) (L := L n)
          (s n) (z n) (r n) view).map (jointNearestPairGapBisectorFraction (r n))) atTop (𝓝 diagonalOpenUnitUniform) := by
  intro s
  obtain ⟨r, hr, hr₀, hPos, _, _, hJoint, hEach⟩ :=
    exists_bandNearestPairShrinkingGap_allConditionings hCoupling hδ hδ' W L hW hL hN hScale z hz
  refine ⟨r, hr, hr₀, hPos, tendsto_map_jointNearestPairGapBisectorFraction _ hr₀ hJoint, fun view ↦ ?_⟩
  exact tendsto_map_jointNearestPairGapBisectorFraction _ hr₀ (hEach view).2.2.1

end NHBandPoisson
