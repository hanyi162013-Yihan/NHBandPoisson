module

public import NHBandPoisson.BulkUniqueSwitchFractionLaw
public import NHBandPoisson.BulkGrowingSwitchCountFamily
public import NHBandPoisson.FullSequenceLabelCoupling
public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric

/-! One deterministic sequence of shrinking unfolded segments
preserves the sharp unique-switch probability and its joint mark law. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory Metric Set TopologicalSpace
open scoped Topology

namespace NHBandPoisson

open PlanarPoissonSample

set_option synthInstance.maxSize 1024

set_option maxHeartbeats 22000000 in
theorem exists_tendsto_bandShrinkingUniqueSwitchFractionMarkProbability
    (hOrder : BulkRingOpenOrderedSpectralCoupling)
    {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1)
    (W L : ℕ → ℕ) (hW : ∀ n, 1 ≤ W n) (hL : ∀ n, 4 ≤ L n)
    (hN : Tendsto (fun n ↦ W n*L n) atTop atTop)
    (hScale : Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n*L n)) atTop (𝓝 0))
    (z : ℕ → ℂ) (hz : ∀ n, z n ∈ bulk δ)
    (hDensity : ∃ c > (0:ℝ), ∀ n, c ≤ bulkMeanDensityLimit (W n) (z n)) :
    let s n := Real.sqrt (((W n*L n : ℕ) : ℝ)*bulkMeanDensityLimit (W n) (z n))
    ∃ r : ℕ → ℝ, (∀ n, 0 < r n) ∧ Tendsto r atTop (𝓝 0) ∧
      Tendsto (fun n ↦ r n/s n) atTop (𝓝 0) ∧
      (∀ᶠ n in atTop, 0 < (matrixLaw (W n) (L n)).real (bandBothUniqueSwitchEvent (s n) (z n) (r n))) ∧
      Tendsto (fun n ↦ (matrixLaw (W n) (L n)).real (bandBothUniqueSwitchEvent (s n) (z n) (r n)) / r n)
        atTop (𝓝 (4/Real.pi)) ∧
      Tendsto (fun n ↦ (matrixLaw (W n) (L n)).real (bandDifferentUniqueSwitchEvents (s n) (z n) (r n)) / r n)
        atTop (𝓝 0) ∧
      Tendsto (fun n ↦ bandJointConditionalUniqueSwitchFractionMarkProbability
        (W := W n) (L := L n) (s n) (z n) (r n)) atTop
        (𝓝 (diagonalSwitchFractionMarkProbability uniformSwitchFractionMarkProbability)) := by
  intro s
  let X := ProbabilityMeasure (SegmentSwitchMark × SegmentSwitchMark)
  let : PseudoMetricSpace X := pseudoMetrizableSpacePseudoMetric X
  let t (k : ℕ) : ℝ := 1/((k:ℝ)+1)
  have ht k : 0 < t k := by unfold t; positivity
  have htZero : Tendsto t atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have htRight : Tendsto t atTop (𝓝[>] (0:ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨htZero,Eventually.of_forall ht⟩
  obtain ⟨k₀,hk₀⟩ := eventually_atTop.mp (htRight.eventually eventually_poissonUniqueSwitchEvent_ne_zero)
  let a (k : ℕ) := t (k+k₀)
  have ha k : 0 < a k := ht _
  have haRight : Tendsto a atTop (𝓝[>] (0:ℝ)) := htRight.comp (tendsto_add_atTop_nat k₀)
  have haZero := haRight.mono_right nhdsWithin_le_nhds
  have hE k : 0 < law.real (poissonUniqueSwitchEvent (a k)) :=
    ENNReal.toReal_pos (hk₀ _ (Nat.le_add_left k₀ k)) (measure_ne_top _ _)
  let M k n := (matrixLaw (W n) (L n)).real (bandBothUniqueSwitchEvent (s n) (z n) (a k))
  let B k n := (matrixLaw (W n) (L n)).real (bandDifferentUniqueSwitchEvents (s n) (z n) (a k))
  let F k n : X := bandJointConditionalUniqueSwitchFractionMarkProbability
    (W := W n) (L := L n) (s n) (z n) (a k)
  let G k : X := diagonalSwitchFractionMarkProbability (conditionalUniqueSwitchFractionMarkProbability (a k))
  let q k := law.real (poissonUniqueSwitchEvent (a k))/a k
  let T k n : Prop :=
    0 < M k n ∧ dist (q k) (M k n/a k) < a k ∧ dist (0:ℝ) (B k n/a k) < a k ∧ dist (G k) (F k n) < a k
  have hT k : ∀ᶠ n in atTop, T k n := by
    have h := tendsto_bandJointConditionalUniqueSwitchFractionMarkProbability hOrder hδ hδ'
      W L hW hL hN hScale z hz (ha k) (hE k)
    have hM : Tendsto (fun n ↦ M k n/a k) atTop (𝓝 (q k)) := h.1.div_const _
    have hB : Tendsto (fun n ↦ B k n/a k) atTop (𝓝 0) := by
      simpa only [zero_div] using h.2.1.div_const (a k)
    have hF : Tendsto (F k) atTop (𝓝 (G k)) := h.2.2.2
    filter_upwards [h.2.2.1,Metric.tendsto_nhds.mp hM (a k) (ha k),
      Metric.tendsto_nhds.mp hB (a k) (ha k),Metric.tendsto_nhds.mp hF (a k) (ha k)] with n hp hm hb hf
    exact ⟨hp,by simpa only [dist_comm] using hm,by simpa only [dist_comm] using hb,by simpa only [dist_comm] using hf⟩
  obtain ⟨k,hk,hStage⟩ := exists_tendsto_diagonal hT
  let r n := a (k n)
  have hrZero : Tendsto r atTop (𝓝 0) := haZero.comp hk
  have hS : Tendsto s atTop atTop := tendsto_bulkMeanUnfoldingScale_atTop W L z hN hDensity
  have hPhys : Tendsto (fun n ↦ r n/s n) atTop (𝓝 0) := by
    simpa only [Function.comp_apply,zero_mul,div_eq_mul_inv] using hrZero.mul (tendsto_inv_atTop_zero.comp hS)
  have hq : Tendsto (fun n ↦ q (k n)) atTop (𝓝 (4/Real.pi)) :=
    tendsto_real_poissonUniqueSwitchEvent_div.comp (haRight.comp hk)
  have hG : Tendsto (fun n ↦ G (k n)) atTop
      (𝓝 (diagonalSwitchFractionMarkProbability uniformSwitchFractionMarkProbability)) :=
    continuous_diagonalSwitchFractionMarkProbability.continuousAt.tendsto.comp
      (tendsto_conditionalUniqueSwitchFractionMarkProbability.comp (haRight.comp hk))
  refine ⟨r,fun n ↦ ha (k n),hrZero,hPhys,hStage.mono (fun _ h ↦ h.1),?_,?_,?_⟩
  · exact hq.congr_dist (squeeze_zero' (Eventually.of_forall fun _ ↦ dist_nonneg)
      (hStage.mono fun _ h ↦ h.2.1.le) hrZero)
  · exact (tendsto_const_nhds (x := (0:ℝ))).congr_dist
      (squeeze_zero' (Eventually.of_forall fun _ ↦ dist_nonneg)
        (hStage.mono fun _ h ↦ h.2.2.1.le) hrZero)
  · change Tendsto (fun n ↦ F (k n) n) atTop _
    exact hG.congr_dist (squeeze_zero' (Eventually.of_forall fun _ ↦ dist_nonneg)
      (hStage.mono fun _ h ↦ h.2.2.2.le) hrZero)

end NHBandPoisson
