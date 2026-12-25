module

public import NHBandPoisson.FinitePositiveLabelCore
public import NHBandPoisson.ConditionedObservationLaw

/-! Agreement of individual count events on a common probability
space gives agreement in probability of the full discrete observations. -/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter
open scoped Topology ENNReal symmDiff

namespace NHBandPoisson

theorem tendsto_measureReal_zero_of_ae_eventually_notMem
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    {E : ℕ→Set Ω} (hE : ∀ n,MeasurableSet (E n))
    (h : ∀ᵐ x ∂μ,∀ᶠ n in atTop,x∉E n) :
    Tendsto (fun n ↦ μ.real (E n)) atTop (𝓝 0) := by
  have hEv : ∀ᵐ x ∂μ,Tendsto (fun _ : ℕ ↦ (1:ℝ)) atTop (𝓝 1) ∧
      ∀ᶠ n in atTop,(x∈E n ↔ x∈(∅:Set Ω)) := by
    filter_upwards [h] with x hx
    refine ⟨tendsto_const_nhds,hx.mono fun n hn ↦ ?_⟩
    simp [hn]
  have he := tendsto_setIntegral_of_ae_eventually_mem_iff μ (fun _ ↦ measurable_const (a:=(1:ℝ)))
    hE MeasurableSet.empty zero_le_one (fun _ _ ↦ by simp) hEv
  simpa only [setIntegral_const,smul_eq_mul,mul_one,measureReal_empty] using he

theorem tendsto_real_discreteMismatch_of_event_variation
    {Ω K : Type*} [MeasurableSpace Ω] [MeasurableSpace K] [Countable K] [MeasurableSingletonClass K]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {A : ℕ→Ω→K} {B : Ω→K}
    (hA : ∀ n,Measurable (A n)) (hB : Measurable B)
    (h : ∀ k,Tendsto (fun n ↦ μ.real ((A n ⁻¹' {k})∆(B ⁻¹' {k}))) atTop (𝓝 0)) :
    Tendsto (fun n ↦ μ.real {x | A n x≠B x}) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have : IsProbabilityMeasure (μ.map B) := (Measure.isProbabilityMeasure_map_iff hB.aemeasurable).mpr inferInstance
  obtain ⟨T,hT,_⟩ := exists_finset_positiveProb_compl_lt (μ.map B) (show 0<ε/2 by positivity)
  let D := B ⁻¹' (T:Set K)ᶜ
  have hTail : μ.real D<ε/2 := by
    rw [measureReal_def,Measure.map_apply hB T.finite_toSet.measurableSet.compl] at hT
    exact hT
  let U n := ⋃ k∈T,(A n ⁻¹' {k})∆(B ⁻¹' {k})
  have hSub n : {x | A n x≠B x}⊆D∪U n := by
    intro x hx
    by_cases hm : B x∈T
    · exact Or.inr (mem_iUnion.mpr ⟨B x,mem_iUnion.mpr ⟨hm,Or.inr ⟨rfl,hx⟩⟩⟩)
    · exact Or.inl hm
  have hSum : Tendsto (fun n ↦ ∑ k∈T,μ.real ((A n ⁻¹' {k})∆(B ⁻¹' {k}))) atTop (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using tendsto_finsetSum T (fun k _ ↦ h k)
  filter_upwards [hSum.eventually (gt_mem_nhds (show 0<ε/2 by positivity))] with n hn
  change dist (μ.real {x | A n x≠B x}) 0<ε
  rw [Real.dist_eq,sub_zero,abs_of_nonneg measureReal_nonneg]
  have h1 := measureReal_mono (μ:=μ) (hSub n)
  have h2 := measureReal_union_le (μ:=μ) D (U n)
  have h3 := measureReal_biUnion_finset_le (μ:=μ) T (fun k ↦ (A n ⁻¹' {k})∆(B ⁻¹' {k}))
  change μ.real (U n)≤_ at h3
  linarith only [h1,h2,h3,hTail,hn]

end NHBandPoisson
