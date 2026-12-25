module

public import NHBandPoisson.ConditionedObservationLaw

/-! Approximate agreement of conditioning events suffices for the
conditional weak law of almost-surely convergent observations. -/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter
open scoped Topology ENNReal symmDiff

namespace NHBandPoisson

variable {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]

private theorem abs_setIntegral_sub_le_measureReal_symmDiff
    (μ : Measure Ω) [IsFiniteMeasure μ] {F : Ω→ℝ} (hF : Measurable F)
    {E D : Set Ω} (hE : MeasurableSet E) (hD : MeasurableSet D)
    {C : ℝ} (hC : 0≤C) (hBound : ∀ x,‖F x‖≤C) :
    |(∫ x in E,F x ∂μ)-(∫ x in D,F x ∂μ)|≤C*μ.real (E∆D) := by
  have hI : Integrable F μ := Integrable.of_bound hF.aestronglyMeasurable C (ae_of_all _ hBound)
  rw [← integral_indicator hE,← integral_indicator hD,← integral_sub (hI.indicator hE) (hI.indicator hD),
    ← Real.norm_eq_abs,mul_comm C,← smul_eq_mul,← setIntegral_const,← integral_indicator (hE.symmDiff hD)]
  apply norm_integral_le_of_norm_le ((integrable_const C).indicator (hE.symmDiff hD))
  apply ae_of_all
  intro x
  by_cases h₁ : x∈E <;> by_cases h₂ : x∈D
  · have h : x∉E∆D := by simp [Set.mem_symmDiff,h₁,h₂]
    rw [indicator_of_mem h₁,indicator_of_mem h₂,sub_self,norm_zero,indicator_of_notMem h]
  · have h : x∈E∆D := Or.inl ⟨h₁,h₂⟩
    rw [indicator_of_mem h₁,indicator_of_notMem h₂,sub_zero,indicator_of_mem h]
    exact hBound x
  · have h : x∈E∆D := Or.inr ⟨h₂,h₁⟩
    rw [indicator_of_notMem h₁,indicator_of_mem h₂,zero_sub,norm_neg,indicator_of_mem h]
    exact hBound x
  · have h : x∉E∆D := by simp [Set.mem_symmDiff,h₁,h₂]
    rw [indicator_of_notMem h₁,indicator_of_notMem h₂,sub_self,norm_zero,indicator_of_notMem h]

theorem tendsto_setIntegral_of_ae_tendsto_and_event_variation
    (μ : Measure Ω) [IsFiniteMeasure μ] {F : ℕ→Ω→ℝ} {G : Ω→ℝ} (hF : ∀ n,Measurable (F n))
    {E : ℕ→Set Ω} {D : Set Ω} (hE : ∀ n,MeasurableSet (E n)) (hD : MeasurableSet D)
    {C : ℝ} (hC : 0≤C) (hBound : ∀ n x,‖F n x‖≤C)
    (h : ∀ᵐ x ∂μ,Tendsto (fun n ↦ F n x) atTop (𝓝 (G x)))
    (hDiff : Tendsto (fun n ↦ μ.real (E n∆D)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∫ x in E n,F n x ∂μ) atTop (𝓝 (∫ x in D,G x ∂μ)) := by
  have hSame := tendsto_setIntegral_of_ae_eventually_mem_iff μ hF (fun _ ↦ hD) hD hC hBound
    (h.mono fun x hx ↦ ⟨hx,Eventually.of_forall (fun _ ↦ Iff.rfl)⟩)
  have hSmall : Tendsto (fun n ↦ (∫ x in E n,F n x ∂μ)-(∫ x in D,F n x ∂μ)) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    have hAbove : Tendsto (fun n ↦ C*μ.real (E n∆D)) atTop (𝓝 0) := by
      simpa only [mul_zero] using hDiff.const_mul C
    filter_upwards [hAbove.eventually (gt_mem_nhds hε)] with n hn
    rw [Real.dist_eq,sub_zero]
    exact (abs_setIntegral_sub_le_measureReal_symmDiff μ (hF n) (hE n) hD hC (hBound n)).trans_lt hn
  have hSum := hSmall.add hSame
  simpa only [sub_add_cancel,zero_add] using hSum

theorem tendsto_conditionedObservationLaw_of_ae_tendsto_and_event_variation
    [TopologicalSpace X] [BorelSpace X]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {F : ℕ→Ω→X} {G : Ω→X}
    (hF : ∀ n,Measurable (F n)) (hG : Measurable G)
    {E : ℕ→Set Ω} {D : Set Ω} (hE : ∀ n,MeasurableSet (E n)) (hD : MeasurableSet D)
    (hPos : 0<μ.real D)
    (h : ∀ᵐ x ∂μ,Tendsto (fun n ↦ F n x) atTop (𝓝 (G x)))
    (hDiff : Tendsto (fun n ↦ μ.real (E n∆D)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ conditionedObservationLaw μ (hF n) (E n)) atTop
      (𝓝 (conditionedObservationLaw μ hG D)) := by
  have hDen : Tendsto (fun n ↦ μ.real (E n)) atTop (𝓝 (μ.real D)) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [hDiff.eventually (gt_mem_nhds hε)] with n hn
    rw [Real.dist_eq]
    exact (abs_measureReal_sub_le_measureReal_symmDiff (hE n).nullMeasurableSet hD.nullMeasurableSet).trans_lt hn
  have hNonzero {S : Set Ω} (hS : 0<μ.real S) : μ S≠0 :=
    fun h₀ ↦ hS.ne' (by simp [measureReal_def,h₀])
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro f
  have hNum := tendsto_setIntegral_of_ae_tendsto_and_event_variation μ
    (fun n ↦ f.continuous.measurable.comp (hF n)) hE hD (norm_nonneg f)
    (fun n x ↦ f.norm_coe_le_norm (F n x))
    (h.mono fun x hx ↦ (f.continuous.tendsto (G x)).comp hx) hDiff
  have hRead {T : Ω→X} (hT : Measurable T) {S : Set Ω} (hS : μ S≠0) :
      (∫ y,f y ∂conditionedObservationLaw μ hT S)=(∫ x in S,f (T x) ∂μ)/μ.real S := by
    change (∫ y,f y ∂(conditionedObservationLaw μ hT S:Measure X))=_
    rw [conditionedObservationLaw_toMeasure_of_ne_zero μ hT hS,
      integral_map hT.aemeasurable f.continuous.measurable.aestronglyMeasurable,ProbabilityTheory.cond,
      integral_smul_measure,ENNReal.toReal_inv,smul_eq_mul,div_eq_inv_mul]
    rfl
  change Tendsto (fun n ↦ ∫ y,f y ∂conditionedObservationLaw μ (hF n) (E n)) atTop
    (𝓝 (∫ y,f y ∂conditionedObservationLaw μ hG D))
  rw [hRead hG (hNonzero hPos)]
  apply (hNum.div hDen hPos.ne').congr'
  filter_upwards [hDen.eventually (lt_mem_nhds hPos)] with n hn
  exact (hRead (hF n) (hNonzero hn)).symm

end NHBandPoisson
