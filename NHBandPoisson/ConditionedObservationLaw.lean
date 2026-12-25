module

public import NHBandPoisson.ConditionalEventVariation
public import NHBandPoisson.WeakObservationLawStability

/-! Weak convergence of conditional observations on a coupling
where the conditioning events eventually agree almost surely. -/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Function
open scoped Topology ENNReal

namespace NHBandPoisson

variable {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]

/-- A conditional observation law, with the unconditional observation
as a default at indices where the conditioning event has probability zero. -/
def conditionedObservationLaw (μ : Measure Ω) [IsProbabilityMeasure μ] {F : Ω → X}
    (hF : Measurable F) (E : Set Ω) : ProbabilityMeasure X := by
  classical
  exact if h : μ E≠0 then
    let _ : IsProbabilityMeasure (cond μ E) := cond_isProbabilityMeasure h
    observationLaw (cond μ E) hF
  else observationLaw μ hF

theorem conditionedObservationLaw_toMeasure_of_ne_zero (μ : Measure Ω) [IsProbabilityMeasure μ]
    {F : Ω → X} (hF : Measurable F) {E : Set Ω} (h : μ E≠0) :
    (conditionedObservationLaw μ hF E : Measure X)=(cond μ E).map F := by
  classical
  simp only [conditionedObservationLaw,dite_eq_left h]
  rfl

theorem cond_map_of_measurePreserving {Y : Type*} [MeasurableSpace Y]
    {μ : Measure Ω} {ν : Measure Y} {T : Ω → Y}
    (hT : MeasurePreserving T μ ν) {E : Set Y} (hE : MeasurableSet E) :
    (cond μ (T ⁻¹' E)).map T=cond ν E := by
  have hMass : μ (T ⁻¹' E)=ν E := by rw [← Measure.map_apply hT.measurable hE,hT.map_eq]
  apply Measure.ext
  intro A hA
  rw [Measure.map_apply hT.measurable hA,cond_apply (hT.measurable hE),hMass,cond_apply hE,
    ← preimage_inter,← Measure.map_apply hT.measurable (hE.inter hA),hT.map_eq]

theorem conditionedObservationLaw_comp_of_measurePreserving
    {Y : Type*} [MeasurableSpace Y] {μ : Measure Ω} {ν : Measure Y}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {T : Ω → Y}
    (hT : MeasurePreserving T μ ν) {F : Y → X} (hF : Measurable F) {E : Set Y} (hE : MeasurableSet E) :
    conditionedObservationLaw μ (hF.comp hT.measurable) (T ⁻¹' E)=conditionedObservationLaw ν hF E := by
  classical
  have hMass : μ (T ⁻¹' E)=ν E := by rw [← Measure.map_apply hT.measurable hE,hT.map_eq]
  rcases eq_or_ne (ν E) 0 with hZero | hNonzero
  · apply ProbabilityMeasure.toMeasure_injective
    simp only [conditionedObservationLaw,hMass,hZero,ne_eq,not_true_eq_false,dite_false]
    change μ.map (F ∘ T)=ν.map F
    rw [← Measure.map_map hF hT.measurable,hT.map_eq]
  · apply ProbabilityMeasure.toMeasure_injective
    rw [conditionedObservationLaw_toMeasure_of_ne_zero _ _ (hMass.trans_ne hNonzero),
      conditionedObservationLaw_toMeasure_of_ne_zero _ _ hNonzero,← Measure.map_map hF hT.measurable,
      cond_map_of_measurePreserving hT hE]

theorem tendsto_setIntegral_of_ae_eventually_mem_iff
    (μ : Measure Ω) [IsFiniteMeasure μ] {F : ℕ → Ω → ℝ} {G : Ω → ℝ}
    (hF : ∀ n,Measurable (F n))
    {E : ℕ → Set Ω} {D : Set Ω} (hE : ∀ n,MeasurableSet (E n)) (hD : MeasurableSet D)
    {C : ℝ} (hC : 0≤C) (hBound : ∀ n x,‖F n x‖≤C)
    (h : ∀ᵐ x ∂μ,Tendsto (fun n ↦ F n x) atTop (𝓝 (G x)) ∧ ∀ᶠ n in atTop,(x∈E n ↔ x∈D)) :
    Tendsto (fun n ↦ ∫ x in E n,F n x ∂μ) atTop (𝓝 (∫ x in D,G x ∂μ)) := by
  simp_rw [← integral_indicator (hE _),← integral_indicator hD]
  apply tendsto_integral_of_dominated_convergence (fun _ ↦ C)
    (fun n ↦ ((hF n).indicator (hE n)).aestronglyMeasurable) (integrable_const _)
  · intro n
    exact ae_of_all _ fun x ↦ by
      by_cases hx : x∈E n
      · rw [Set.indicator_of_mem hx]
        exact hBound n x
      · rw [Set.indicator_of_notMem hx,norm_zero]
        exact hC
  · filter_upwards [h] with x hx
    by_cases hDx : x∈D
    · rw [Set.indicator_of_mem hDx]
      apply hx.1.congr'
      filter_upwards [hx.2] with n hn
      exact (Set.indicator_of_mem (hn.mpr hDx) _).symm
    · rw [Set.indicator_of_notMem hDx]
      apply tendsto_const_nhds.congr'
      filter_upwards [hx.2] with n hn
      exact (Set.indicator_of_notMem (hDx ∘ hn.mp) _).symm

set_option maxHeartbeats 1100000 in
theorem tendsto_conditionedObservationLaw_of_ae_eventually_mem_iff
    [TopologicalSpace X] [BorelSpace X]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {F : ℕ → Ω → X} {G : Ω → X}
    (hF : ∀ n,Measurable (F n)) (hG : Measurable G)
    {E : ℕ → Set Ω} {D : Set Ω} (hE : ∀ n,MeasurableSet (E n)) (hD : MeasurableSet D)
    (hPos : 0<μ.real D)
    (h : ∀ᵐ x ∂μ,Tendsto (fun n ↦ F n x) atTop (𝓝 (G x)) ∧ ∀ᶠ n in atTop,(x∈E n ↔ x∈D)) :
    Tendsto (fun n ↦ conditionedObservationLaw μ (hF n) (E n)) atTop
      (𝓝 (conditionedObservationLaw μ hG D)) := by
  have hDen : Tendsto (fun n ↦ μ.real (E n)) atTop (𝓝 (μ.real D)) := by
    have hOne := tendsto_setIntegral_of_ae_eventually_mem_iff μ (fun _ ↦ measurable_const (a:=1))
      hE hD (C:=1) zero_le_one (fun _ _ ↦ by simp)
      (h.mono fun x hx ↦ ⟨tendsto_const_nhds (x:=1),hx.2⟩)
    simpa only [setIntegral_const,smul_eq_mul,mul_one] using hOne
  have hZero {S : Set Ω} (hS : 0<μ.real S) : μ S≠0 :=
    fun h₀ ↦ hS.ne' (by simp [measureReal_def,h₀])
  have hD₀ := hZero hPos
  have hEv : ∀ᶠ n in atTop,μ (E n)≠0 :=
    ((tendsto_order.mp hDen).1 0 hPos).mono fun _ hn ↦ hZero hn
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro f
  have hNum := tendsto_setIntegral_of_ae_eventually_mem_iff μ
    (fun n ↦ f.continuous.measurable.comp (hF n)) hE hD (norm_nonneg f)
    (fun n x ↦ f.norm_coe_le_norm (F n x))
    (h.mono fun x hx ↦ ⟨(f.continuous.tendsto (G x)).comp hx.1,hx.2⟩)
  have hIntegrate {T : Ω → X} (hT : Measurable T) {S : Set Ω} (hS : μ S≠0) :
      (∫ y,f y ∂conditionedObservationLaw μ hT S)=
        (∫ x in S,f (T x) ∂μ)/μ.real S := by
    change (∫ y,f y ∂(conditionedObservationLaw μ hT S : Measure X))=_
    rw [conditionedObservationLaw_toMeasure_of_ne_zero μ hT hS,
      integral_map hT.aemeasurable f.continuous.measurable.aestronglyMeasurable,ProbabilityTheory.cond,
      integral_smul_measure,ENNReal.toReal_inv,smul_eq_mul,div_eq_inv_mul]
    rfl
  change Tendsto (fun n ↦ ∫ y,f y ∂conditionedObservationLaw μ (hF n) (E n)) atTop
    (𝓝 (∫ y,f y ∂conditionedObservationLaw μ hG D))
  rw [hIntegrate hG hD₀]
  apply (hNum.div hDen hPos.ne').congr'
  filter_upwards [hEv] with n hn
  exact (hIntegrate (hF n) hn).symm

end NHBandPoisson
