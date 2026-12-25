module

public import NHBandPoisson.ConditionedObservationLaw
public import NHBandPoisson.ObservationVariationWeakLimit

/-! Conditioning on two nested positive events differs by at most
the relative mass removed from the larger event. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace NHBandPoisson

theorem abs_conditionedObservationLaw_real_sub_le_sdiff
    {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {F : Ω → X} (hF : Measurable F)
    {D E : Set Ω} (hD : MeasurableSet D) (hE : MeasurableSet E) (hDE : D ⊆ E)
    (hPosD : 0 < μ.real D) {S : Set X} (hS : MeasurableSet S) :
    |(conditionedObservationLaw μ hF E : Measure X).real S -
        (conditionedObservationLaw μ hF D : Measure X).real S| ≤ μ.real (E \ D) / μ.real E := by
  let U := F ⁻¹' S
  have hPosE := hPosD.trans_le (measureReal_mono (μ := μ) hDE)
  have hNE {V : Set Ω} (h : 0 < μ.real V) : μ V ≠ 0 :=
    fun hz ↦ h.ne' (by simp [measureReal_def, hz])
  rw [conditionedObservationLaw_toMeasure_of_ne_zero μ hF (hNE hPosE),
    conditionedObservationLaw_toMeasure_of_ne_zero μ hF (hNE hPosD),
    cond_map_real_apply μ hE hF hS, cond_map_real_apply μ hD hF hS]
  change |μ.real (E ∩ U) / μ.real E - μ.real (D ∩ U) / μ.real D| ≤ _
  have hSub : D ∩ U ⊆ E ∩ U := inter_subset_inter_left _ hDE
  have hSDiff : (E ∩ U) \ (D ∩ U) ⊆ E \ D := fun _ h ↦
    ⟨h.1.1, fun hd ↦ h.2 ⟨hd, h.1.2⟩⟩
  let p := μ.real (D ∩ U) / μ.real D
  have hp₀ : 0 ≤ p := div_nonneg measureReal_nonneg hPosD.le
  have hp₁ : p ≤ 1 := (div_le_one hPosD).mpr (measureReal_mono inter_subset_left)
  have h₀ : 0 ≤ μ.real ((E ∩ U) \ (D ∩ U)) := measureReal_nonneg
  have h₁ := measureReal_mono (μ := μ) hSDiff
  have h₂ : 0 ≤ p * μ.real (E \ D) := mul_nonneg hp₀ measureReal_nonneg
  have h₃ : p * μ.real (E \ D) ≤ μ.real (E \ D) :=
    mul_le_of_le_one_left measureReal_nonneg hp₁
  have hIdentity :
      (μ.real (E ∩ U) / μ.real E - p) * μ.real E =
        μ.real ((E ∩ U) \ (D ∩ U)) - p * μ.real (E \ D) := by
    rw [measureReal_sdiff hSub (hD.inter (hF hS)), measureReal_sdiff hDE hD]
    dsimp [p]
    field_simp [hPosD.ne', hPosE.ne']
    ring
  apply (le_div_iff₀ hPosE).mpr
  change |μ.real (E ∩ U) / μ.real E - p| * μ.real E ≤ _
  rw [← abs_of_nonneg hPosE.le, ← abs_mul, abs_of_nonneg hPosE.le, hIdentity]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem tendsto_conditionedObservationLaw_of_nested_event_relative_mass
    {X : Type*} [TopologicalSpace X] [TopologicalSpace.PseudoMetrizableSpace X]
    [MeasurableSpace X] [BorelSpace X]
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (μ : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
    {F : ∀ n, Ω n → X} (hF : ∀ n, Measurable (F n))
    {D E : ∀ n, Set (Ω n)} (hD : ∀ n, MeasurableSet (D n)) (hE : ∀ n, MeasurableSet (E n))
    (hDE : ∀ n, D n ⊆ E n) (hPos : ∀ᶠ n in atTop, 0 < (μ n).real (D n))
    (hRel : Tendsto (fun n ↦ (μ n).real (E n \ D n) / (μ n).real (E n)) atTop (𝓝 0))
    {Q : ProbabilityMeasure X}
    (hQ : Tendsto (fun n ↦ conditionedObservationLaw (μ n) (hF n) (D n)) atTop (𝓝 Q)) :
    Tendsto (fun n ↦ conditionedObservationLaw (μ n) (hF n) (E n)) atTop (𝓝 Q) := by
  apply tendsto_probabilityMeasure_of_tendsto_of_eventVariation _ _ _ hQ
  intro ε hε
  filter_upwards [hPos, hRel.eventually (gt_mem_nhds hε)] with n hn hSmall S hS
  exact (abs_conditionedObservationLaw_real_sub_le_sdiff
    (μ n) (hF n) (hD n) (hE n) (hDE n) hn hS).trans_lt hSmall

end NHBandPoisson
