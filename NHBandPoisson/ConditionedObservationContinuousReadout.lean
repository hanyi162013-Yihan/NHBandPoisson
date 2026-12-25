module

public import NHBandPoisson.ConditionedObservationLaw

/-! A readout can be continuous just at the limiting observations
that satisfy the conditioning event. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped Topology Classical

namespace NHBandPoisson

theorem conditionedObservationLaw_eq_of_eqOn {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {E : Set Ω} (hE : MeasurableSet E) (hMass : μ E ≠ 0)
    {F G : Ω → X} (hF : Measurable F) (hG : Measurable G) (h : EqOn F G E) :
    conditionedObservationLaw μ hF E = conditionedObservationLaw μ hG E := by
  apply ProbabilityMeasure.toMeasure_injective
  rw [conditionedObservationLaw_toMeasure_of_ne_zero μ hF hMass,
    conditionedObservationLaw_toMeasure_of_ne_zero μ hG hMass]
  exact Measure.map_congr (ProbabilityTheory.ae_cond_of_forall_mem hE h)

set_option maxHeartbeats 5900000 in
theorem tendsto_conditionedObservationLaw_readout_of_ae_eventually_mem_iff
    {Ω X Y : Type*} [MeasurableSpace Ω] [MeasurableSpace X] [TopologicalSpace X]
    [MeasurableSpace Y] [TopologicalSpace Y] [BorelSpace Y]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {F : ℕ → Ω → X} {G : Ω → X}
    (hF : ∀ n, Measurable (F n)) (hG : Measurable G) {E : ℕ → Set Ω} {D : Set Ω}
    (hE : ∀ n, MeasurableSet (E n)) (hD : MeasurableSet D)
    (hMass : ∀ᶠ n in atTop, μ (E n) ≠ 0) (hPos : 0 < μ.real D)
    (H : X → Y) (hH : Measurable H) (y₀ : Y)
    (hCont : ∀ᵐ x ∂μ, x ∈ D → ContinuousAt H (G x))
    (hAS : ∀ᵐ x ∂μ, Tendsto (fun n ↦ F n x) atTop (𝓝 (G x)) ∧
      ∀ᶠ n in atTop, x ∈ E n ↔ x ∈ D) :
    Tendsto (fun n ↦ conditionedObservationLaw μ (hH.comp (hF n)) (E n)) atTop
      (𝓝 (conditionedObservationLaw μ (hH.comp hG) D)) := by
  let f n := (E n).piecewise (H ∘ F n) (fun _ ↦ y₀)
  let g := D.piecewise (H ∘ G) (fun _ ↦ y₀)
  have hf n : Measurable (f n) := (hH.comp (hF n)).piecewise (hE n) measurable_const
  have hg : Measurable g := (hH.comp hG).piecewise hD measurable_const
  have hPath : ∀ᵐ x ∂μ, Tendsto (fun n ↦ f n x) atTop (𝓝 (g x)) ∧
      ∀ᶠ n in atTop, x ∈ E n ↔ x ∈ D := by
    filter_upwards [hAS, hCont] with x hx hc
    refine ⟨?_, hx.2⟩
    by_cases h : x ∈ D
    · rw [show g x = H (G x) from piecewise_eq_of_mem D (H ∘ G) _ h]
      apply ((hc h).tendsto.comp hx.1).congr'
      filter_upwards [hx.2] with n hn
      exact (piecewise_eq_of_mem (E n) (H ∘ F n) _ (hn.mpr h)).symm
    · rw [show g x = y₀ from piecewise_eq_of_notMem D (H ∘ G) _ h]
      apply (tendsto_const_nhds (x := y₀)).congr'
      filter_upwards [hx.2] with n hn
      exact (piecewise_eq_of_notMem (E n) (H ∘ F n) (fun _ : Ω ↦ y₀) (h ∘ hn.mp)).symm
  have hLim := tendsto_conditionedObservationLaw_of_ae_eventually_mem_iff μ hf hg hE hD hPos hPath
  have hPD : μ D ≠ 0 := fun h ↦ hPos.ne' (by simp [measureReal_def, h])
  have hTarget := conditionedObservationLaw_eq_of_eqOn μ hD hPD hg (hH.comp hG)
    (fun _ hx ↦ piecewise_eq_of_mem D (H ∘ G) _ hx)
  rw [hTarget] at hLim
  apply hLim.congr'
  filter_upwards [hMass] with n hn
  exact conditionedObservationLaw_eq_of_eqOn μ (hE n) hn (hf n) (hH.comp (hF n))
    (fun _ hx ↦ piecewise_eq_of_mem (E n) (H ∘ F n) _ hx)

end NHBandPoisson
