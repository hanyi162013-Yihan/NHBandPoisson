module

public import NHBandPoisson.ConditionedObservationContinuousReadout

/-! Exact marginals transfer convergence of event masses and of
conditioned readouts from an almost-sure coupling. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped Topology

namespace NHBandPoisson

theorem tendsto_measureReal_of_coupled_eventually_mem_iff
    {Ω Y : Type*} {X : ℕ → Type*} [MeasurableSpace Ω] [MeasurableSpace Y] [∀ n, MeasurableSpace (X n)]
    (P : Measure Ω) [IsFiniteMeasure P] (μ : ∀ n, Measure (X n)) (ν : Measure Y)
    {π : ∀ n, Ω → X n} {τ : Ω → Y}
    (hπ : ∀ n, MeasurePreserving (π n) P (μ n)) (hτ : MeasurePreserving τ P ν)
    {E : ∀ n, Set (X n)} {D : Set Y} (hE : ∀ n, MeasurableSet (E n)) (hD : MeasurableSet D)
    (hAS : ∀ᵐ p ∂P, ∀ᶠ n in atTop, π n p ∈ E n ↔ τ p ∈ D) :
    Tendsto (fun n ↦ (μ n).real (E n)) atTop (𝓝 (ν.real D)) := by
  have hU n : P.real (π n ⁻¹' E n) = (μ n).real (E n) := by
    rw [← map_measureReal_apply (hπ n).measurable (hE n), (hπ n).map_eq]
  have hV : P.real (τ ⁻¹' D) = ν.real D := by
    rw [← map_measureReal_apply hτ.measurable hD, hτ.map_eq]
  have h := tendsto_setIntegral_of_ae_eventually_mem_iff P (fun _ ↦ measurable_const (a := (1 : ℝ)))
    (fun n ↦ (hπ n).measurable (hE n)) (hτ.measurable hD) zero_le_one (fun _ _ ↦ by simp)
    (hAS.mono fun p hp ↦ ⟨tendsto_const_nhds (x := (1 : ℝ)), hp⟩)
  simpa only [setIntegral_const, smul_eq_mul, mul_one, hU, hV] using h

set_option maxHeartbeats 8800000 in
theorem tendsto_conditionedObservationLaw_readout_of_measurePreserving_coupling
    {Ω Y Z Z' : Type*} {X : ℕ → Type*} [MeasurableSpace Ω] [MeasurableSpace Y] [∀ n, MeasurableSpace (X n)]
    [TopologicalSpace Z] [MeasurableSpace Z] [TopologicalSpace Z'] [MeasurableSpace Z'] [BorelSpace Z']
    (P : Measure Ω) [IsProbabilityMeasure P]
    (μ : ∀ n, Measure (X n)) [∀ n, IsProbabilityMeasure (μ n)] (ν : Measure Y) [IsProbabilityMeasure ν]
    {π : ∀ n, Ω → X n} {τ : Ω → Y}
    (hπ : ∀ n, MeasurePreserving (π n) P (μ n)) (hτ : MeasurePreserving τ P ν)
    {F : ∀ n, X n → Z} {G : Y → Z} (hF : ∀ n, Measurable (F n)) (hG : Measurable G)
    {E : ∀ n, Set (X n)} {D : Set Y} (hE : ∀ n, MeasurableSet (E n)) (hD : MeasurableSet D)
    (hPos : 0 < ν.real D) {H : Z → Z'} (hH : Measurable H) (y₀ : Z')
    (hCont : ∀ᵐ p ∂ν, p ∈ D → ContinuousAt H (G p))
    (hAS : ∀ᵐ p ∂P, Tendsto (fun n ↦ F n (π n p)) atTop (𝓝 (G (τ p))) ∧
      ∀ᶠ n in atTop, π n p ∈ E n ↔ τ p ∈ D) :
    Tendsto (fun n ↦ (μ n).real (E n)) atTop (𝓝 (ν.real D)) ∧
      (∀ᶠ n in atTop, 0 < (μ n).real (E n)) ∧
      Tendsto (fun n ↦ conditionedObservationLaw (μ n) (hH.comp (hF n)) (E n)) atTop
        (𝓝 (conditionedObservationLaw ν (hH.comp hG) D)) := by
  have hProb := tendsto_measureReal_of_coupled_eventually_mem_iff P μ ν hπ hτ hE hD (hAS.mono fun _ h ↦ h.2)
  have hEv : ∀ᶠ n in atTop, 0 < (μ n).real (E n) := hProb.eventually (Ioi_mem_nhds hPos)
  refine ⟨hProb, hEv, ?_⟩
  let U n := π n ⁻¹' E n
  let V := τ ⁻¹' D
  have hU n : MeasurableSet (U n) := (hπ n).measurable (hE n)
  have hV : MeasurableSet V := hτ.measurable hD
  have hPV : 0 < P.real V := by
    change 0 < P.real (τ ⁻¹' D)
    rw [← map_measureReal_apply hτ.measurable hD, hτ.map_eq]
    exact hPos
  have hPU : ∀ᶠ n in atTop, P (U n) ≠ 0 := by
    filter_upwards [hEv] with n hn
    change P (π n ⁻¹' E n) ≠ 0
    rw [← Measure.map_apply (hπ n).measurable (hE n), (hπ n).map_eq]
    exact fun hz ↦ hn.ne' (by simp [measureReal_def, hz])
  have hLim := tendsto_conditionedObservationLaw_readout_of_ae_eventually_mem_iff P
    (fun n ↦ (hF n).comp (hπ n).measurable) (hG.comp hτ.measurable)
    hU hV hPU hPV H hH y₀ (hτ.quasiMeasurePreserving.ae hCont) hAS
  have hSource n := conditionedObservationLaw_comp_of_measurePreserving (hπ n) (hH.comp (hF n)) (hE n)
  have hTarget := conditionedObservationLaw_comp_of_measurePreserving hτ (hH.comp hG) hD
  simpa only [U, V, hSource, hTarget] using hLim

end NHBandPoisson
