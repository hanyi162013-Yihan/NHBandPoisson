module

public import NHBandPoisson.DiscreteObservationMismatch

/-! Exact eventual label agreement on a coupling transfers uniform
event probabilities and weak limits after conditioning on the labels. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal Topology symmDiff

namespace NHBandPoisson

variable {S X K Y : Type*} {A : ℕ → Type*}
  [MeasurableSpace S] [MeasurableSpace Y] [∀ n, MeasurableSpace (A n)]
  [MeasurableSpace K] [Countable K] [DiscreteMeasurableSpace K]

theorem tendstoUniformly_labelLaw_of_ae_eventually_eq
    (P : Measure S) [IsProbabilityMeasure P]
    (μ : ∀ n, Measure (A n)) (ν : Measure Y)
    {π : ∀ n, S → A n} {τ : S → Y}
    (hπ : ∀ n, MeasurePreserving (π n) P (μ n)) (hτ : MeasurePreserving τ P ν)
    {U : ∀ n, A n → K} {V : Y → K} (hU : ∀ n, Measurable (U n)) (hV : Measurable V)
    (hEq : ∀ᵐ p ∂P, ∀ᶠ n in atTop, U n (π n p) = V (τ p)) :
    TendstoUniformly (fun n E ↦ ((μ n).map (U n)).real E) (fun E ↦ (ν.map V).real E) atTop := by
  have hDiff : Tendsto (fun n ↦ P.real {p | U n (π n p) ≠ V (τ p)}) atTop (𝓝 0) := by
    apply tendsto_measureReal_zero_of_ae_eventually_notMem P
    · intro n
      exact (measurableSet_eq_fun ((hU n).comp (hπ n).measurable) (hV.comp hτ.measurable)).compl
    · exact hEq.mono fun _ hp ↦ hp.mono fun _ hn ↦ not_not.mpr hn
  apply Metric.tendstoUniformly_iff.mpr
  intro ε hε
  filter_upwards [hDiff.eventually (gt_mem_nhds hε)] with n hn E
  have hE : MeasurableSet E := E.to_countable.measurableSet
  let U' := π n ⁻¹' (U n ⁻¹' E)
  let V' := τ ⁻¹' (V ⁻¹' E)
  have hUM : MeasurableSet U' := (hπ n).measurable (hU n hE)
  have hVM : MeasurableSet V' := hτ.measurable (hV hE)
  have he : U' ∆ V' ⊆ {p | U n (π n p) ≠ V (τ p)} := by
    intro p hp he
    change p ∈ U' ∆ V' at hp
    have hmem : p ∈ U' ↔ p ∈ V' := by
      change U n (π n p) ∈ E ↔ V (τ p) ∈ E
      rw [he]
    simp [Set.mem_symmDiff, hmem] at hp
  have hSource : ((μ n).map (U n)).real E = P.real U' := by
    change (((μ n).map (U n)) E).toReal = (P U').toReal
    rw [Measure.map_apply (hU n) hE, ← Measure.map_apply (hπ n).measurable (hU n hE), (hπ n).map_eq]
  have hTarget : (ν.map V).real E = P.real V' := by
    change ((ν.map V) E).toReal = (P V').toReal
    rw [Measure.map_apply hV hE, ← Measure.map_apply hτ.measurable (hV hE), hτ.map_eq]
  rw [Real.dist_eq, hSource, hTarget, abs_sub_comm]
  exact ((abs_measureReal_sub_le_measureReal_symmDiff hUM.nullMeasurableSet hVM.nullMeasurableSet).trans
    (measureReal_mono (μ := P) he)).trans_lt hn

variable [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
  [TopologicalSpace K] [BorelSpace K] [DiscreteTopology K] [BorelSpace (X × K)]

theorem tendsto_conditionedObservation_with_discreteLabel_of_coupling
    (P : Measure S) [IsProbabilityMeasure P]
    (μ : ∀ n, Measure (A n)) [∀ n, IsProbabilityMeasure (μ n)] (ν : Measure Y) [IsProbabilityMeasure ν]
    {π : ∀ n, S → A n} {τ : S → Y}
    (hπ : ∀ n, MeasurePreserving (π n) P (μ n)) (hτ : MeasurePreserving τ P ν)
    {F : ∀ n, A n → X} {G : Y → X} (hF : ∀ n, Measurable (F n)) (hG : Measurable G)
    {U : ∀ n, A n → K} {V : Y → K} (hU : ∀ n, Measurable (U n)) (hV : Measurable V)
    (hAS : ∀ᵐ p ∂P, Tendsto (fun n ↦ F n (π n p)) atTop (𝓝 (G (τ p))) ∧
      ∀ᶠ n in atTop, U n (π n p) = V (τ p))
    (C : Set K) (hPos : 0 < ν.real (V ⁻¹' C)) :
    (∀ᶠ n in atTop, 0 < (μ n).real (U n ⁻¹' C)) ∧
      Tendsto (fun n ↦ conditionedObservationLaw (μ n) ((hF n).prodMk (hU n)) (U n ⁻¹' C)) atTop
        (𝓝 (conditionedObservationLaw ν (hG.prodMk hV) (V ⁻¹' C))) := by
  have hC : MeasurableSet C := C.to_countable.measurableSet
  have hMass := (Metric.tendstoUniformly_iff.mp
    (tendstoUniformly_labelLaw_of_ae_eventually_eq P μ ν hπ hτ hU hV (hAS.mono fun _ h ↦ h.2))
    _ hPos).mono fun n hn ↦ hn C
  refine ⟨?_, ?_⟩
  · filter_upwards [hMass] with n hn
    have hM : ((μ n).map (U n)).real C = (μ n).real (U n ⁻¹' C) := by
      rw [measureReal_def, Measure.map_apply (hU n) hC]
      rfl
    have hV' : (ν.map V).real C = ν.real (V ⁻¹' C) := by
      rw [measureReal_def, Measure.map_apply hV hC]
      rfl
    rw [Real.dist_eq, hM, hV'] at hn
    linarith only [(abs_lt.mp hn).2]
  · let E n := π n ⁻¹' (U n ⁻¹' C)
    let D := τ ⁻¹' (V ⁻¹' C)
    have hE n : MeasurableSet (E n) := (hπ n).measurable (hU n hC)
    have hD : MeasurableSet D := hτ.measurable (hV hC)
    have hPD : 0 < P.real D := by
      change 0 < (P (τ ⁻¹' (V ⁻¹' C))).toReal
      rw [← Measure.map_apply hτ.measurable (hV hC), hτ.map_eq]
      exact hPos
    have hJoint : ∀ᵐ p ∂P,
        Tendsto (fun n ↦ (F n (π n p), U n (π n p))) atTop (𝓝 (G (τ p), V (τ p))) ∧
          ∀ᶠ n in atTop, p ∈ E n ↔ p ∈ D := by
      filter_upwards [hAS] with p hp
      exact ⟨hp.1.prodMk_nhds (tendsto_const_nhds.congr' (hp.2.mono fun _ he ↦ he.symm)),
        hp.2.mono fun n he ↦ show U n (π n p) ∈ C ↔ V (τ p) ∈ C by rw [he]⟩
    have hCond := tendsto_conditionedObservationLaw_of_ae_eventually_mem_iff P
      (fun n ↦ ((hF n).prodMk (hU n)).comp (hπ n).measurable)
      ((hG.prodMk hV).comp hτ.measurable) hE hD hPD hJoint
    have hA n := conditionedObservationLaw_comp_of_measurePreserving (hπ n)
      ((hF n).prodMk (hU n)) (hU n hC)
    have hZ := conditionedObservationLaw_comp_of_measurePreserving hτ (hG.prodMk hV) (hV hC)
    simpa only [E, D, hA, hZ] using hCond

end NHBandPoisson
