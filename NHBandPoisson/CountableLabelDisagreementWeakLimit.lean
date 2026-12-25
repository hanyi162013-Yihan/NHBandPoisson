module

public import NHBandPoisson.CountableRareEventExtraction
public import NHBandPoisson.WeakObservationLawStability

/-! Countably many discrete observations can be retained alongside
an almost surely convergent state if each disagreement probability vanishes. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Set TopologicalSpace
open scoped Topology

namespace NHBandPoisson

set_option maxHeartbeats 6000000 in
theorem tendsto_observationLaw_of_ae_first_and_countableLabelDisagreement
    {Ω X J K : Type*} [MeasurableSpace Ω] [TopologicalSpace X] [MeasurableSpace X]
    [TopologicalSpace K] [DiscreteTopology K] [MeasurableSpace K] [Countable J]
    [BorelSpace (X × (J → K))]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    {F : ℕ → Ω → X} {G : Ω → X} (hF : ∀ n, Measurable (F n)) (hG : Measurable G)
    {U : ℕ → Ω → J → K} {V : Ω → J → K} (hU : ∀ n, Measurable (U n)) (hV : Measurable V)
    (hAS : ∀ᵐ x ∂μ, Tendsto (fun n ↦ F n x) atTop (𝓝 (G x)))
    (hBad : ∀ j, Tendsto (fun n ↦ μ.real {x | U n x j ≠ V x j}) atTop (𝓝 0)) :
    Tendsto (fun n ↦ observationLaw μ ((hF n).prodMk (hU n))) atTop
      (𝓝 (observationLaw μ (hG.prodMk hV))) := by
  let : Encodable J := Encodable.ofCountable J
  apply tendsto_of_subseq_tendsto
  intro s hs
  let E (i n : ℕ) : Set Ω :=
    match Encodable.decode (α := J) i with
    | none => ∅
    | some j => {x | U (s n) x j ≠ V x j}
  have hE i : Tendsto (fun n ↦ μ.real (E i n)) atTop (𝓝 0) := by
    cases he : Encodable.decode (α := J) i with
    | none => simpa only [E, he, measureReal_empty] using (tendsto_const_nhds (x := (0 : ℝ)))
    | some j =>
      simp only [E, he]
      change Tendsto ((fun n ↦ μ.real {x | U n x j ≠ V x j}) ∘ s) atTop (𝓝 0)
      exact (hBad j).comp hs
  obtain ⟨t, ht, hAvoid⟩ := exists_strictMono_ae_eventually_avoids_countable_events μ E hE
  refine ⟨t, tendsto_observationLaw_of_ae_tendsto μ
    (fun n ↦ (hF (s (t n))).prodMk (hU (s (t n)))) (hG.prodMk hV) ?_⟩
  filter_upwards [hAS, hAvoid] with x hX hLabel
  refine (hX.comp (hs.comp ht.tendsto_atTop)).prodMk_nhds (tendsto_pi_nhds.mpr fun j ↦ ?_)
  have h := hLabel (Encodable.encode j)
  simp only [E, Encodable.encodek, mem_ofPred_eq, not_not] at h
  rw [nhds_discrete K, tendsto_pure]
  exact h

end NHBandPoisson
