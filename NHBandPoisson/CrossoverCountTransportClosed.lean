module

public import NHBandPoisson.CrossoverCountVectorTransport
public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
public import Mathlib.MeasureTheory.Measure.Prokhorov

/-! A coupling cost bound is closed under weak convergence of count laws. -/

@[expose] public noncomputable section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace NHBandPoisson

variable {I : Type*} [Fintype I]
local notation "V" => I → ℕ

theorem exists_crossoverCountTransport_of_tendsto
    (μ : ℕ → ProbabilityMeasure V) (ν ρ : ProbabilityMeasure V)
    (hWeak : Tendsto μ atTop (𝓝 ν)) {E : ℝ≥0∞}
    (hCouple : ∀ᶠ n in atTop, ∃ Γ : Measure (V × V),
      Γ.map Prod.fst = (μ n : Measure V) ∧ Γ.map Prod.snd = (ρ : Measure V) ∧
        (∫⁻ p, crossoverCountTransportCost p ∂Γ) ≤ E) :
    ∃ Γ : Measure (V × V), Γ.map Prod.fst = (ν : Measure V) ∧ Γ.map Prod.snd = (ρ : Measure V) ∧
      (∫⁻ p, crossoverCountTransportCost p ∂Γ) ≤ E := by
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.mp hCouple
  let L (n : ℕ) := μ (n + n₀)
  have hL : Tendsto L atTop (𝓝 ν) := hWeak.comp (tendsto_add_atTop_nat n₀)
  have hC (n : ℕ) := hn₀ (n + n₀) (Nat.le_add_left n₀ n)
  choose K hK₁ hK₂ hKE using hC
  have hProb (n : ℕ) : IsProbabilityMeasure (K n) :=
    (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).mp
      (by rw [hK₁]; infer_instance)
  let G (n : ℕ) : ProbabilityMeasure (V × V) := ⟨K n, hProb n⟩
  have hLeftCompact : IsCompact (closure (Set.range L)) :=
    hL.isCompact_insert_range.closure_of_subset (Set.subset_insert _ _)
  have hLeftTight := isTightMeasureSet_of_isCompact_closure hLeftCompact
  have hRightTight := isTightMeasureSet_of_isCompact_closure
    (isCompact_singleton (x := ρ)).closure
  have hTight : IsTightMeasureSet {((γ : ProbabilityMeasure (V × V)) : Measure (V × V)) |
      γ ∈ Set.range G} := by
    refine isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mpr fun α hα ↦ ?_
    have hα₂ : 0 < α / 2 := ENNReal.div_pos hα.ne' (by simp)
    obtain ⟨F, hFc, hF⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp hLeftTight (α / 2) hα₂
    obtain ⟨H, hHc, hH⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp hRightTight (α / 2) hα₂
    refine ⟨F ×ˢ H, hFc.prod hHc, ?_⟩
    rintro _ ⟨γ, ⟨n, rfl⟩, rfl⟩
    have hComp : (F ×ˢ H)ᶜ = Prod.fst ⁻¹' Fᶜ ∪ Prod.snd ⁻¹' Hᶜ := by
      ext p
      change ¬(p.1 ∈ F ∧ p.2 ∈ H) ↔ p.1 ∉ F ∨ p.2 ∉ H
      exact not_and_or
    have hF' : (L n : Measure V) Fᶜ ≤ α / 2 := hF _ ⟨L n, ⟨n, rfl⟩, rfl⟩
    have hH' : (ρ : Measure V) Hᶜ ≤ α / 2 := hH _ ⟨ρ, rfl, rfl⟩
    change K n (F ×ˢ H)ᶜ ≤ α
    rw [hComp]
    refine (measure_union_le _ _).trans ?_
    rw [← Measure.map_apply measurable_fst hFc.isClosed.measurableSet.compl, hK₁,
      ← Measure.map_apply measurable_snd hHc.isClosed.measurableSet.compl, hK₂]
    exact (add_le_add hF' hH').trans_eq (ENNReal.add_halves α)
  have hCompact := isCompact_closure_of_isTightMeasureSet hTight
  obtain ⟨γ, _, s, hs, hSub⟩ := hCompact.tendsto_subseq (fun n ↦ subset_closure (mem_range_self n))
  let fst (γ₀ : ProbabilityMeasure (V × V)) := ProbabilityMeasure.map γ₀ Prod.fst
  let snd (γ₀ : ProbabilityMeasure (V × V)) := ProbabilityMeasure.map γ₀ Prod.snd
  have hf : Continuous fst := ProbabilityMeasure.continuous_map continuous_fst
  have hg : Continuous snd := ProbabilityMeasure.continuous_map continuous_snd
  have hfst (n : ℕ) : fst (G n) = L n := Subtype.ext (hK₁ n)
  have hsnd (n : ℕ) : snd (G n) = ρ := Subtype.ext (hK₂ n)
  have hfstLim : fst γ = ν := by
    apply tendsto_nhds_unique (f := fun n ↦ fst (G (s n))) (hf.continuousAt.tendsto.comp hSub)
    rw [show (fun n ↦ fst (G (s n))) = L ∘ s from funext fun n ↦ hfst (s n)]
    exact hL.comp hs.tendsto_atTop
  have hsndLim : snd γ = ρ := by
    apply tendsto_nhds_unique (f := fun n ↦ snd (G (s n))) (hg.continuousAt.tendsto.comp hSub)
    simpa only [hsnd] using (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ ρ) atTop (𝓝 ρ))
  refine ⟨γ, congrArg Subtype.val hfstLim, congrArg Subtype.val hsndLim, ?_⟩
  have hcont : Continuous (fun p : V × V ↦ crossoverCountVectorCost p.1 p.2) := continuous_of_discreteTopology
  have hNonneg : 0 ≤ (fun p : V × V ↦ crossoverCountVectorCost p.1 p.2) :=
    fun p ↦ crossoverCountVectorCost_nonneg p.1 p.2
  have hLower := lintegral_le_liminf_lintegral_of_forall_isOpen_measure_le_liminf_measure
    hcont hNonneg (fun _ hO ↦ ProbabilityMeasure.le_liminf_measure_open_of_tendsto hSub hO)
  refine hLower.trans ?_
  exact Filter.liminf_le_of_frequently_le (Frequently.of_forall fun n ↦ hKE (s n))

end NHBandPoisson
