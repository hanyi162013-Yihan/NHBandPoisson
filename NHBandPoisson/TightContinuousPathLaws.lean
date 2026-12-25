module

public import NHBandPoisson.AlmostSureObservationLawComparison
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.UnitInterval

/-! A weakly convergent family of continuous path laws concentrates
on compact sets, where the paths are uniformly bounded and equicontinuous. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped Topology ENNReal

namespace NHBandPoisson

theorem exists_path_modulus_on_compact {K : Set C(unitInterval, ℝ)} (hK : IsCompact K)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > (0:ℝ), ∀ f ∈ K, ∀ s t : unitInterval, |(s:ℝ)-(t:ℝ)| < δ → |f s-f t| < ε := by
  let T : Set (C(unitInterval, ℝ) × unitInterval) := K ×ˢ univ
  have hT : IsCompact T := hK.prod isCompact_univ
  let A (p : C(unitInterval, ℝ) × unitInterval) := p.1 p.2
  have hA : Continuous A := continuous_fst.eval continuous_snd
  obtain ⟨δ,hδ,hU⟩ := Metric.uniformContinuousOn_iff.mp
    (hT.uniformContinuousOn_of_continuous hA.continuousOn) ε hε
  refine ⟨δ,hδ,fun f hf s t hst ↦ ?_⟩
  have hD : dist (f,s) (f,t) < δ := by
    rw [Prod.dist_eq,dist_self,max_eq_right dist_nonneg]
    exact hst
  have h := hU (f,s) (show (f,s) ∈ T from ⟨hf,mem_univ _⟩)
    (f,t) (show (f,t) ∈ T from ⟨hf,mem_univ _⟩) hD
  change dist (f s) (f t) < ε at h
  rwa [Real.dist_eq] at h

theorem isCompact_pathCoordinateUnion {J : Type*} [Finite J]
    {K : Set (J → C(unitInterval, ℝ))} (hK : IsCompact K) :
    IsCompact (⋃ j : J, (fun g : J → C(unitInterval, ℝ) ↦ g j) '' K) :=
  isCompact_iUnion fun j ↦ hK.image (continuous_apply j)

set_option maxHeartbeats 8000000 in
theorem tendsto_measureReal_of_ae_eventually_avoids_on_tight_paths
    {Ω J : Type*} [MeasurableSpace Ω] [Fintype J] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (G : ℕ → Ω → J → C(unitInterval, ℝ)) (hG : ∀ n, Measurable (G n))
    {Q : ProbabilityMeasure (J → C(unitInterval, ℝ))}
    (hLaw : Tendsto (fun n ↦ observationLaw μ (hG n)) atTop (𝓝 Q))
    (B : ℕ → Set Ω) (hB : ∀ n, MeasurableSet (B n))
    (hAvoid : ∀ K : Set (J → C(unitInterval, ℝ)), IsCompact K →
      ∀ᵐ p ∂μ, ∀ᶠ n in atTop, G n p ∈ K → p ∉ B n) :
    Tendsto (fun n ↦ μ.real (B n)) atTop (𝓝 0) := by
  let S := range (fun n ↦ observationLaw μ (hG n))
  have hS : IsCompact (closure S) := by
    have h := hLaw.isCompact_insert_range
    exact h.of_isClosed_subset isClosed_closure
      (closure_minimal (subset_insert _ _) h.isClosed)
  have hTight := isTightMeasureSet_of_isCompact_closure hS
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le] at hTight
  apply Metric.tendsto_nhds.mpr
  intro η hη
  let η' := ENNReal.ofReal (η/2)
  have hη' : 0 < η' := ENNReal.ofReal_pos.mpr (half_pos hη)
  obtain ⟨K,hK,hMass⟩ := hTight η' hη'
  have hTail (n : ℕ) : μ.real ((G n) ⁻¹' Kᶜ) ≤ η/2 := by
    have hh := hMass (μ.map (G n)) ⟨observationLaw μ (hG n),mem_range_self n,rfl⟩
    rw [Measure.map_apply (hG n) hK.isClosed.measurableSet.compl] at hh
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hh
    rwa [ENNReal.toReal_ofReal (half_pos hη).le] at h
  let H (n : ℕ) := B n ∩ (G n) ⁻¹' K

  have hSmall : Tendsto (fun n ↦ μ.real (H n)) atTop (𝓝 0) := by
    apply tendsto_measureReal_zero_of_ae_eventually_notMem μ
      (fun n ↦ (hB n).inter ((hG n) hK.isClosed.measurableSet))
    exact (hAvoid K hK).mono fun _ hp ↦ hp.mono fun _ hn h ↦ hn h.2 h.1
  filter_upwards [hSmall.eventually (gt_mem_nhds (half_pos hη))] with n hn
  change dist (μ.real (B n)) 0 < η
  rw [Real.dist_eq,sub_zero,abs_of_nonneg measureReal_nonneg]
  have hSub : B n ⊆ H n ∪ (G n) ⁻¹' Kᶜ := by
    intro p hp
    by_cases hk : G n p ∈ K
    · exact Or.inl ⟨hp,hk⟩
    · exact Or.inr hk
  refine (measureReal_mono hSub).trans_lt ((measureReal_union_le (H n) ((G n) ⁻¹' Kᶜ)).trans_lt ?_)
  linarith [hTail n]

end NHBandPoisson
