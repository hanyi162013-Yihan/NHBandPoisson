module

public import NHBandPoisson.WindowStateCellCoverage
public import NHBandPoisson.PlanarVagueBorelMass

/-! A count-vector error gives a coupling of the original labeled
point source with a Poisson restriction, with spatial matching
inside cells. -/

@[expose] public section

open MeasureTheory Set Filter
open scoped ENNReal

namespace NHBandPoisson

open FinitePlanarPoisson PlanarVagueMeasure

/-- A coupling that preserves the original source law and the
Poisson state law of the window. With probability at least
`1-ε` the two labeled configurations match within distance `r`. -/
def FiniteWindowPoissonMatching {Ω J : Type*} [MeasurableSpace Ω] [Fintype J]
    (μ : Measure Ω) (X : Ω → J → ℂ) (U : Set ℂ) (r ε : ℝ) : Prop :=
  ∃ γ : Measure (Ω × State),
    γ.map Prod.fst = μ ∧ γ.map Prod.snd = stateLaw ((volume : Measure ℂ).restrict U) ∧
      1 - ε ≤ γ.real {p | MatchesWithin r (windowState U (X p.1)) p.2}

theorem FiniteWindowPoissonMatching.mono {Ω J : Type*} [MeasurableSpace Ω] [Fintype J]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → J → ℂ} {U : Set ℂ}
    {r r' ε ε' : ℝ} (h : FiniteWindowPoissonMatching μ X U r ε)
    (hr : r ≤ r') (hε : ε ≤ ε') :
    FiniteWindowPoissonMatching μ X U r' ε' := by
  obtain ⟨γ,h₁,h₂,hProb⟩ := h
  have : IsProbabilityMeasure γ := (Measure.isProbabilityMeasure_map_iff
    measurable_fst.aemeasurable).mp (h₁.symm ▸ inferInstanceAs (IsProbabilityMeasure μ))
  refine ⟨γ,h₁,h₂,(sub_le_sub_left hε 1).trans (hProb.trans (measureReal_mono ?_))⟩
  rintro p ⟨e,he⟩
  exact ⟨e,fun j ↦ (he j).trans hr⟩

set_option maxHeartbeats 1800000 in
theorem exists_windowPoissonMatchingCoupling_of_counts
    {Ω Ω' I J : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] [Fintype I] [Fintype J]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {X : Ω → J → ℂ} (hX : Measurable X)
    {U : Set ℂ} (hU : MeasurableSet U) (hUb : Bornology.IsBounded U)
    (ν : Measure Ω') [IsProbabilityMeasure ν] {q : Ω' → State} (hq : Measurable q)
    (hTarget : ν.map (configuration ∘ q) = (windowLaw U hUb : Measure PlanarVagueMeasure))
    {B : I → Set ℂ} (hB : ∀ i, MeasurableSet (B i)) (hSub : ∀ i, B i ⊆ U)
    (hDis : Pairwise fun i j ↦ Disjoint (B i) (B j))
    (hCover : (⋃ i,B i) =ᵐ[(volume : Measure ℂ)] U)
    (hAvoid : ∀ᵐ ω ∂μ, finitePointWindowCount (X ω) (U \ ⋃ i,B i) = 0)
    {r : ℝ} (hDiam : ∀ i x y, x ∈ B i → y ∈ B i → ‖x-y‖ ≤ r)
    {ε : ℝ} (hVar : ∀ S : Set (I → ℕ),
      |(μ.map (fun ω i ↦ finitePointWindowCount (X ω) (B i))).real S -
        (PlanarPoissonSample.borelWindowCountVectorLaw B).real S| ≤ ε) :
    ∃ γ : Measure (Ω × Ω'), γ.map Prod.fst = μ ∧ γ.map Prod.snd = ν ∧
      1 - ε ≤ γ.real {a | MatchesWithin r (windowState U (X a.1)) (q a.2)} := by
  let ρ := (volume : Measure ℂ).restrict U
  have : IsFiniteMeasure ρ := ⟨by
    unfold ρ
    rw [Measure.restrict_apply_univ]
    exact boundedWindow_volume_lt_top hUb⟩
  let p (ω : Ω) := windowState U (X ω)
  let Q := ⋃ i,B i
  have hQ : MeasurableSet Q := MeasurableSet.iUnion hB
  have hP : ∀ᵐ ω ∂μ, ∀ j ∈ Finset.range (p ω).1, ∃ i,(p ω).2 j∈B i :=
    ae_windowState_marks_covered_of_count_zero μ X hU hQ hAvoid
  have hρQ : ρ Qᶜ = 0 := by
    unfold ρ
    rw [Measure.restrict_apply hQ.compl,inter_comm]
    exact (ae_eq_set.mp hCover).2
  have hSupport : ∀ᵐ a ∂stateLaw ρ, (configuration a).measure Qᶜ = 0 := by
    filter_upwards [ae_stateLaw_activeMarks_mem ρ hρQ] with a ha
    rw [measure_configuration,Measure.finsetSum_apply]
    apply Finset.sum_eq_zero
    intro j hj
    rw [Measure.dirac_apply' _ hQ.compl]
    exact Set.indicator_of_notMem (show a.2 j ∉ Qᶜ from not_not_intro (ha j hj)) _
  have hSupportLaw : ∀ᵐ a ∂(windowLaw U hUb : Measure PlanarVagueMeasure), a.measure Qᶜ = 0 :=
    (ae_map_iff continuous_configuration.measurable.aemeasurable
      (measurable_borelMass hQ.compl (measurableSet_singleton (0:ℝ≥0∞)))).mpr hSupport
  have hY : ∀ᵐ y ∂ν, ∀ j ∈ Finset.range (q y).1, ∃ i,(q y).2 j∈B i := by
    have h := ae_of_ae_map (continuous_configuration.measurable.comp hq).aemeasurable
      (hTarget.symm ▸ hSupportLaw)
    filter_upwards [h] with y hy j hj
    exact Set.mem_iUnion.mp (activeMarks_mem_of_compl_measure_zero (q y) hy j hj)
  have hp : Measurable p := (measurable_windowState hU).comp hX
  have hCap (ω : Ω) : (p ω).1 ≤ Fintype.card J := by
    change (windowState U (X ω)).1 ≤ _
    rw [windowState_count]
    exact finitePointWindowCount_le_card _ _
  have hBb (i : I) : Bornology.IsBounded (B i) := hUb.subset (hSub i)
  refine exists_pointStateMatchingCoupling_of_counts hp hq (Fintype.card J) hCap
    hB hBb hDis hP hY hDiam ?_
  intro S
  have hSource : (borelWindowCountVector B ∘ configuration ∘ p) =
      (fun ω i ↦ finitePointWindowCount (X ω) (B i)) :=
    funext fun ω ↦ borelWindowCountVector_windowState hB hU hSub (X ω)
  rw [hSource, ← Measure.map_map (measurable_borelWindowCountVector hB hBb)
    (continuous_configuration.measurable.comp hq), hTarget,
    PlanarPoissonSample.map_windowLaw_borelWindowCountVector hB hU hUb hSub]
  exact hVar S

theorem finiteWindowPoissonMatching_of_counts
    {Ω I J : Type*} [MeasurableSpace Ω] [Fintype I] [Fintype J]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {X : Ω → J → ℂ} (hX : Measurable X)
    {U : Set ℂ} (hU : MeasurableSet U) (hUb : Bornology.IsBounded U)
    {B : I → Set ℂ} (hB : ∀ i, MeasurableSet (B i)) (hSub : ∀ i, B i ⊆ U)
    (hDis : Pairwise fun i j ↦ Disjoint (B i) (B j))
    (hCover : (⋃ i,B i) =ᵐ[(volume : Measure ℂ)] U)
    (hAvoid : ∀ᵐ ω ∂μ, finitePointWindowCount (X ω) (U \ ⋃ i,B i) = 0)
    {r : ℝ} (hDiam : ∀ i x y, x ∈ B i → y ∈ B i → ‖x-y‖ ≤ r)
    {ε : ℝ} (hVar : ∀ S : Set (I → ℕ),
      |(μ.map (fun ω i ↦ finitePointWindowCount (X ω) (B i))).real S -
        (PlanarPoissonSample.borelWindowCountVectorLaw B).real S| ≤ ε) :
    FiniteWindowPoissonMatching μ X U r ε := by
  let ρ := (volume : Measure ℂ).restrict U
  have : IsFiniteMeasure ρ := ⟨by
    rw [show ρ = volume.restrict U from rfl,Measure.restrict_apply_univ]
    exact boundedWindow_volume_lt_top hUb⟩
  exact exists_windowPoissonMatchingCoupling_of_counts μ hX hU hUb
    (stateLaw ρ) measurable_id rfl hB hSub hDis hCover hAvoid hDiam hVar

end NHBandPoisson
