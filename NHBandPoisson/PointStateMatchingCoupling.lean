module

public import NHBandPoisson.FiniteLabelCoupling
public import NHBandPoisson.FinitePoissonStateMatching
public import NHBandPoisson.WindowConfigurationQuantizedObservables

/-! Couple two point sources by their finite cell labels and match
the individual points inside each occupied cell. -/

@[expose] public section

open MeasureTheory Set Filter
open scoped ENNReal

namespace NHBandPoisson

open FinitePlanarPoisson PlanarVagueMeasure

theorem activeMarks_mem_of_compl_measure_zero (p : State) {Q : Set ℂ}
    (hZero : (configuration p).measure Qᶜ = 0) :
    ∀ j ∈ Finset.range p.1, p.2 j ∈ Q := by
  intro j hj
  by_contra hn
  have he : Measure.dirac (p.2 j) Qᶜ ≤ (configuration p).measure Qᶜ := by
    rw [measure_configuration,Measure.finsetSum_apply]
    exact Finset.single_le_sum (f:=fun i ↦ Measure.dirac (p.2 i) Qᶜ) (fun _ _ ↦ zero_le) hj
  rw [Measure.dirac_apply_of_mem (show p.2 j ∈ Qᶜ from hn),hZero] at he
  exact (not_le_of_gt (zero_lt_one : (0:ℝ≥0∞) < 1)) he

theorem exists_pointStateMatchingCoupling_of_counts
    {Ω Ω' I : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] [Fintype I]
    {μ : Measure Ω} {ν : Measure Ω'} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {p : Ω → State} {q : Ω' → State} (hp : Measurable p) (hq : Measurable q)
    (M : ℕ) (hCap : ∀ x, (p x).1 ≤ M) {B : I → Set ℂ}
    (hB : ∀ i, MeasurableSet (B i)) (hBb : ∀ i, Bornology.IsBounded (B i))
    (hDis : Pairwise fun i j ↦ Disjoint (B i) (B j))
    (hP : ∀ᵐ x ∂μ, ∀ j ∈ Finset.range (p x).1, ∃ i,(p x).2 j ∈ B i)
    (hQ : ∀ᵐ y ∂ν, ∀ j ∈ Finset.range (q y).1, ∃ i,(q y).2 j ∈ B i)
    {r : ℝ} (hDiam : ∀ i x y, x ∈ B i → y ∈ B i → ‖x-y‖ ≤ r)
    {ε : ℝ} (hVar : ∀ S : Set (I → ℕ),
      |(μ.map (borelWindowCountVector B ∘ configuration ∘ p)).real S -
        (ν.map (borelWindowCountVector B ∘ configuration ∘ q)).real S| ≤ ε) :
    ∃ γ : Measure (Ω × Ω'), γ.map Prod.fst = μ ∧ γ.map Prod.snd = ν ∧
      1 - ε ≤ γ.real {a | MatchesWithin r (p a.1) (q a.2)} := by
  classical
  let f := borelWindowCountVector B ∘ configuration ∘ p
  let g := borelWindowCountVector B ∘ configuration ∘ q
  have hCount := (measurable_borelWindowCountVector hB hBb).comp continuous_configuration.measurable
  have hf : Measurable f := hCount.comp hp
  have hg : Measurable g := hCount.comp hq
  let T := Fintype.piFinset fun _ : I ↦ Finset.range (M+1)
  have hRange (x : Ω) : f x ∈ T := by
    apply Fintype.mem_piFinset.mpr
    intro i
    apply Finset.mem_range.mpr
    change borelWindowCountVector B (configuration (p x)) i < M+1
    rw [borelWindowCountVector_configuration hB]
    refine Nat.lt_succ_of_le ((finitePointWindowCount_le_card _ (B i)).trans ?_)
    simpa only [Fintype.card_coe,Finset.card_range] using hCap x
  let E := {a : Ω × Ω' | MatchesWithin r (p a.1) (q a.2)}
  have hE : MeasurableSet E :=
    ((hp.comp measurable_fst).prodMk (hq.comp measurable_snd)) (measurableSet_matchesWithin r)
  refine exists_measureCoupling_of_finset_labels_for_event hf hg T hRange (fun S _ ↦ hVar S)
    hP hQ hE ?_
  intro a b ha hb he
  refine matchesWithin_of_equal_cell_counts (p a) (q b) hDis ha hb (fun i ↦ ?_) hDiam
  have h₁ := congrFun (borelWindowCountVector_configuration hB (p a)) i
  have h₂ := congrFun (borelWindowCountVector_configuration hB (q b)) i
  rw [← h₁,← h₂]
  exact congrFun he i

end NHBandPoisson
