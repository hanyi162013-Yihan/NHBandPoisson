module

public import NHBandPoisson.MarkedPoissonPairWindowCounts
public import NHBandPoisson.PoissonIIDMembershipCounts
public import NHBandPoisson.PeriodicSampledAnchorRectangleConditioning

/-! Poisson membership-cell laws for overlapping spectral-location
sets and the corresponding exact model for sampled-anchor counts. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Function
open scoped Classical ENNReal NNReal Topology

set_option synthInstance.maxSize 1024

namespace NHBandPoisson

open PlanarPoissonSample (WindowMembershipPatterns windowCountsOfMembershipCounts)

namespace MarkedPoissonSample

universe u

variable {I : Type u} [Fintype I]

def pairMembershipCountLaw (D : I → Set (ℂ × ℝ)) : Measure (I → ℕ) :=
  (Measure.pi (fun J : WindowMembershipPatterns I ↦
    poissonMeasure (markedPairIntensity (membershipCell D J)).toNNReal)).map windowCountsOfMembershipCounts

theorem orientedPairCountVectorLaw_eq_membership
    (b : I → Bool) {D : I → Set (ℂ × ℝ)} (hD : ∀ i, MeasurableSet (D i))
    {B : Set ℂ} (hB : MeasurableSet B) (hBb : Bornology.IsBounded B)
    (hSub : ∀ i, D i ⊆ B ×ˢ univ) :
    orientedPairCountVectorLaw b D = pairMembershipCountLaw D := by
  let C := membershipCell D
  have hC (J : WindowMembershipPatterns I) : MeasurableSet (C J) := measurableSet_membershipCell hD J
  have hSubC (J : WindowMembershipPatterns I) : C J ⊆ B ×ˢ univ := by
    obtain ⟨i, hi⟩ := J.property
    exact (membershipCell_subset_of_mem D J hi).trans (hSub i)
  let σ := (volume : Measure ℂ).restrict B
  have : IsFiniteMeasure σ := isFiniteMeasure_restrict.mpr (FinitePlanarPoisson.boundedWindow_volume_lt_top hBb).ne
  let ν := (FinitePlanarPoisson.positions σ).prod uniformBlockLocationLaw
  let r := FinitePlanarPoisson.rate σ
  have hSource : orientedPairCountVectorLaw b D = poissonIIDCountVectorLaw r ν D :=
    orientedPairCountVectorLaw_eq_boundedIID b hD hB hBb hSub
  have hCells : orientedPairCountVectorLaw (fun _ ↦ false) C = poissonIIDCountVectorLaw r ν C :=
    orientedPairCountVectorLaw_eq_boundedIID (fun _ ↦ false) hC hB hBb hSubC
  unfold pairMembershipCountLaw
  rw [hSource, poissonIIDCountVectorLaw_eq_map_membership _ _ hD]
  rw [← hCells, orientedPairCountVectorLaw_eq_product _ hC hB hBb hSubC (pairwise_disjoint_membershipCell D)]

theorem orientedPairCountVectorLaw_constant_orientation
    (b c : I → Bool) {D : I → Set (ℂ × ℝ)} (hD : ∀ i, MeasurableSet (D i))
    {B : Set ℂ} (hB : MeasurableSet B) (hBb : Bornology.IsBounded B)
    (hSub : ∀ i, D i ⊆ B ×ˢ univ) :
    orientedPairCountVectorLaw b D = orientedPairCountVectorLaw c D := by
  rw [orientedPairCountVectorLaw_eq_membership b hD hB hBb hSub,
    orientedPairCountVectorLaw_eq_membership c hD hB hBb hSub]

theorem spectralWindowCount_eq_marked_univ (x : State) {B : Set ℂ} (hB : MeasurableSet B) (b : Bool) :
    spectralWindowCount B x = markedVagueCount (orientedSpectralWindow b B univ) (configuration x) := by
  unfold spectralWindowCount markedVagueCount
  rw [measureReal_def, measure_orientedSpectralWindow x b hB MeasurableSet.univ (fun _ _ ↦ mem_univ _)]

end MarkedPoissonSample

def sampledAnchorPairWindows {q : ℕ} (B : Fin q → Set ℂ) (T : Fin q → Set ℝ) (i : Fin q × Bool) :
    Set (ℂ × ℝ) :=
  if i.2 then B i.1 ×ˢ T i.1 else B i.1 ×ˢ univ

def pairWindowCountsToRectangleLabels {q : ℕ} (k : Fin q × Bool → ℕ) : SampledAnchorRectangleLabels q :=
  fun i ↦ (k (i, false), k (i, true))

def poissonSampledAnchorRectangleCellLaw {q : ℕ} (B : Fin q → Set ℂ) (T : Fin q → Set ℝ) :
    Measure (SampledAnchorRectangleLabels q) :=
  (MarkedPoissonSample.pairMembershipCountLaw (sampledAnchorPairWindows B T)).map pairWindowCountsToRectangleLabels

theorem poissonSampledAnchorRectangleLabels_map_eq_cellLaw {q : ℕ} {B : Fin q → Set ℂ} {T : Fin q → Set ℝ}
    (b : Fin q → Bool) (hB : ∀ i, MeasurableSet (B i)) (hBb : ∀ i, Bornology.IsBounded (B i))
    (hT : ∀ i, MeasurableSet (T i)) :
    MarkedPoissonSample.law.map (poissonSampledAnchorRectangleLabels B T b) =
      poissonSampledAnchorRectangleCellLaw B T := by
  let D := sampledAnchorPairWindows B T
  let o (i : Fin q × Bool) := if i.2 then b i.1 else false
  let U := ⋃ i, B i
  have hD (i : Fin q × Bool) : MeasurableSet (D i) := by
    unfold D sampledAnchorPairWindows
    split
    · exact (hB i.1).prod (hT i.1)
    · exact (hB i.1).prod MeasurableSet.univ
  have hSub (i : Fin q × Bool) : D i ⊆ U ×ˢ univ := by
    unfold D sampledAnchorPairWindows
    split <;> exact fun _ h ↦ ⟨mem_iUnion.mpr ⟨i.1, h.1⟩, mem_univ _⟩
  have hEq := MarkedPoissonSample.orientedPairCountVectorLaw_eq_membership o hD
    (MeasurableSet.iUnion hB) (Bornology.isBounded_iUnion.mpr hBb) hSub
  unfold poissonSampledAnchorRectangleCellLaw
  change _ = (MarkedPoissonSample.pairMembershipCountLaw D).map pairWindowCountsToRectangleLabels
  have hRead : Measurable (fun x : MarkedPoissonSample.State ↦
      fun i : Fin q × Bool ↦ markedVagueCount ({o i} ×ˢ D i) (MarkedPoissonSample.configuration x)) :=
    Measurable.of_eval fun i ↦
      (measurable_markedVagueCount ((measurableSet_singleton (o i)).prod (hD i))).comp
        MarkedPoissonSample.continuous_configuration.measurable
  rw [← hEq, MarkedPoissonSample.orientedPairCountVectorLaw, Measure.map_map Measurable.of_discrete hRead]
  congr 1
  funext x i
  apply Prod.ext
  · change MarkedPoissonSample.spectralWindowCount (B i) x =
      markedVagueCount (orientedSpectralWindow false (B i) univ) (MarkedPoissonSample.configuration x)
    exact MarkedPoissonSample.spectralWindowCount_eq_marked_univ x (hB i) false
  · rfl

def BulkPeriodicSampledAnchorRectangleCellLimit : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < 1 → ∀ W L : ℕ → ℕ,
    (∀ n, 1 ≤ W n) → ∀ hL : (∀ n, 4 ≤ L n), Tendsto (fun n ↦ W n * L n) atTop atTop →
    Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n * L n)) atTop (𝓝 0) →
    ∀ (z : ℕ → ℂ), (∀ n, z n ∈ bulk δ) →
      ∀ (q : ℕ) (B : Fin q → Set ℂ) (T : Fin q → Set ℝ) (b : Fin q → Bool),
        (∀ i, MeasurableSet (B i)) → (∀ i, Bornology.IsBounded (B i)) →
        (∀ i, MeasurableSet (T i)) → (∀ i, Bornology.IsBounded (T i)) →
        (∀ i, uniformBlockLocationLaw (frontier (T i)) = 0) →
        let : ∀ n, NeZero (L n) := fun n ↦ ⟨by have := hL n; omega⟩
        let s n := Real.sqrt (((W n * L n : ℕ) : ℝ) * bulkMeanDensityLimit (W n) (z n))
        TendstoUniformly (fun n D ↦ ((fullOrientedLineAnchorLaw (W n) (L n)).map
          (periodicSampledAnchorRectangleLabels (s n) (z n) B T b)).real D)
          (fun D ↦ (poissonSampledAnchorRectangleCellLaw B T).real D) atTop

theorem bulkPeriodicSampledAnchorRectangleCellLimit_of_counted
    (hLaw : BulkPeriodicSampledAnchorRectangleConditionedLaw) : BulkPeriodicSampledAnchorRectangleCellLimit := by
  intro δ hδ hδ' W L hW hL hN hScale z hz q B T b hB hBb hT hTb hFront
  have h := (hLaw δ hδ hδ' W L hW hL hN hScale z hz q B T b hB hBb hT hTb hFront).1
  rwa [poissonSampledAnchorRectangleLabels_map_eq_cellLaw b hB hBb hT] at h

end NHBandPoisson
