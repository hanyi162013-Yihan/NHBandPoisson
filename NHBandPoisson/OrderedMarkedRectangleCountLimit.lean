module

public import NHBandPoisson.OrderedMarkedRectangleCounts

/-! Joint ordered convergence with window membership gives joint weak
convergence of the vague process and the chosen rectangle counts. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Set TopologicalSpace
open scoped Classical Topology

set_option synthInstance.maxSize 1024

namespace NHBandPoisson

open LocallyFiniteBorelObservation

variable {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]
variable [T2Space Y] [RegularSpace Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]
variable [SigmaCompactSpace Y] [PseudoMetrizableSpace Y] {m : ℕ}

def markedRectangleCountVector (B : ℕ → Set ℂ) (b : Fin m → ℕ) (U : Fin m → Set Y)
    (x : AnchorDirectionPointProcess Y) : Fin m → ℕ :=
  fun i ↦ anchorMarkedRectangleCount (B (b i)) (U i) x

theorem measurable_markedRectangleCountVector {B : ℕ → Set ℂ} (hB : ∀ i, MeasurableSet (B i))
    (b : Fin m → ℕ) {U : Fin m → Set Y} (hU : ∀ i, MeasurableSet (U i)) :
    Measurable (markedRectangleCountVector B b U) :=
  Measurable.of_eval fun i ↦ measurable_anchorMarkedRectangleCount (hB (b i)) (hU i)

def markedRectangleCountObservation (B : ℕ → Set ℂ) (b : Fin m → ℕ) (U : Fin m → Set Y)
    (x : AnchorDirectionPointProcess Y) : AnchorDirectionPointProcess Y × (Fin m → ℕ) :=
  (x, markedRectangleCountVector B b U x)

theorem measurable_markedRectangleCountObservation {B : ℕ → Set ℂ} (hB : ∀ i, MeasurableSet (B i))
    (b : Fin m → ℕ) {U : Fin m → Set Y} (hU : ∀ i, MeasurableSet (U i)) :
    Measurable (markedRectangleCountObservation B b U) :=
  measurable_id.prodMk (measurable_markedRectangleCountVector hB b hU)

set_option maxHeartbeats 3000000 in
theorem tendsto_periodicOrderedMarkedRectangleCountLaw
    (W L : ℕ → ℕ) [∀ n, NeZero (L n)] [∀ n, NeZero (Fintype.card (Site (W n) (L n)))]
    (hN : Tendsto (fun n ↦ W n * L n) atTop atTop) (left : Bool) (s : ℕ → ℝ) (z : ℕ → ℂ)
    {B : ℕ → Set ℂ} (hB : ∀ i, MeasurableSet (B i)) (hBb : ∀ i, Bornology.IsBounded (B i))
    (b : Fin m → ℕ) {U : Fin m → Set Y} (hU : ∀ i, MeasurableSet (U i))
    {T : ∀ n, FullAnchorInput (W n) (L n) → ℕ → Y} (hT : ∀ n, Measurable (T n))
    {Q : ProbabilityMeasure (OrderedProfileWindowObservation × (ℕ → Y))}
    (hQ : Q.map Prod.fst = observationLaw MarkedPoissonSample.law
      ((measurable_orderedProfileWindowObservation left hB).comp measurable_poissonOrderedSampledAnchorProfiles))
    (hWeak : Tendsto (fun n ↦ observationLaw (fullOrientedLineAnchorLaw (W n) (L n))
      (((measurable_orderedProfileWindowObservation left hB).comp (measurable_orderedFullSampledAnchorProfiles (s n) (z n))).prodMk
        (hT n))) atTop (𝓝 Q))
    (hNoBoundary : ∀ᵐ y ∂(Q : Measure (OrderedProfileWindowObservation × (ℕ → Y))),
      ∀ q i, y.2 q ∉ frontier (U i)) :
    Tendsto (fun n ↦ observationLaw (fullOrientedLineAnchorLaw (W n) (L n))
      ((measurable_markedRectangleCountObservation hB b hU).comp
        (measurable_finitePeriodicOrderedMarkPointProcess left (s n) (z n) (hT n))))
      atTop (𝓝 (observationLaw (Q : Measure (OrderedProfileWindowObservation × (ℕ → Y)))
        ((measurable_markedRectangleCountObservation hB b hU).comp
          ((measurable_orderedProfileMarkPointProcess left).comp continuous_forgetOrderedWindowMembership.measurable)))) := by
  let Z := OrderedProfileWindowObservation × (ℕ → Y)
  let μ n := fullOrientedLineAnchorLaw (W n) (L n)
  let ν : Measure Z := Q
  let H := orderedProfileWindowObservation left B
  let A n (x : FullAnchorInput (W n) (L n)) := (H (orderedFullSampledAnchorProfiles (s n) (z n) x), T n x)
  have hH : Measurable H := measurable_orderedProfileWindowObservation left hB
  have hA n : Measurable (A n) := (hH.comp (measurable_orderedFullSampledAnchorProfiles (s n) (z n))).prodMk (hT n)
  have hId : observationLaw ν (measurable_id (α := Z)) = Q := ProbabilityMeasure.toMeasure_injective Measure.map_id
  obtain ⟨P, hTarget, hFull, hAS⟩ :=
    exists_fullSequenceObservationCoupling_of_pseudometrizable μ ν A hA id measurable_id (hId.symm ▸ hWeak)
  let S := (Z × ℝ) × (∀ n, FullAnchorInput (W n) (L n))
  let τ (p : S) := p.1.1
  let π n (p : S) := p.2 n
  have hτ : MeasurePreserving τ P ν := ⟨measurable_fst.comp measurable_fst, hTarget⟩
  have hπ n : MeasurePreserving (π n) P (μ n) := ⟨(measurable_pi_apply n).comp measurable_snd, hFull n⟩
  have : IsProbabilityMeasure P := (Measure.isProbabilityMeasure_map_iff hτ.aemeasurable).mp
    (hTarget.symm ▸ inferInstance)
  let G := H ∘ poissonOrderedSampledAnchorProfiles
  let Q₀ := observationLaw MarkedPoissonSample.law (hH.comp measurable_poissonOrderedSampledAnchorProfiles)
  have hG : Measurable G := hH.comp measurable_poissonOrderedSampledAnchorProfiles
  have hGeo : MeasurePreserving Prod.fst ν (Q₀ : Measure OrderedProfileWindowObservation) :=
    ⟨measurable_fst, congrArg ProbabilityMeasure.toMeasure hQ⟩
  have hConsistentGeo : ∀ᵐ y ∂(Q₀ : Measure OrderedProfileWindowObservation),
      ∀ q i, y.2 q i = (H y.1).2 q i := by
    have hSet : MeasurableSet {y : OrderedProfileWindowObservation | ∀ q i, y.2 q i = (H y.1).2 q i} := by
      have hEach (q i : ℕ) : MeasurableSet {y : OrderedProfileWindowObservation | y.2 q i = (H y.1).2 q i} :=
        measurableSet_eq_fun ((measurable_pi_apply i).comp ((measurable_pi_apply q).comp measurable_snd))
          ((measurable_pi_apply i).comp ((measurable_pi_apply q).comp (measurable_snd.comp (hH.comp measurable_fst))))
      convert MeasurableSet.iInter (fun q ↦ MeasurableSet.iInter (hEach q)) using 1
      ext a
      simp
    exact (ae_map_iff hG.aemeasurable hSet).mpr (ae_of_all _ (fun _ _ _ ↦ rfl))
  have hConsistent : ∀ᵐ y ∂ν, ∀ q i, y.1.2 q i = decide (orderedProfileSpectrum left y.1.1 q ∈ B i) :=
    hGeo.quasiMeasurePreserving.ae hConsistentGeo
  let R := forgetOrderedWindowMembership (Y := Y)
  have hR : Continuous R := continuous_forgetOrderedWindowMembership
  have hQProj : (Q.map R).map Prod.fst = observationLaw MarkedPoissonSample.law measurable_poissonOrderedSampledAnchorProfiles := by
    apply ProbabilityMeasure.toMeasure_injective
    change ((ν.map R).map Prod.fst) = _
    rw [Measure.map_map measurable_fst hR.measurable, show Prod.fst ∘ R = Prod.fst ∘ Prod.fst from rfl,
      ← Measure.map_map measurable_fst measurable_fst, hGeo.map_eq]
    change ((MarkedPoissonSample.law.map G).map Prod.fst) = _
    rw [Measure.map_map measurable_fst hG]
    rfl
  have hRMP : MeasurePreserving R ν ((Q.map R) : Measure (OrderedSampledAnchorProfiles × (ℕ → Y))) := ⟨hR.measurable, rfl⟩
  have hEsc := hRMP.quasiMeasurePreserving.ae (ae_escapes_orderedProfileMarkPoints_of_poisson_marginal left (Q.map R) hQProj)
  let F n := finitePeriodicOrderedMarkPointProcess left (s n) (z n) (T n)
  let F₀ := orderedProfileMarkPointProcess left ∘ R
  let J := markedRectangleCountObservation B b U
  have hJ : Measurable J := measurable_markedRectangleCountObservation hB b hU
  apply tendsto_observationLaw_of_measurePreserving_coupling P μ ν hπ hτ
    (fun n ↦ hJ.comp (measurable_finitePeriodicOrderedMarkPointProcess left (s n) (z n) (hT n)))
    (hJ.comp ((measurable_orderedProfileMarkPointProcess left).comp hR.measurable))
  filter_upwards [hAS, hτ.quasiMeasurePreserving.ae hEsc, hτ.quasiMeasurePreserving.ae hConsistent,
    hτ.quasiMeasurePreserving.ae hNoBoundary] with p hp he hc hb
  have hOrder : Tendsto (fun n ↦ A n (π n p)) atTop (𝓝 (τ p)) := hp
  have hProcess := tendsto_finitePeriodicOrderedMarkPointProcess_of_profileConvergence W L hN left s z T
    (π · p) (R (τ p)) he (hR.continuousAt.tendsto.comp hOrder)
  refine hProcess.prodMk_nhds (tendsto_pi_nhds.mpr fun i ↦ ?_)
  apply tendsto_const_nhds.congr'
  exact (eventually_anchorMarkedRectangleCount_eq_of_orderedConvergence W L hN left s z T
    (π · p) (τ p) B (b i) (hB (b i)) (hBb (b i)) (hU i) (fun q ↦ hc q (b i)) (fun q ↦ hb q i) he hOrder).mono
    (fun _ h ↦ h.symm)

end NHBandPoisson
