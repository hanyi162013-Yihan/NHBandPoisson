module

public import NHBandPoisson.PeriodicOrderedMarkPointProcess

/-! The vague limit of ordered marks only needs radial escape of the
spectral points. Marks may depend on the limiting geometry. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Set TopologicalSpace
open scoped Topology

set_option synthInstance.maxSize 1024

namespace NHBandPoisson

open LocallyFiniteBorelObservation

variable {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y] [T1Space Y]

def orderedProfileMarkPoints (left : Bool) (x : OrderedSampledAnchorProfiles × (ℕ → Y)) :
    ℕ → AnchorDirectionPoint Y :=
  fun q ↦ (x.1 q left, x.2 q)

theorem continuous_orderedProfileMarkPoints (left : Bool) :
    Continuous (orderedProfileMarkPoints (Y := Y) left) :=
  continuous_pi fun q ↦ ((continuous_apply left).comp ((continuous_apply q).comp continuous_fst)).prodMk
    ((continuous_apply q).comp continuous_snd)

def orderedProfileMarkPointProcess (left : Bool) (x : OrderedSampledAnchorProfiles × (ℕ → Y)) :
    AnchorDirectionPointProcess Y :=
  orderedAtomObservation continuous_anchorDirectionSpectrum (orderedProfileMarkPoints left x)

theorem measurable_orderedProfileMarkPointProcess [T2Space Y] [RegularSpace Y] [LocallyCompactSpace Y]
    [SecondCountableTopology Y] (left : Bool) :
    Measurable (orderedProfileMarkPointProcess (Y := Y) left) :=
  (measurable_orderedAtomObservation continuous_anchorDirectionSpectrum).comp
    (continuous_orderedProfileMarkPoints left).measurable

theorem tendsto_finitePeriodicOrderedMarkPointProcess_of_profileConvergence
    (W L : ℕ → ℕ) [∀ n, NeZero (L n)] [∀ n, NeZero (Fintype.card (Site (W n) (L n)))]
    (hN : Tendsto (fun n ↦ W n * L n) atTop atTop)
    (left : Bool) (s : ℕ → ℝ) (z : ℕ → ℂ) (T : ∀ n, FullAnchorInput (W n) (L n) → ℕ → Y)
    (p : ∀ n, FullAnchorInput (W n) (L n)) (x : OrderedSampledAnchorProfiles × (ℕ → Y))
    (hEscape : escapesSpectralBalls anchorDirectionSpectrum (orderedProfileMarkPoints left x))
    (hOrdered : Tendsto (fun n ↦ (orderedFullSampledAnchorProfiles (s n) (z n) (p n), T n (p n)))
      atTop (𝓝 x)) :
    Tendsto (fun n ↦ finitePeriodicOrderedMarkPointProcess left (s n) (z n) (T n) (p n))
      atTop (𝓝 (orderedProfileMarkPointProcess left x)) := by
  apply tendsto_finiteOrderedAtoms_of_orderedConvergence continuous_anchorDirectionSpectrum hEscape _ _
    (show Tendsto (fun n ↦ Fintype.card (Site (W n) (L n))) atTop atTop by simpa only [card_site] using hN)
    _ ((continuous_orderedProfileMarkPoints (Y := Y) left).continuousAt.tendsto.comp hOrdered)
  intro n j k hjk hk
  have hj := hjk.trans_lt hk
  change ‖(periodicNearestMarkedPoint false left (s n) (z n) (p n).1
    (rankIndexWithFallback _ j).val).1‖ ≤
    ‖(periodicNearestMarkedPoint false left (s n) (z n) (p n).1
    (rankIndexWithFallback _ k).val).1‖
  exact monotone_periodicNearestMarkedPoint_norm left (s n) (z n) (p n).1
    (show (rankIndexWithFallback _ j).val ≤ (rankIndexWithFallback _ k).val by
      rw [rankIndexWithFallback_val_eq hj, rankIndexWithFallback_val_eq hk]
      exact hjk)

theorem ae_escapes_orderedProfileMarkPoints_of_poisson_marginal (left : Bool)
    (Q : ProbabilityMeasure (OrderedSampledAnchorProfiles × (ℕ → Y)))
    (hQ : Q.map Prod.fst = observationLaw MarkedPoissonSample.law measurable_poissonOrderedSampledAnchorProfiles) :
    ∀ᵐ x ∂(Q : Measure (OrderedSampledAnchorProfiles × (ℕ → Y))), escapesSpectralBalls anchorDirectionSpectrum (orderedProfileMarkPoints left x) := by
  let P := observationLaw MarkedPoissonSample.law measurable_poissonOrderedSampledAnchorProfiles
  let π (a : (ℂ × ℝ) × CircleBlockProfileMark) := a.1.1
  let R (p : OrderedSampledAnchorProfiles) (j : ℕ) := p j left
  have hR : Measurable R := Measurable.of_eval fun j ↦ (measurable_pi_apply left).comp (measurable_pi_apply j)
  have hπ : Measurable π := measurable_fst.comp measurable_fst
  have hEsc : ∀ᵐ y ∂(P : Measure _), escapesSpectralBalls π (R y) := by
    change ∀ᵐ y ∂MarkedPoissonSample.law.map poissonOrderedSampledAnchorProfiles,
      y ∈ R ⁻¹' {p | escapesSpectralBalls π p}
    exact (ae_map_iff measurable_poissonOrderedSampledAnchorProfiles.aemeasurable
      (hR (measurableSet_escapesSpectralBalls hπ))).mpr ae_escapes_nearestMarkedSpectra
  have hMP : MeasurePreserving Prod.fst
      (Q : Measure (OrderedSampledAnchorProfiles × (ℕ → Y))) (P : Measure OrderedSampledAnchorProfiles) :=
    ⟨measurable_fst, congrArg ProbabilityMeasure.toMeasure hQ⟩
  exact hMP.quasiMeasurePreserving.ae hEsc

set_option maxHeartbeats 1500000 in
theorem tendsto_periodicOrderedProfileMarkPointProcessLaw
    [PseudoMetrizableSpace Y] [T2Space Y] [RegularSpace Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]
    (W L : ℕ → ℕ) [∀ n, NeZero (L n)] [∀ n, NeZero (Fintype.card (Site (W n) (L n)))]
    (hN : Tendsto (fun n ↦ W n * L n) atTop atTop) (left : Bool) (s : ℕ → ℝ) (z : ℕ → ℂ)
    {T : ∀ n, FullAnchorInput (W n) (L n) → ℕ → Y} (hT : ∀ n, Measurable (T n))
    {Q : ProbabilityMeasure (OrderedSampledAnchorProfiles × (ℕ → Y))}
    (hQ : Q.map Prod.fst = observationLaw MarkedPoissonSample.law measurable_poissonOrderedSampledAnchorProfiles)
    (hWeak : Tendsto (fun n ↦ observationLaw (fullOrientedLineAnchorLaw (W n) (L n))
      ((measurable_orderedFullSampledAnchorProfiles (s n) (z n)).prodMk (hT n))) atTop (𝓝 Q)) :
    Tendsto (fun n ↦ observationLaw (fullOrientedLineAnchorLaw (W n) (L n))
      (measurable_finitePeriodicOrderedMarkPointProcess left (s n) (z n) (hT n)))
      atTop (𝓝 ((Q.map (orderedProfileMarkPointProcess left)))) := by
  let A n (p : FullAnchorInput (W n) (L n)) := (orderedFullSampledAnchorProfiles (s n) (z n) p, T n p)
  let Z := OrderedSampledAnchorProfiles × (ℕ → Y)
  let μ n := fullOrientedLineAnchorLaw (W n) (L n)
  let ν : Measure Z := Q
  have hA n : Measurable (A n) := (measurable_orderedFullSampledAnchorProfiles (s n) (z n)).prodMk (hT n)
  have hId : observationLaw ν (measurable_id (α := Z)) = Q :=
    ProbabilityMeasure.toMeasure_injective Measure.map_id
  obtain ⟨P, hTarget, hFull, hAS⟩ :=
    exists_fullSequenceObservationCoupling_of_pseudometrizable μ ν A hA id measurable_id (hId.symm ▸ hWeak)
  let S := (Z × ℝ) × (∀ n, FullAnchorInput (W n) (L n))
  let τ (p : S) := p.1.1
  let π n (p : S) := p.2 n
  have hτ : MeasurePreserving τ P ν := ⟨measurable_fst.comp measurable_fst, hTarget⟩
  have hπ n : MeasurePreserving (π n) P (μ n) := ⟨(measurable_pi_apply n).comp measurable_snd, hFull n⟩
  have : IsProbabilityMeasure P :=
    (Measure.isProbabilityMeasure_map_iff hτ.aemeasurable).mp (hTarget.symm ▸ inferInstance)
  apply tendsto_observationLaw_of_measurePreserving_coupling P μ ν hπ hτ
    (fun n ↦ measurable_finitePeriodicOrderedMarkPointProcess left (s n) (z n) (hT n))
    (measurable_orderedProfileMarkPointProcess left)
  filter_upwards [hAS, hτ.quasiMeasurePreserving.ae (ae_escapes_orderedProfileMarkPoints_of_poisson_marginal left Q hQ)]
    with p hp he
  exact tendsto_finitePeriodicOrderedMarkPointProcess_of_profileConvergence W L hN left s z T (π · p) (τ p) he hp

end NHBandPoisson
