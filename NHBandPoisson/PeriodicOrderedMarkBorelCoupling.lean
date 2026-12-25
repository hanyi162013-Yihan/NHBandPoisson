module

public import NHBandPoisson.PeriodicAnchorDirectionPointProcess
public import NHBandPoisson.PeriodicSampledAnchorBorelCoupling

/-! A weak law for whole ordered marks can be coupled with almost-sure
convergence and eventual exact counts in prescribed Borel windows. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Set TopologicalSpace
open scoped Topology

set_option synthInstance.maxSize 1024

namespace NHBandPoisson

theorem exists_periodicOrderedMarkBorelCoupling
    {Y : Type*} [MeasurableSpace Y] [TopologicalSpace Y] [BorelSpace Y]
    [PseudoMetrizableSpace Y] [SecondCountableTopology Y]
    (hMean : UnfoldedWindowMeanLimit matrixLaw bulkMeanDensityLimit)
    {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1) (W L : ℕ → ℕ)
    [∀ n, NeZero (L n)] [∀ n, NeZero (Fintype.card (Site (W n) (L n)))]
    (hW : ∀ n, 1 ≤ W n) (hL : ∀ n, 4 ≤ L n)
    (hN : Tendsto (fun n ↦ W n * L n) atTop atTop)
    (hScale : Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n * L n)) atTop (𝓝 0))
    (z : ℕ → ℂ) (hz : ∀ n, z n ∈ bulk δ)
    (B : ℕ → Set ℂ) (hB : ∀ i, MeasurableSet (B i)) (hBb : ∀ i, Bornology.IsBounded (B i))
    {T : ∀ n, FullAnchorInput (W n) (L n) → (ℕ → Y)} (hT : ∀ n, Measurable (T n))
    (Q : ProbabilityMeasure Y) :
    let s n := Real.sqrt (((W n * L n : ℕ) : ℝ) * bulkMeanDensityLimit (W n) (z n))
    let A n (p : FullAnchorInput (W n) (L n)) := (periodicSampledAnchorProfileJointObservation (s n) (z n) p, T n p)
    (Tendsto (fun n ↦ observationLaw (fullOrientedLineAnchorLaw (W n) (L n))
      ((measurable_periodicSampledAnchorProfileJointObservation (s n) (z n)).prodMk (hT n))) atTop
      (𝓝 ((observationLaw MarkedPoissonSample.law measurable_poissonSampledAnchorProfileJointObservation).prod
        (iidOrderedAnchorDirectionLaw Q)))) →
    ∃ P : Measure (((MarkedPoissonSample.State × (ℕ → Y)) × ℝ) × (∀ n, FullAnchorInput (W n) (L n))),
      P.map (fun p ↦ p.1.1) = MarkedPoissonSample.law.prod (iidOrderedAnchorDirectionLaw Q : Measure (ℕ → Y)) ∧
      (∀ n, P.map (fun p ↦ p.2 n) = fullOrientedLineAnchorLaw (W n) (L n)) ∧
      ∀ᵐ p ∂P, Tendsto (fun n ↦ A n (p.2 n)) atTop (𝓝 (poissonOrderedAnchorDirectionObservation p.1.1)) ∧
        ∀ i, ∀ᶠ n in atTop, scaledBandWindowCount (s n) (z n) (B i) (p.2 n).1 =
          MarkedPoissonSample.spectralWindowCount (B i) p.1.1.1 := by
  intro s A hLaw
  let Z := poissonOrderedAnchorDirectionObservation (Y := Y)
  let μ n := fullOrientedLineAnchorLaw (W n) (L n)
  let ν := MarkedPoissonSample.law.prod (iidOrderedAnchorDirectionLaw Q : Measure (ℕ → Y))
  have hA n : Measurable (A n) :=
    (measurable_periodicSampledAnchorProfileJointObservation (s n) (z n)).prodMk (hT n)
  have hZ : Measurable Z := measurable_poissonOrderedAnchorDirectionObservation
  have hWeak : Tendsto (fun n ↦ observationLaw (μ n) (hA n)) atTop (𝓝 (observationLaw ν hZ)) := by
    rw [poissonOrderedAnchorDirectionObservation_law Q]
    exact hLaw
  obtain ⟨P, hTarget, hFull, hAS⟩ :=
    exists_fullSequenceObservationCoupling_of_pseudometrizable μ ν A hA Z hZ hWeak
  let S := ((MarkedPoissonSample.State × (ℕ → Y)) × ℝ) × (∀ n, FullAnchorInput (W n) (L n))
  let τ (p : S) := p.1.1
  let π n (p : S) := p.2 n
  let σ (p : S) := (τ p).1
  let φ n (p : S) := (π n p).1
  have hτ : Measurable τ := measurable_fst.comp measurable_fst
  have hπ n : Measurable (π n) := (measurable_pi_apply n).comp measurable_snd
  have hσ : Measurable σ := measurable_fst.comp hτ
  have hφ n : Measurable (φ n) := measurable_fst.comp (hπ n)
  have hSpec : P.map σ = MarkedPoissonSample.law := by
    change P.map (Prod.fst ∘ τ) = _
    rw [← Measure.map_map measurable_fst hτ, hTarget]
    exact (measurePreserving_fst (μ := MarkedPoissonSample.law)
      (ν := (iidOrderedAnchorDirectionLaw Q : Measure (ℕ → Y)))).map_eq
  have hMatrix n : P.map (φ n) = matrixLaw (W n) (L n) := by
    change P.map (Prod.fst ∘ π n) = _
    rw [← Measure.map_map measurable_fst (hπ n), hFull n, map_fst_fullOrientedLineAnchorLaw]
  have : IsProbabilityMeasure P :=
    (Measure.isProbabilityMeasure_map_iff hτ.aemeasurable).mp (hTarget.symm ▸ inferInstance)
  let J (p : S) : FullAnchorCouplingSpace W L := ((σ p, 0), p.2)
  have hJ : Measurable J := (hσ.prodMk measurable_const).prodMk measurable_snd
  have hJProj : Measurable (fun p : FullAnchorCouplingSpace W L ↦ p.1.1) :=
    measurable_fst.comp measurable_fst
  have hJσ : (P.map J).map (fun p ↦ p.1.1) = MarkedPoissonSample.law := by
    rw [Measure.map_map hJProj hJ]
    exact hSpec
  have hVague : ∀ᵐ p ∂P.map J, Tendsto (fun n ↦ periodicSampledAnchorProfileObservation (s n) (z n) (p.2 n))
      atTop (𝓝 (MarkedPoissonSample.sampledAnchorProfileConfiguration p.1.1)) := by
    have hRead n : Measurable (fun p : FullAnchorCouplingSpace W L ↦
        periodicSampledAnchorProfileObservation (s n) (z n) (p.2 n)) :=
      (measurable_periodicSampledAnchorProfileObservation (s n) (z n)).comp
        ((measurable_pi_apply n).comp measurable_snd)
    have hModel : Measurable (fun p : FullAnchorCouplingSpace W L ↦
        MarkedPoissonSample.sampledAnchorProfileConfiguration p.1.1) :=
      MarkedPoissonSample.continuous_sampledAnchorProfileConfiguration.measurable.comp hJProj
    apply (ae_map_iff hJ.aemeasurable (measurableSet_tendsto_fun (l := atTop) hRead hModel)).mpr
    exact hAS.mono fun _ hp ↦ hp.fst_nhds.snd_nhds
  let U n i (p : FullAnchorInput (W n) (L n)) := scaledBandWindowCount (s n) (z n) (B i) p.1
  let V i (p : MarkedPoissonSample.State × (ℕ → Y)) := MarkedPoissonSample.spectralWindowCount (B i) p.1
  have hU n i : Measurable (U n i) :=
    (measurable_scaledBandWindowCount (s n) (z n) (hB i)).comp measurable_fst
  have hV i : Measurable (V i) := (MarkedPoissonSample.measurable_spectralWindowCount (hB i)).comp measurable_fst
  have hMatch i : Tendsto (fun n ↦ P.real {p | U n i (π n p) ≠ V i (τ p)}) atTop (𝓝 0) := by
    apply tendsto_real_discreteMismatch_of_event_variation P
      (fun n ↦ (hU n i).comp (hπ n)) ((hV i).comp hτ)
    intro m
    exact tendsto_real_countEvent_symmDiff_of_continuityWindows hMean hδ hδ' W L hW hL hN hScale z hz
      P hσ hφ hSpec hMatrix (hB i) (hBb i) m
      (fun hC hCb hFront ↦ ae_of_ae_map hJ.aemeasurable
        (ae_eventually_sampledAnchorSpectralCounts_agree s z (P.map J) hJσ hVague hC hCb hFront))
  exact exists_fullSequenceObservationCoupling_with_countableLabels_of_pseudometrizable
    μ ν A hA Z hZ U hU V hV P hTarget hFull hAS hMatch

end NHBandPoisson
