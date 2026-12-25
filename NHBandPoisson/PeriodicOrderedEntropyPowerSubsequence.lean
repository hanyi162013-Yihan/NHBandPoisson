module

public import NHBandPoisson.PeriodicOrderedEntropyPowerLimit

/-! Compactness of the ordered covariance profiles gives subsequences
of the entire joint entropy and power marking law. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Set TopologicalSpace
open scoped Topology Matrix.Norms.L2Operator

set_option synthInstance.maxSize 1024

namespace NHBandPoisson

variable {I X : Type*} [Fintype I] [DecidableEq I]
variable [MetricSpace X] [CompleteSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]

set_option maxHeartbeats 2300000 in
theorem exists_periodicOrderedEntropyPowerLaw_subsequence
    (hRadial : BulkPeriodicSampledRadialFamilyMarkLaw)
    (hCoupling : BulkPeriodicNearestBlockProfileCoupling)
    (hLower : ∀ δ : ℝ, 0 < δ → δ < 1 → ∃ c > 0,
      ∀ W : ℕ, 1 ≤ W → ∀ z ∈ bulk δ, c ≤ bulkMeanDensityLimit W z)
    {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1) (W L : ℕ → ℕ)
    [∀ n, NeZero (L n)] [∀ n, NeZero (Fintype.card (Site (W n + 1) (L n)))]
    (hL : ∀ n, 4 ≤ L n) (hW : Tendsto W atTop atTop)
    (hN : Tendsto (fun n ↦ (W n + 1) * L n) atTop atTop)
    (hScale : Tendsto (fun n ↦ poissonBandwidthRatio (W n + 1) ((W n + 1) * L n)) atTop (𝓝 0))
    (z : ℕ → ℂ) (hz : ∀ n, z n ∈ bulk δ) (p : I → ℕ) (hp : ∀ i, p i ≠ 0) (left : ℕ → Bool)
    {H : ∀ n, FullAnchorInput (W n + 1) (L n) → X} (hH : ∀ n, Measurable (H n))
    (hHI : ∀ n U x, H n (unitaryFamilyAnchorInput U x) = H n x)
    {P : ProbabilityMeasure X} :
    let s n := Real.sqrt (((((W n + 1) * L n) : ℕ) : ℝ) * bulkMeanDensityLimit (W n + 1) (z n))
    Tendsto (fun n ↦ observationLaw (fullOrientedLineAnchorLaw (W n + 1) (L n)) (hH n)) atTop (𝓝 P) →
    ∃ (t : ℕ → ℕ) (Q : ProbabilityMeasure (X × (ℕ → GaussianCovarianceCone (Option I)))),
      StrictMono t ∧ Q.map Prod.fst = P ∧
      (∀ᵐ xy ∂(Q : Measure (X × (ℕ → GaussianCovarianceCone (Option I)))), ∀ j,
        xy.2 j ∈ gaussianCovarianceEntryBox (sphericalEntropyPowerCovariance p)) ∧
      Tendsto (fun n ↦ observationLaw (fullOrientedLineAnchorLaw (W (t n) + 1) (L (t n)))
        ((hH (t n)).prodMk (measurable_periodicOrderedEntropyPowerCovariances p left (s (t n)) (z (t n)))))
        atTop (𝓝 Q) ∧
      Tendsto (fun n ↦ observationLaw (fullOrientedLineAnchorLaw (W (t n) + 1) (L (t n)))
        (measurable_periodicOrderedEntropyPowerObservation (hH (t n)) p left (s (t n)) (z (t n))))
        atTop (𝓝 (orderedRankGaussianMarkedLaw Q)) := by
  intro s hWeak
  let A := ℕ → GaussianCovarianceCone (Option I)
  let μ n := fullOrientedLineAnchorLaw (W n + 1) (L n)
  let F n x := (H n x, periodicOrderedEntropyPowerCovariances p left (s n) (z n) x)
  have hF n : Measurable (F n) := (hH n).prodMk (measurable_periodicOrderedEntropyPowerCovariances p left (s n) (z n))
  let T n := observationLaw (μ n) (hF n)
  have hFirst : Tendsto (fun n ↦ (T n).map Prod.fst) atTop (𝓝 P) := by
    apply hWeak.congr
    intro n
    apply ProbabilityMeasure.toMeasure_injective
    exact (Measure.map_map measurable_fst (hF n)).symm
  let K : Set A := univ.pi (fun _ ↦ gaussianCovarianceEntryBox (sphericalEntropyPowerCovariance p))
  have hK : IsCompact K := isCompact_univ_pi (fun _ ↦ isCompact_gaussianCovarianceEntryBox _)
  have hSupp n : ∀ᵐ a ∂(T n : Measure (X × A)), a.2 ∈ K := by
    apply (ae_map_iff (hF n).aemeasurable (measurable_snd hK.isClosed.measurableSet)).mpr
    filter_upwards [ae_periodicOrderedEntropyPowerCovariances_mem_entryBox (hL n) p left (s n) (z n)] with x hx
    exact Set.mem_pi.mpr (fun q _ ↦ hx q)
  obtain ⟨t, Q, ht, hP, hConv⟩ := exists_probabilityMeasure_prod_subsequence_of_compact_snd T P hFirst K hK hSupp
  have hQ : ∀ᵐ xy ∂(Q : Measure (X × A)), xy.2 ∈ K := by
    let : PseudoMetricSpace (X × A) := pseudoMetrizableSpacePseudoMetric _
    exact ae_mem_closed_of_tendsto_probabilityMeasure (hK.isClosed.preimage continuous_snd)
      hConv (fun n ↦ hSupp (t n))
  have ht' := ht.tendsto_atTop
  letI : ∀ n, NeZero ((L ∘ t) n) := fun n ↦ inferInstanceAs (NeZero (L (t n)))
  letI : ∀ n, NeZero (Fintype.card (Site ((W ∘ t) n + 1) ((L ∘ t) n))) := fun n ↦
    inferInstanceAs (NeZero (Fintype.card (Site (W (t n) + 1) (L (t n)))))
  refine ⟨t, Q, ht, hP, hQ.mono (fun _ hx q ↦ Set.mem_pi.mp hx q (mem_univ q)), hConv, ?_⟩
  exact tendsto_periodicOrderedEntropyPowerLaw_of_covariances hRadial hCoupling hLower hδ hδ'
    (W ∘ t) (L ∘ t) (fun n ↦ hL (t n)) (hW.comp ht') (hN.comp ht') (hScale.comp ht')
    (z ∘ t) (fun n ↦ hz (t n)) p hp left (fun n ↦ hH (t n)) (fun n ↦ hHI (t n)) hConv

end NHBandPoisson
