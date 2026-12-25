module

public import NHBandPoisson.PeriodicGroupedFullPowerLimit
public import NHBandPoisson.GroupedPowerCovarianceSupport

/-! Weak convergence of the observed geometry suffices to extract
joint power-mark subsequences with compact, rank-separated covariance. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped Topology Matrix.Norms.L2Operator

set_option synthInstance.maxSize 1024

namespace NHBandPoisson

variable {I X : Type*} [Fintype I] [DecidableEq I]
variable [MetricSpace X] [CompleteSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]

set_option maxHeartbeats 2500000 in
theorem exists_periodicGroupedFullPowerLaw_subsequence
    (hRadial : BulkPeriodicSampledRadialFamilyMarkLaw)
    (hCoupling : BulkPeriodicNearestBlockProfileCoupling)
    (hLower : ∀ δ : ℝ, 0 < δ → δ < 1 → ∃ c > 0,
      ∀ W : ℕ, 1 ≤ W → ∀ z ∈ bulk δ, c ≤ bulkMeanDensityLimit W z)
    {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1) (W L : ℕ → ℕ)
    [∀ n, NeZero (L n)] [∀ n, NeZero (Fintype.card (Site (W n + 1) (L n)))]
    (hL : ∀ n, 4 ≤ L n) (hW : Tendsto W atTop atTop)
    (hN : Tendsto (fun n ↦ (W n + 1) * L n) atTop atTop)
    (hScale : Tendsto (fun n ↦ poissonBandwidthRatio (W n + 1) ((W n + 1) * L n)) atTop (𝓝 0))
    (z : ℕ → ℂ) (hz : ∀ n, z n ∈ bulk δ)
    {k : ℕ} (q : Fin k → ℕ) (hq : Injective q)
    (r : ∀ n, Fin k → Fin (Fintype.card (Site (W n + 1) (L n))))
    (hr : ∀ᶠ n in atTop, ∀ i, (r n i).val = q i)
    (p : I → ℕ) (hp : ∀ i, p i ≠ 0) (g : I → Fin k) (left : Fin k → Bool)
    {H : ∀ n, FullAnchorInput (W n + 1) (L n) → X} (hH : ∀ n, Measurable (H n))
    (hHI : ∀ n U x, H n (unitaryFamilyAnchorInput U x) = H n x)
    {P : ProbabilityMeasure X} :
    let s n := Real.sqrt (((((W n + 1) * L n) : ℕ) : ℝ) * bulkMeanDensityLimit (W n + 1) (z n))
    Tendsto (fun n ↦ observationLaw (fullOrientedLineAnchorLaw (W n + 1) (L n)) (hH n)) atTop (𝓝 P) →
    ∃ (t : ℕ → ℕ) (Q : ProbabilityMeasure (X × GaussianCovarianceCone I)),
      StrictMono t ∧ Q.map Prod.fst = P ∧
      (∀ᵐ xy ∂(Q : Measure (X × GaussianCovarianceCone I)), xy.2 ∈ covarianceSeparatingGroups g) ∧
      Tendsto (fun n ↦ observationLaw (fullOrientedLineAnchorLaw (W (t n) + 1) (L (t n)))
        ((hH (t n)).prodMk
          (measurable_periodicRankFullPowerCovariance p g left (s (t n)) (z (t n)) (r (t n))))) atTop (𝓝 Q) ∧
      Tendsto (fun n ↦ observationLaw (fullOrientedLineAnchorLaw (W (t n) + 1) (L (t n)))
        (measurable_periodicGroupedFullPowerObservation (hH (t n)) p g left (s (t n)) (z (t n)) (r (t n))))
        atTop (𝓝 (gaussianCovarianceMarkedLaw Q)) := by
  intro s hWeak
  let μ n := fullOrientedLineAnchorLaw (W n + 1) (L n)
  let C n := periodicRankFullPowerCovariance p g left (s n) (z n) (r n)
  let D n x := (H n x, C n x)
  have hD n : Measurable (D n) := (hH n).prodMk (measurable_periodicRankFullPowerCovariance _ _ _ _ _ _)
  let T n := observationLaw (μ n) (hD n)
  have hFirst : Tendsto (fun n ↦ (T n).map Prod.fst) atTop (𝓝 P) := by
    apply hWeak.congr
    intro n
    apply ProbabilityMeasure.toMeasure_injective
    exact (Measure.map_map measurable_fst (hD n)).symm
  let K := gaussianCovarianceEntryBox (sphericalPowerMomentCovariance p) ∩ covarianceSeparatingGroups g
  have hK : IsCompact K := (isCompact_gaussianCovarianceEntryBox _).inter_right (isClosed_covarianceSeparatingGroups g)
  have hSupp n : ∀ᵐ a ∂(T n : Measure (X × GaussianCovarianceCone I)), a.2 ∈ K := by
    apply (ae_map_iff (hD n).aemeasurable (measurable_snd hK.isClosed.measurableSet)).mpr
    filter_upwards [ae_periodicRankFullPowerCovariance_mem_entryBox (hL n) p g left (s n) (z n) (r n)] with x hx
    exact ⟨hx, groupedPowerMomentCovariance_mem_separatingGroups _ _ _⟩
  obtain ⟨t, Q, ht, hP, hConv⟩ := exists_probabilityMeasure_prod_subsequence_of_compact_snd T P hFirst K hK hSupp
  have hQ := ae_mem_closed_of_tendsto_probabilityMeasure (hK.isClosed.preimage continuous_snd)
    hConv (fun n ↦ hSupp (t n))
  have ht' := ht.tendsto_atTop
  letI : ∀ n, NeZero ((L ∘ t) n) := fun n ↦ inferInstanceAs (NeZero (L (t n)))
  letI : ∀ n, NeZero (Fintype.card (Site ((W ∘ t) n + 1) ((L ∘ t) n))) := fun n ↦
    inferInstanceAs (NeZero (Fintype.card (Site (W (t n) + 1) (L (t n)))))
  refine ⟨t, Q, ht, hP, hQ.mono (fun _ hx ↦ hx.2), hConv, ?_⟩
  exact tendsto_periodicGroupedFullPowerLaw_of_covariance hRadial hCoupling hLower hδ hδ'
    (W ∘ t) (L ∘ t) (fun n ↦ hL (t n)) (hW.comp ht') (hN.comp ht') (hScale.comp ht')
    (z ∘ t) (fun n ↦ hz (t n)) q hq (fun n ↦ r (t n)) (ht'.eventually hr)
    p hp g left (fun n ↦ hH (t n)) (fun n ↦ hHI (t n)) hConv

end NHBandPoisson
