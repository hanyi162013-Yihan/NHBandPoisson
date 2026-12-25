module

public import NHBandPoisson.PeriodicOrderedEntropyPowerReadout

/-! Joint covariance and geometry convergence determines the weak
limit of the entire ordered entropy and power mark sequence. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped Topology Matrix.Norms.L2Operator

set_option synthInstance.maxSize 1024

namespace NHBandPoisson

variable {I X : Type*} [Fintype I] [DecidableEq I]
variable [PseudoMetricSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]

set_option maxHeartbeats 2300000 in
theorem tendsto_periodicOrderedEntropyPowerLaw_of_covariances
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
    {Q : ProbabilityMeasure (X × (ℕ → GaussianCovarianceCone (Option I)))} :
    let s n := Real.sqrt (((((W n + 1) * L n) : ℕ) : ℝ) * bulkMeanDensityLimit (W n + 1) (z n))
    Tendsto (fun n ↦ observationLaw (fullOrientedLineAnchorLaw (W n + 1) (L n))
      ((hH n).prodMk (measurable_periodicOrderedEntropyPowerCovariances p left (s n) (z n))))
      atTop (𝓝 Q) →
    Tendsto (fun n ↦ observationLaw (fullOrientedLineAnchorLaw (W n + 1) (L n))
      (measurable_periodicOrderedEntropyPowerObservation (hH n) p left (s n) (z n))) atTop
      (𝓝 (orderedRankGaussianMarkedLaw Q)) := by
  intro s hCov
  let K := GaussianCovarianceCone (Option I)
  let V := EuclideanSpace ℝ (Option I)
  let μ n := fullOrientedLineAnchorLaw (W n + 1) (L n)
  let C n := periodicOrderedEntropyPowerCovariances (W := W n) (L := L n) p left (s n) (z n)
  have hC n : Measurable (C n) := measurable_periodicOrderedEntropyPowerCovariances p left (s n) (z n)
  let Z n := observationLaw (μ n) (measurable_periodicOrderedEntropyPowerObservation (hH n) p left (s n) (z n))
  change Tendsto Z atTop (𝓝 (orderedRankGaussianMarkedLaw Q))
  apply tendsto_probabilityMeasure_of_orderedPrefixes Z _
  intro m
  let P := readOrderedPrefix (X := X) (Y := K) m
  let A : X × (Fin m → K) → X × GaussianCovarianceCone (Fin m × Option I) := Prod.map id rankBlockCovariance
  have hP : Continuous P := continuous_readOrderedPrefix m
  have hA : Continuous A := continuous_id.prodMap continuous_rankBlockCovariance
  let Qm := Q.map P
  have hPre := (ProbabilityMeasure.continuous_map hP).continuousAt.tendsto.comp hCov
  have hComb := (ProbabilityMeasure.continuous_map hA).continuousAt.tendsto.comp hPre
  let r n (i : Fin m) := rankIndexWithFallback (Fintype.card (Site (W n + 1) (L n))) i.val
  have hr : ∀ᶠ n in atTop, ∀ i : Fin m, (r n i).val = i.val := by
    filter_upwards [hN.eventually_ge_atTop m] with n hn i
    apply rankIndexWithFallback_val_eq
    rw [card_site]
    exact i.isLt.trans_le hn
  let left' (i : Fin m) := left i.val
  let a : Fin m × Option I → Option I := Prod.snd
  let g : Fin m × Option I → Fin m := Prod.fst
  have hFC : Tendsto (fun n ↦ observationLaw (μ n)
      ((hH n).prodMk (measurable_periodicRankFullScoreCovariance (reindexedSphericalEntropyPowerCovariance p a)
        (entropyPowerWeightOrder p ∘ a) g left' (s n) (z n) (r n)))) atTop (𝓝 (Qm.map A)) := by
    apply hComb.congr
    intro n
    apply ProbabilityMeasure.toMeasure_injective
    change ((((μ n).map (fun x ↦ (H n x, C n x))).map P).map A) =
      (μ n).map (fun x ↦ (H n x, periodicRankFullScoreCovariance (reindexedSphericalEntropyPowerCovariance p a)
        (entropyPowerWeightOrder p ∘ a) g left' (s n) (z n) (r n) x))
    have hFirst : Measurable (fun x ↦ (H n x, C n x)) := (hH n).prodMk (hC n)
    rw [Measure.map_map hP.measurable hFirst, Measure.map_map hA.measurable (hP.measurable.comp hFirst)]
    exact Measure.map_congr (Eventually.of_forall fun x ↦ Prod.ext rfl
      (periodicRankFullScoreCovariance_eq_orderedEntropyPowerPrefix p left (s n) (z n) x m).symm)
  have hFinite := tendsto_periodicGroupedReindexedEntropyPowerLaw_of_covariance
    hRadial hCoupling hLower hδ hδ' W L hL hW hN hScale z hz Fin.val Fin.val_injective r hr p hp a g left' hH hHI hFC
  let B : X × EuclideanSpace ℝ (Fin m × Option I) → X × (Fin m → V) := Prod.map id splitGaussianRanks
  have hB : Continuous B := continuous_id.prodMap continuous_splitGaussianRanks
  rw [map_orderedRankGaussianMarkedLaw_prefix, finiteRankGaussianMarkedLaw_eq_blockCovariance]
  apply ((ProbabilityMeasure.continuous_map hB).continuousAt.tendsto.comp hFinite).congr
  intro n
  apply ProbabilityMeasure.toMeasure_injective
  let F := periodicGroupedFullScoreObservation (H n) (entropyPowerWeightOrder p ∘ a) g
    (reindexedSphericalEntropyPowerFluctuation p a (W n)) left' (s n) (z n) (r n)
  let T := periodicOrderedEntropyPowerObservation (H n) p left (s n) (z n)
  have hF : Measurable F := measurable_periodicGroupedFullScoreObservation (hH n) _ _
    (continuous_reindexedSphericalEntropyPowerFluctuation p a _).measurable _ _ _ _
  have hT : Measurable T := measurable_periodicOrderedEntropyPowerObservation (hH n) p left (s n) (z n)
  change (((μ n).map F).map B) = (((μ n).map T).map (readOrderedPrefix m))
  rw [Measure.map_map hB.measurable hF, Measure.map_map (continuous_readOrderedPrefix m).measurable hT]
  exact Measure.map_congr (Eventually.of_forall fun x ↦
    periodicGroupedFullEntropyPower_split_eq_orderedPrefix (H n) p left (s n) (z n) m x)

end NHBandPoisson
