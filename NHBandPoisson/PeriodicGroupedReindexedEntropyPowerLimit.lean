module

public import NHBandPoisson.PeriodicGroupedFullEntropyPowerLimit
public import NHBandPoisson.SphericalEntropyPowerReindex

/-! Every selected rank can carry entropy and any prescribed family of
power marks. Distinct rank neighborhoods use separate spherical draws. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped Topology Matrix.Norms.L2Operator

set_option synthInstance.maxSize 1024

namespace NHBandPoisson

variable {I J X : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
variable [PseudoMetricSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]

set_option maxHeartbeats 1900000 in
theorem tendsto_periodicGroupedReindexedEntropyPowerLaw_of_covariance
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
    (p : I → ℕ) (hp : ∀ i, p i ≠ 0) (t : J → Option I) (g : J → Fin k) (left : Fin k → Bool)
    {H : ∀ n, FullAnchorInput (W n + 1) (L n) → X} (hH : ∀ n, Measurable (H n))
    (hHI : ∀ n U x, H n (unitaryFamilyAnchorInput U x) = H n x)
    {Q : ProbabilityMeasure (X × GaussianCovarianceCone J)} :
    let s n := Real.sqrt (((((W n + 1) * L n) : ℕ) : ℝ) * bulkMeanDensityLimit (W n + 1) (z n))
    Tendsto (fun n ↦ observationLaw (fullOrientedLineAnchorLaw (W n + 1) (L n))
      ((hH n).prodMk (measurable_periodicRankFullScoreCovariance (reindexedSphericalEntropyPowerCovariance p t) (entropyPowerWeightOrder p ∘ t) g left (s n) (z n) (r n))))
      atTop (𝓝 Q) →
    Tendsto (fun n ↦ observationLaw (fullOrientedLineAnchorLaw (W n + 1) (L n))
      (measurable_periodicGroupedFullScoreObservation (hH n) (entropyPowerWeightOrder p ∘ t) g
        (continuous_reindexedSphericalEntropyPowerFluctuation p t (W n)).measurable left (s n) (z n) (r n)))
      atTop (𝓝 (gaussianCovarianceMarkedLaw Q)) := by
  intro s hCov
  have he (j : J) : (entropyPowerWeightOrder p ∘ t) j ≠ 0 := by
    change entropyPowerWeightOrder p (t j) ≠ 0
    cases h : t j with
    | none => exact one_ne_zero
    | some i => exact hp i
  obtain ⟨C, hC₁, hC₂, hMoment⟩ := exists_reindexedSphericalEntropyPower_meanSquareCoupling p t
  exact tendsto_periodicGroupedFullScoreLaw_of_covariance hRadial hCoupling hLower hδ hδ'
    W L hL hW hN hScale z hz q hq r hr (reindexedSphericalEntropyPowerCovariance p t)
    (entropyPowerWeightOrder p ∘ t) he g
    (fun n ↦ (continuous_reindexedSphericalEntropyPowerFluctuation p t n).measurable)
    (fun n j u hu ↦ abs_centeredSphericalEntropyPowerCoordinate_le p n (t j) u hu)
    (memLp_reindexedSphericalEntropyPowerLaw_coordinate p t)
    (integral_reindexedSphericalEntropyPowerLaw_coordinate p t)
    C hC₁ hC₂ hMoment left hH hHI hCov

end NHBandPoisson
