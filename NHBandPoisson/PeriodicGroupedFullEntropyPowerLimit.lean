module

public import NHBandPoisson.PeriodicGroupedFullScoreLimit
public import NHBandPoisson.PeriodicGroupedEntropyPowerTruncation

/-! Whole-eigenline entropy and power fluctuation marks retain the
within-rank covariance of their full block-mass profiles. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped ENNReal Topology Matrix.Norms.L2Operator

set_option synthInstance.maxSize 1024

namespace NHBandPoisson

theorem entropyPowerLocalizationError_le (W L i m : ℕ)
    (hW : 0 < W) (hL : 0 < L) (hi : i ≤ m) :
    let N := ((W * L : ℕ) : ℝ)
    let K := 3 * (m + 1) + 3
    let η := N * (N ^ (-((K : ℕ) : ℝ))) ^ 2
    4 * (W : ℝ) ^ (i + 2) * η * ((L : ℝ) ^ i + (L : ℝ) ^ (2 * i)) ≤ 8 / N :=
  scoreLocalizationError_le W L i m hW hL hi

variable {I X : Type*} [Fintype I] [DecidableEq I]
variable [PseudoMetricSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]

set_option maxHeartbeats 2300000 in
theorem tendsto_periodicGroupedFullEntropyPowerLaw_of_covariance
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
    (p : I → ℕ) (hp : ∀ i, p i ≠ 0) (g : Option I → Fin k) (left : Fin k → Bool)
    {H : ∀ n, FullAnchorInput (W n + 1) (L n) → X} (hH : ∀ n, Measurable (H n))
    (hHI : ∀ n U x, H n (unitaryFamilyAnchorInput U x) = H n x)
    {Q : ProbabilityMeasure (X × GaussianCovarianceCone (Option I))} :
    let s n := Real.sqrt (((((W n + 1) * L n) : ℕ) : ℝ) * bulkMeanDensityLimit (W n + 1) (z n))
    Tendsto (fun n ↦ observationLaw (fullOrientedLineAnchorLaw (W n + 1) (L n))
      ((hH n).prodMk (measurable_periodicRankFullScoreCovariance (sphericalEntropyPowerCovarianceCone p) (entropyPowerWeightOrder p) g left (s n) (z n) (r n))))
      atTop (𝓝 Q) →
    Tendsto (fun n ↦ observationLaw (fullOrientedLineAnchorLaw (W n + 1) (L n))
      (measurable_periodicGroupedFullScoreObservation (hH n) (entropyPowerWeightOrder p) g
        (continuous_centeredSphericalEntropyPowerFluctuation p (W n)).measurable left (s n) (z n) (r n)))
      atTop (𝓝 (gaussianCovarianceMarkedLaw Q)) := by
  intro s hCov
  have he (i : Option I) : entropyPowerWeightOrder p i ≠ 0 := by
    cases i with
    | none => exact one_ne_zero
    | some i => exact hp i
  obtain ⟨C, hC₁, hC₂, hMoment⟩ := exists_centeredSphericalEntropyPower_meanSquareCoupling p
  exact tendsto_periodicGroupedFullScoreLaw_of_covariance hRadial hCoupling hLower hδ hδ'
    W L hL hW hN hScale z hz q hq r hr (sphericalEntropyPowerCovarianceCone p) (entropyPowerWeightOrder p) he g
    (fun n ↦ (continuous_centeredSphericalEntropyPowerFluctuation p n).measurable)
    (abs_centeredSphericalEntropyPowerCoordinate_le p)
    (memLp_centeredSphericalEntropyPowerFluctuationLaw_coordinate p)
    (integral_centeredSphericalEntropyPowerFluctuationLaw_coordinate p)
    C hC₁ hC₂ hMoment left hH hHI hCov

end NHBandPoisson
