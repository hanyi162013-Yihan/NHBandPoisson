module

public import NHBandPoisson.PeriodicGroupedFullEntropyPowerLimit
public import NHBandPoisson.PeriodicGroupedScoreSubsequence

/-! Weak convergence of the observed geometry suffices to extract
joint entropy and power mark subsequences with compact, rank-separated covariance. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped Topology Matrix.Norms.L2Operator

set_option synthInstance.maxSize 1024

namespace NHBandPoisson

variable {I X : Type*} [Fintype I] [DecidableEq I]
variable [MetricSpace X] [CompleteSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]

set_option maxHeartbeats 2500000 in
theorem exists_periodicGroupedFullEntropyPowerLaw_subsequence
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
    {P : ProbabilityMeasure X} :
    let s n := Real.sqrt (((((W n + 1) * L n) : ℕ) : ℝ) * bulkMeanDensityLimit (W n + 1) (z n))
    Tendsto (fun n ↦ observationLaw (fullOrientedLineAnchorLaw (W n + 1) (L n)) (hH n)) atTop (𝓝 P) →
    ∃ (t : ℕ → ℕ) (Q : ProbabilityMeasure (X × GaussianCovarianceCone (Option I))),
      StrictMono t ∧ Q.map Prod.fst = P ∧
      (∀ᵐ xy ∂(Q : Measure (X × GaussianCovarianceCone (Option I))), xy.2 ∈ covarianceSeparatingGroups g) ∧
      Tendsto (fun n ↦ observationLaw (fullOrientedLineAnchorLaw (W (t n) + 1) (L (t n)))
        ((hH (t n)).prodMk
          (measurable_periodicRankFullScoreCovariance (sphericalEntropyPowerCovarianceCone p) (entropyPowerWeightOrder p) g left (s (t n)) (z (t n)) (r (t n))))) atTop (𝓝 Q) ∧
      Tendsto (fun n ↦ observationLaw (fullOrientedLineAnchorLaw (W (t n) + 1) (L (t n)))
        (measurable_periodicGroupedFullScoreObservation (hH (t n)) (entropyPowerWeightOrder p) g
          (continuous_centeredSphericalEntropyPowerFluctuation p (W (t n))).measurable left (s (t n)) (z (t n)) (r (t n))))
        atTop (𝓝 (gaussianCovarianceMarkedLaw Q)) := by
  intro s hWeak
  have he (i : Option I) : entropyPowerWeightOrder p i ≠ 0 := by
    cases i with
    | none => exact one_ne_zero
    | some i => exact hp i
  obtain ⟨C, hC₁, hC₂, hMoment⟩ := exists_centeredSphericalEntropyPower_meanSquareCoupling p
  exact exists_periodicGroupedFullScoreLaw_subsequence hRadial hCoupling hLower hδ hδ'
    W L hL hW hN hScale z hz q hq r hr (sphericalEntropyPowerCovarianceCone p) (entropyPowerWeightOrder p) he g
    (fun n ↦ (continuous_centeredSphericalEntropyPowerFluctuation p n).measurable)
    (abs_centeredSphericalEntropyPowerCoordinate_le p)
    (memLp_centeredSphericalEntropyPowerFluctuationLaw_coordinate p)
    (integral_centeredSphericalEntropyPowerFluctuationLaw_coordinate p)
    C hC₁ hC₂ hMoment left hH hHI hWeak

end NHBandPoisson
