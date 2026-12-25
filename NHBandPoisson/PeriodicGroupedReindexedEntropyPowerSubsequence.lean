module

public import NHBandPoisson.PeriodicGroupedReindexedEntropyPowerLimit
public import NHBandPoisson.PeriodicGroupedScoreSubsequence

/-! Weak convergence of the observed geometry suffices to extract
joint entropy and power marks at every selected rank with compact, rank-separated covariance. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped Topology Matrix.Norms.L2Operator

set_option synthInstance.maxSize 1024

namespace NHBandPoisson

variable {I J X : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
variable [MetricSpace X] [CompleteSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]

set_option maxHeartbeats 2500000 in
theorem exists_periodicGroupedReindexedEntropyPowerLaw_subsequence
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
    (p : I → ℕ) (hp : ∀ i, p i ≠ 0) (a : J → Option I) (g : J → Fin k) (left : Fin k → Bool)
    {H : ∀ n, FullAnchorInput (W n + 1) (L n) → X} (hH : ∀ n, Measurable (H n))
    (hHI : ∀ n U x, H n (unitaryFamilyAnchorInput U x) = H n x)
    {P : ProbabilityMeasure X} :
    let s n := Real.sqrt (((((W n + 1) * L n) : ℕ) : ℝ) * bulkMeanDensityLimit (W n + 1) (z n))
    Tendsto (fun n ↦ observationLaw (fullOrientedLineAnchorLaw (W n + 1) (L n)) (hH n)) atTop (𝓝 P) →
    ∃ (t : ℕ → ℕ) (Q : ProbabilityMeasure (X × GaussianCovarianceCone J)),
      StrictMono t ∧ Q.map Prod.fst = P ∧
      (∀ᵐ xy ∂(Q : Measure (X × GaussianCovarianceCone J)), xy.2 ∈ covarianceSeparatingGroups g) ∧
      Tendsto (fun n ↦ observationLaw (fullOrientedLineAnchorLaw (W (t n) + 1) (L (t n)))
        ((hH (t n)).prodMk
          (measurable_periodicRankFullScoreCovariance (reindexedSphericalEntropyPowerCovariance p a) (entropyPowerWeightOrder p ∘ a) g left (s (t n)) (z (t n)) (r (t n))))) atTop (𝓝 Q) ∧
      Tendsto (fun n ↦ observationLaw (fullOrientedLineAnchorLaw (W (t n) + 1) (L (t n)))
        (measurable_periodicGroupedFullScoreObservation (hH (t n)) (entropyPowerWeightOrder p ∘ a) g
          (continuous_reindexedSphericalEntropyPowerFluctuation p a (W (t n))).measurable left (s (t n)) (z (t n)) (r (t n))))
        atTop (𝓝 (gaussianCovarianceMarkedLaw Q)) := by
  intro s hWeak
  have he (j : J) : (entropyPowerWeightOrder p ∘ a) j ≠ 0 := by
    change entropyPowerWeightOrder p (a j) ≠ 0
    cases h : a j with
    | none => exact one_ne_zero
    | some i => exact hp i
  obtain ⟨C, hC₁, hC₂, hMoment⟩ := exists_reindexedSphericalEntropyPower_meanSquareCoupling p a
  exact exists_periodicGroupedFullScoreLaw_subsequence hRadial hCoupling hLower hδ hδ'
    W L hL hW hN hScale z hz q hq r hr (reindexedSphericalEntropyPowerCovariance p a) (entropyPowerWeightOrder p ∘ a) he g
    (fun n ↦ (continuous_reindexedSphericalEntropyPowerFluctuation p a n).measurable)
    (fun n j u hu ↦ abs_centeredSphericalEntropyPowerCoordinate_le p n (a j) u hu)
    (memLp_reindexedSphericalEntropyPowerLaw_coordinate p a)
    (integral_reindexedSphericalEntropyPowerLaw_coordinate p a)
    C hC₁ hC₂ hMoment left hH hHI hWeak

end NHBandPoisson
