module

public import NHBandPoisson.SphericalEntropySecondMoment
public import NHBandPoisson.WeightedParticipationJointProfiles

/-! Arbitrary unit-normalized, geometry-dependent block weights
preserve the spherical entropy Gaussian limit. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace NHBandPoisson

theorem integral_id_centeredSphericalEntropyFluctuationLaw (n : ℕ) :
    (∫ x : ℝ, x ∂(centeredSphericalEntropyFluctuationLaw n : Measure ℝ)) = 0 := by
  change (∫ x : ℝ, x ∂(sphericalCoordinateShareLaw (n + 1)).map (centeredSphericalEntropyFluctuation n)) = 0
  rw [integral_map (continuous_centeredSphericalEntropyFluctuation n).measurable.aemeasurable
    (f := fun x : ℝ ↦ x) measurable_id.aestronglyMeasurable, integral_centeredSphericalEntropyFluctuation]

theorem tendsto_weightedSphericalEntropyJointLaw {A : ℕ → Type*} {X : Type*}
    [∀ n, MeasurableSpace (A n)] [PseudoMetricSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X]
    (N L : ℕ → ℕ) (hN : Tendsto N atTop atTop)
    (P : ∀ n, ProbabilityMeasure (A n)) {Q : ProbabilityMeasure X}
    {R : ∀ n, A n → X} (hR : ∀ n, Measurable (R n))
    (hWeak : Tendsto (fun n ↦ (P n).map (R n)) atTop (𝓝 Q))
    {w : ∀ n, A n → Fin (L n) → ℝ} (hw : ∀ n, Measurable (w n))
    (hNorm : ∀ n, ∀ᵐ a ∂(P n : Measure (A n)), (∑ i, (w n a i) ^ 2) = 1) :
    Tendsto (fun n ↦ observationLaw ((P n : Measure (A n)).prod (blockCoordinateShareLaw (N n + 1) (L n)))
      (measurable_weightedProductReadout (hR n) (hw n) (continuous_centeredSphericalEntropyFluctuation (N n)).measurable))
      atTop (𝓝 (Q.prod sphericalEntropyGaussianLaw)) :=
  tendsto_weightedCenteredScoreJointLaw N L hN (fun n ↦ sphericalCoordinateShareLaw (n + 1))
    (fun n ↦ (continuous_centeredSphericalEntropyFluctuation n).measurable)
    exponentialEntropyScoreVariance.toNNReal memLp_id_centeredSphericalEntropyFluctuationLaw_two
    integral_id_centeredSphericalEntropyFluctuationLaw exists_centeredSphericalEntropy_meanSquareCoupling
    P hR hWeak hw hNorm

end NHBandPoisson
