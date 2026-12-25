module

public import NHBandPoisson.RandomProfileGaussianLimit

/-! Under random profiles, the limiting power-moment vector is Gaussian
conditionally on the limiting covariance. This retains correlations with
any jointly observed geometry. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory
open scoped Topology Matrix

namespace NHBandPoisson

variable {I : Type*} [Fintype I] [DecidableEq I]

def profilePowerMomentCovariance {J : Type*} [Fintype J] (p : I → ℕ) (w : I → J → ℝ) :
    GaussianCovarianceCone I :=
  ⟨weightedPowerMomentCovariance p w, posSemidef_weightedPowerMomentCovariance p w⟩

theorem measurable_profilePowerMomentCovariance {A J : Type*} [MeasurableSpace A] [Fintype J]
    (p : I → ℕ) {w : A → I → J → ℝ} (hw : Measurable w) :
    Measurable (fun x ↦ profilePowerMomentCovariance p (w x)) :=
  measurable_profileGaussianCovariance _ (posSemidef_sphericalPowerMomentCovariance p) hw

set_option maxHeartbeats 2400000 in
theorem tendsto_weightedSphericalPowerMomentJointLaw_of_covariance_family
    {A J : ℕ → Type*} {X : Type*} [∀ n, Fintype (J n)]
    [∀ n, MeasurableSpace (A n)] [PseudoMetricSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X]
    (p : I → ℕ) (N : ℕ → ℕ) (hN : Tendsto N atTop atTop)
    (P : ∀ n, ProbabilityMeasure (A n))
    {R : ∀ n, A n → X} (hR : ∀ n, Measurable (R n))
    {w : ∀ n, A n → I → J n → ℝ} (hw : ∀ n, Measurable (w n))
    (hNorm : ∀ n, ∀ᵐ a ∂(P n : Measure (A n)), ∀ i, (∑ j, (w n a i j) ^ 2) = 1)
    {Q : ProbabilityMeasure (X × GaussianCovarianceCone I)}
    (hWeak : Tendsto (fun n ↦ (P n).map (fun a ↦ (R n a, profilePowerMomentCovariance p (w n a))))
      atTop (𝓝 Q)) :
    Tendsto (fun n ↦ observationLaw ((P n : Measure (A n)).prod (Measure.pi fun _ : J n ↦ sphericalCoordinateShareLaw (N n + 1)))
        (measurable_coordinateWeightedProfileReadout (hR n) (hw n)
          (continuous_centeredSphericalPowerMomentFluctuation p (N n)).measurable))
      atTop (𝓝 (gaussianCovarianceMarkedLaw Q)) := by
  obtain ⟨C, hC₁, hC₂, hMoment⟩ := exists_centeredSphericalPowerMoment_meanSquareCoupling p
  exact tendsto_coordinateWeightedProfileLaw_of_covariance _ (posSemidef_sphericalPowerMomentCovariance p)
    (fun n ↦ sphericalCoordinateShareLaw (N n + 1))
    (fun n ↦ (continuous_centeredSphericalPowerMomentFluctuation p (N n)).measurable)
    (fun n ↦ memLp_centeredSphericalPowerMomentFluctuationLaw_coordinate p (N n))
    (fun n ↦ integral_centeredSphericalPowerMomentFluctuationLaw_coordinate p (N n))
    (C ∘ N) (fun n ↦ hC₁ (N n)) (fun n ↦ hC₂ (N n)) (hMoment.comp hN) P hR hw hNorm hWeak

set_option maxHeartbeats 2400000 in
theorem tendsto_weightedSphericalPowerMomentJointLaw_of_covariance {A : ℕ → Type*} {X : Type*}
    [∀ n, MeasurableSpace (A n)] [PseudoMetricSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X]
    (p : I → ℕ) (N L : ℕ → ℕ) (hN : Tendsto N atTop atTop)
    (P : ∀ n, ProbabilityMeasure (A n))
    {R : ∀ n, A n → X} (hR : ∀ n, Measurable (R n))
    {w : ∀ n, A n → I → Fin (L n) → ℝ} (hw : ∀ n, Measurable (w n))
    (hNorm : ∀ n, ∀ᵐ a ∂(P n : Measure (A n)), ∀ i, (∑ j, (w n a i j) ^ 2) = 1)
    {Q : ProbabilityMeasure (X × GaussianCovarianceCone I)}
    (hWeak : Tendsto (fun n ↦ (P n).map (fun a ↦ (R n a, profilePowerMomentCovariance p (w n a))))
      atTop (𝓝 Q)) :
    Tendsto (fun n ↦ observationLaw ((P n : Measure (A n)).prod (blockCoordinateShareLaw (N n + 1) (L n)))
        (measurable_coordinateWeightedProfileReadout (hR n) (hw n)
          (continuous_centeredSphericalPowerMomentFluctuation p (N n)).measurable))
      atTop (𝓝 (gaussianCovarianceMarkedLaw Q)) :=
  tendsto_weightedSphericalPowerMomentJointLaw_of_covariance_family
    (J := fun n ↦ Fin (L n)) p N hN P hR hw hNorm hWeak

end NHBandPoisson
