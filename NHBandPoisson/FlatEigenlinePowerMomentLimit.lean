module

public import NHBandPoisson.FlatProfileUniformTolerance
public import NHBandPoisson.ObservationPairWithConstantLimit

/-! For flat block profiles the whole-eigenline fluctuations are
independent of the limiting geometry and have the spherical covariance. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped Topology Matrix Matrix.Norms.L2Operator

namespace NHBandPoisson

universe u v

variable {I : Type u} [Fintype I] [DecidableEq I]

def singleBlockPowerCovariance (p : I → ℕ) : GaussianCovarianceCone I :=
  ⟨sphericalPowerMomentCovariance p, posSemidef_sphericalPowerMomentCovariance p⟩

theorem tendsto_sitePowerMomentProjectorCovariance_of_flat (p : I → ℕ)
    (L : ℕ → ℕ) (hL : ∀ n, 0 < L n) (m : ∀ n, Fin (L n) → ℝ)
    (hFlat : ∀ ε > 0, ∀ᶠ n in atTop, ∀ j, |(L n : ℝ) * m n j - 1| ≤ ε) :
    Tendsto (fun n ↦ sitePowerMomentProjectorCovariance p (m n)) atTop (𝓝 (singleBlockPowerCovariance p)) := by
  apply tendsto_subtype_rng.mpr
  refine tendsto_pi_nhds.mpr (fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_)
  change Tendsto (fun n ↦ sphericalPowerMomentCovariance p i j *
    powerWeightGram (fun k ↦ unitBlockPowerWeights (p k) (m n)) i j) atTop
    (𝓝 (sphericalPowerMomentCovariance p i j))
  simpa only [mul_one] using
    (tendsto_powerWeightGram_of_flat p L hL m hFlat i j).const_mul (sphericalPowerMomentCovariance p i j)

theorem exists_flatProfileTolerance_for_powerCovariance (p : I → ℕ)
    {U : Set (GaussianCovarianceCone I)} (hU : U ∈ 𝓝 (singleBlockPowerCovariance p)) :
    ∃ η > 0, ∀ L : ℕ, 0 < L → ∀ m : Fin L → ℝ,
      (∀ b, |(L : ℝ) * m b - 1| ≤ η) → sitePowerMomentProjectorCovariance p m ∈ U :=
  exists_flatProfileTolerance_of_sequenceLimit (fun _ m ↦ sitePowerMomentProjectorCovariance p m)
    (singleBlockPowerCovariance p) (tendsto_sitePowerMomentProjectorCovariance_of_flat p) hU

theorem gaussianCovarianceMarkedLaw_map_constant {X : Type*}
    [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
    (P : ProbabilityMeasure X) (K : GaussianCovarianceCone I) :
    gaussianCovarianceMarkedLaw (P.map (fun x ↦ (x, K))) =
      P.prod (zeroMeanMultivariateGaussianLaw K.val) := by
  let V := EuclideanSpace ℝ I
  let μ := (P : Measure X)
  let ν := stdGaussian V
  let A (x : X) := (x, K)
  let B (x : V) := sampleGaussianAtCovariance (K, x)
  have hA : Measurable A := measurable_id.prodMk measurable_const
  have hB : Measurable B := continuous_sampleGaussianAtCovariance.measurable.comp
    (measurable_const.prodMk measurable_id)
  apply ProbabilityMeasure.toMeasure_injective
  change ((μ.map A).prod ν).map gaussianCovarianceReadout = μ.prod (multivariateGaussian (0 : V) K.val)
  rw [← Measure.map_id (μ := ν), Measure.map_prod_map μ ν hA measurable_id,
    Measure.map_map continuous_gaussianCovarianceReadout.measurable (hA.prodMap measurable_id)]
  change (μ.prod ν).map (Prod.map id B) = μ.prod (multivariateGaussian (0 : V) K.val)
  rw [← Measure.map_prod_map μ ν measurable_id hB, Measure.map_id,
    map_stdGaussian_sampleGaussianAtCovariance]

set_option maxHeartbeats 1550000 in
theorem tendsto_eigenlineSitePowerMomentJointLaw_of_flat {X : Type v}
    [PseudoMetricSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    (p : I → ℕ) (N L : ℕ → ℕ) (hL : ∀ n, 0 < L n)
    (M : ∀ n, ProbabilityMeasure (EigenpairMark (N n + 1) (L n)))
    (hJoint : EigenlineSitePowerMomentJointLimit.{u, v} p N L M)
    {R : ∀ n, (ℂ × (Fin (L n) → ℝ)) → X} (hR : ∀ n, Measurable (R n))
    {H : ProbabilityMeasure X}
    (hWeak : Tendsto (fun n ↦ (M n).map (R n ∘ spectralAndBlockMasses)) atTop (𝓝 H))
    (hFlat : ∀ ε > 0, Tendsto (fun n ↦ (M n : Measure (EigenpairMark (N n + 1) (L n))).real
      {e | ∃ b, ε < |(L n : ℝ) * markedBlockMass e.2 b - 1|}) atTop (𝓝 0)) :
    Tendsto (fun n ↦ observationLaw (M n : Measure (EigenpairMark (N n + 1) (L n)))
        (((hR n).comp measurable_spectralAndBlockMasses).prodMk
          ((measurable_markedSitePowerMomentVector p (N n)).comp measurable_snd)))
      atTop (𝓝 (H.prod (sphericalPowerGaussianLaw p))) := by
  let A n (e : EigenpairMark (N n + 1) (L n)) := R n (spectralAndBlockMasses e)
  let B n (e : EigenpairMark (N n + 1) (L n)) := sitePowerMomentProjectorCovariance p (markedBlockMass e.2)
  let K := singleBlockPowerCovariance p
  have hA n : Measurable (A n) := (hR n).comp measurable_spectralAndBlockMasses
  have hB n : Measurable (B n) := (measurable_sitePowerMomentProjectorCovariance p).comp
    (Measurable.of_eval fun b ↦ (continuous_markedBlockMass b).measurable.comp measurable_snd)
  have hCov (ε : ℝ) (hε : 0 < ε) :
      Tendsto (fun n ↦ (M n : Measure (EigenpairMark (N n + 1) (L n))).real
        {e | ε < dist (B n e) K}) atTop (𝓝 0) := by
    obtain ⟨η, hη, hNear⟩ := exists_flatProfileTolerance_for_powerCovariance p (Metric.ball_mem_nhds K hε)
    refine squeeze_zero (fun n ↦ measureReal_nonneg) (fun n ↦ ?_) (hFlat η hη)
    apply measureReal_mono _ (measure_ne_top _ _)
    intro e he
    by_contra hBad
    have hNear' : B n e ∈ Metric.ball K ε :=
      hNear (L n) (hL n) (markedBlockMass e.2) fun b ↦ le_of_not_gt (fun h ↦ hBad ⟨b, h⟩)
    exact (not_lt_of_ge (Metric.mem_ball.mp hNear').le) he
  have hPair := tendsto_pairObservationLaw_of_constant_second (fun n ↦ (M n : Measure (EigenpairMark (N n + 1) (L n))))
    hA hB H K hWeak hCov
  have hT := hJoint (X := X) hR hPair
  rw [gaussianCovarianceMarkedLaw_map_constant] at hT
  exact hT

end NHBandPoisson
