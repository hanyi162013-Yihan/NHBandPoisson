module

public import NHBandPoisson.FlatEigenlinePowerMomentLimit
public import NHBandPoisson.EigenlineSiteWeightedBlockLimit

/-! Flat profiles make the block covariance deterministic and the
joint Gaussian fluctuation independent of the limiting geometry. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped Topology Matrix Matrix.Norms.L2Operator

namespace NHBandPoisson

universe u v

variable {I : Type u} [Fintype I] [DecidableEq I]

theorem tendsto_eigenlineWeightedBlockCovariance_of_flat (e : I → ℕ) (K : GaussianCovarianceCone I)
    (L : ℕ → ℕ) (hL : ∀ n, 0 < L n) (m : ∀ n, Fin (L n) → ℝ)
    (hFlat : ∀ ε > 0, ∀ᶠ n in atTop, ∀ j, |(L n : ℝ) * m n j - 1| ≤ ε) :
    Tendsto (fun n ↦ eigenlineWeightedBlockCovariance e K (m n)) atTop (𝓝 K) := by
  apply tendsto_subtype_rng.mpr
  refine tendsto_pi_nhds.mpr (fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_)
  change Tendsto (fun n ↦ K.val i j *
    powerWeightGram (fun k ↦ unitBlockPowerWeights (e k) (m n)) i j) atTop
    (𝓝 (K.val i j))
  simpa only [mul_one] using
    (tendsto_powerWeightGram_of_flat e L hL m hFlat i j).const_mul (K.val i j)

theorem exists_flatProfileTolerance_for_weightedBlockCovariance (e : I → ℕ) (K : GaussianCovarianceCone I)
    {U : Set (GaussianCovarianceCone I)} (hU : U ∈ 𝓝 K) :
    ∃ η > 0, ∀ L : ℕ, 0 < L → ∀ m : Fin L → ℝ,
      (∀ b, |(L : ℝ) * m b - 1| ≤ η) → eigenlineWeightedBlockCovariance e K m ∈ U :=
  exists_flatProfileTolerance_of_sequenceLimit (fun _ m ↦ eigenlineWeightedBlockCovariance e K m)
    K (tendsto_eigenlineWeightedBlockCovariance_of_flat e K) hU

set_option maxHeartbeats 1550000 in
theorem tendsto_eigenlineSiteWeightedBlockJointLaw_of_flat {X : Type v}
    [PseudoMetricSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    (e : I → ℕ) (K : GaussianCovarianceCone I)
    {g : ∀ n, (Fin (n + 1) → ℝ) → EuclideanSpace ℝ I} (hg : ∀ n, Measurable (g n))
    (N L : ℕ → ℕ) (hL : ∀ n, 0 < L n)
    (M : ∀ n, ProbabilityMeasure (EigenpairMark (N n + 1) (L n)))
    (hJoint : EigenlineSiteWeightedBlockJointLimit.{u, v} e K hg N L M)
    {R : ∀ n, (ℂ × (Fin (L n) → ℝ)) → X} (hR : ∀ n, Measurable (R n))
    {H : ProbabilityMeasure X}
    (hWeak : Tendsto (fun n ↦ (M n).map (R n ∘ spectralAndBlockMasses)) atTop (𝓝 H))
    (hFlat : ∀ ε > 0, Tendsto (fun n ↦ (M n : Measure (EigenpairMark (N n + 1) (L n))).real
      {e | ∃ b, ε < |(L n : ℝ) * markedBlockMass e.2 b - 1|}) atTop (𝓝 0)) :
    Tendsto (fun n ↦ observationLaw (M n : Measure (EigenpairMark (N n + 1) (L n)))
        (((hR n).comp measurable_spectralAndBlockMasses).prodMk
          ((measurable_markedSiteWeightedBlockReadout e (hg (N n))).comp measurable_snd)))
      atTop (𝓝 (H.prod (zeroMeanMultivariateGaussianLaw K.val))) := by
  let A n (e : EigenpairMark (N n + 1) (L n)) := R n (spectralAndBlockMasses e)
  let B n (y : EigenpairMark (N n + 1) (L n)) := eigenlineWeightedBlockCovariance e K (markedBlockMass y.2)
  have hA n : Measurable (A n) := (hR n).comp measurable_spectralAndBlockMasses
  have hB n : Measurable (B n) := (measurable_eigenlineWeightedBlockCovariance e K).comp
    (Measurable.of_eval fun b ↦ (continuous_markedBlockMass b).measurable.comp measurable_snd)
  have hCov (ε : ℝ) (hε : 0 < ε) :
      Tendsto (fun n ↦ (M n : Measure (EigenpairMark (N n + 1) (L n))).real
        {e | ε < dist (B n e) K}) atTop (𝓝 0) := by
    obtain ⟨η, hη, hNear⟩ := exists_flatProfileTolerance_for_weightedBlockCovariance e K (Metric.ball_mem_nhds K hε)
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
