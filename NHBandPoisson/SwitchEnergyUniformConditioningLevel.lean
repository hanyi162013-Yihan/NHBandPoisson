module

public import NHBandPoisson.SwitchEnergyUniformTailLimit
public import NHBandPoisson.UniformNestedConditionedTail

/-! The conditional energy tail converges uniformly in its own threshold
and in any upper-bounded range of count conditioning thresholds. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory Set
open scoped Topology

namespace NHBandPoisson

open PlanarPoissonSample

private theorem tendsto_countObservation_of_joint_real_law
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (μ : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
    {X F : ∀ n, Ω n → ℝ} (hX : ∀ n, Measurable (X n)) (hF : ∀ n, Measurable (F n))
    {P Q : ProbabilityMeasure ℝ}
    (h : Tendsto (fun n ↦ observationLaw (μ n) ((hX n).prodMk (hF n))) atTop (𝓝 (P.prod Q))) :
    Tendsto (fun n ↦ observationLaw (μ n) (hX n)) atTop (𝓝 P) := by
  have he : (P.prod Q).map Prod.fst = P := by
    apply ProbabilityMeasure.toMeasure_injective
    change ((P:Measure ℝ).prod (Q:Measure ℝ)).map Prod.fst = _
    rw [Measure.map_fst_prod,measure_univ,one_smul]
  have hh := (ProbabilityMeasure.continuous_map (f := Prod.fst) continuous_fst).continuousAt.tendsto.comp h
  rw [he] at hh
  refine hh.congr fun n ↦ ProbabilityMeasure.toMeasure_injective ?_
  change ((μ n).map (fun x ↦ (X n x,F n x))).map Prod.fst = (μ n).map (X n)
  rw [Measure.map_map measurable_fst ((hX n).prodMk (hF n))]
  rfl

def bandSwitchEnergyGivenEndpointLaw {W L : ℕ} (s : ℝ) (z : ℂ) (r : ℕ)
    (v w : Bool) (a : ℝ) : ProbabilityMeasure ℝ :=
  conditionedObservationLaw (matrixLaw W L)
    ((measurable_pi_apply w).comp (measurable_bandJointCountNormalizedSwitchProfileEnergy s z r))
    {A | a < bandJointSwitchEndpointFluctuation s z r A v}

def bandSwitchEnergyGivenEndpointTail {W L : ℕ} (s : ℝ) (z : ℂ) (r : ℕ)
    (v w : Bool) (a t : ℝ) : ℝ :=
  (bandSwitchEnergyGivenEndpointLaw (W:=W) (L:=L) s z r v w a : Measure ℝ).real (Ioi t)

theorem eventually_uniform_bandSwitchEnergyGivenEndpoint_gt_of_upper_level
    (W L r : ℕ → ℕ) (s : ℕ → ℝ) (z : ℕ → ℂ)
    (hLaw : Tendsto (fun n ↦ bandJointSwitchEndpointEnergyLaw (W:=W n) (L:=L n) (s n) (z n) (r n))
      atTop (𝓝 poissonDiagonalSwitchEndpointEnergyLimitLaw)) (v w : Bool)
    (B : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ a ≤ B, ∀ t : ℝ,
      |bandSwitchEnergyGivenEndpointTail (W:=W n) (L:=L n) (s n) (z n) (r n) v w a t -
        (poissonCountNormalizedSwitchBridgeEnergyLimitLaw:Measure ℝ).real (Ioi t)| < ε := by
  let μ (n : ℕ) : Measure (BandMatrix (W n) (L n)) := matrixLaw (W n) (L n)
  let X (n : ℕ) (A : BandMatrix (W n) (L n)) := bandJointSwitchEndpointFluctuation (s n) (z n) (r n) A v
  let F (n : ℕ) (A : BandMatrix (W n) (L n)) :=
    bandJointCountNormalizedSwitchProfileEnergy (s n) (z n) (r n) A w
  have hX (n : ℕ) : Measurable (X n) :=
    (measurable_pi_apply v).comp (measurable_bandJointSwitchEndpointFluctuation _ _ _)
  have hF (n : ℕ) : Measurable (F n) :=
    (measurable_pi_apply w).comp (measurable_bandJointCountNormalizedSwitchProfileEnergy _ _ _)
  have hWeak := tendsto_countObservation_of_joint_real_law μ hX hF
    (tendsto_bandSwitchEndpointEnergy_pairLaw W L r s z hLaw v w)
  exact eventually_uniform_conditionedObservation_tail_of_upper_level μ hX hF hWeak
    measure_poissonSwitchGaussianLimitLaw_singleton
    (tendstoUniformly_bandSwitchEnergyGivenEndpoint_gt W L r s z hLaw v w)
    (measureReal_poissonSwitchGaussianLimitLaw_Ioi_pos B) ε hε

namespace PlanarPoissonSample

theorem eventually_uniform_poissonSwitchEnergyGivenEndpoint_gt_of_upper_level
    (B : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ a ≤ B, ∀ t : ℝ,
      |(conditionedObservationLaw law (measurable_poissonCountNormalizedSwitchProfileEnergy n)
        {p | a < poissonSwitchEndpointFluctuation n p}:Measure ℝ).real (Ioi t) -
        (poissonCountNormalizedSwitchBridgeEnergyLimitLaw:Measure ℝ).real (Ioi t)| < ε := by
  have hWeak := tendsto_countObservation_of_joint_real_law (fun _ ↦ law)
    measurable_poissonSwitchEndpointFluctuation measurable_poissonCountNormalizedSwitchProfileEnergy
    tendsto_poissonSwitchEndpointEnergyLaw
  exact eventually_uniform_conditionedObservation_tail_of_upper_level (fun _ ↦ law)
    measurable_poissonSwitchEndpointFluctuation measurable_poissonCountNormalizedSwitchProfileEnergy hWeak
    measure_poissonSwitchGaussianLimitLaw_singleton tendstoUniformly_poissonSwitchEnergyGivenEndpoint_gt
    (measureReal_poissonSwitchGaussianLimitLaw_Ioi_pos B) ε hε

end PlanarPoissonSample

end NHBandPoisson
