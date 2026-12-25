module

public import NHBandPoisson.SwitchEndpointConditionedLaws
public import NHBandPoisson.CountNormalizedSwitchBridgeEnergyLinearTruncation
public import NHBandPoisson.UniformRealDistributionConvergence

/-! Unconditional and conditional energy exceedance probabilities
converge uniformly, with a certified finite-mode approximation. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped Topology

namespace NHBandPoisson

theorem tendstoUniformly_measureReal_observation_gt_of_weak_of_singletons_null
    {ι : Type*} {l : Filter ι} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    (μ : ∀ i, Measure (Ω i)) [∀ i, IsProbabilityMeasure (μ i)]
    {F : ∀ i, Ω i → ℝ} (hF : ∀ i, Measurable (F i)) {Q : ProbabilityMeasure ℝ}
    (hWeak : Tendsto (fun i ↦ observationLaw (μ i) (hF i)) l (𝓝 Q))
    (hNull : ∀ t, (Q:Measure ℝ) {t} = 0) :
    TendstoUniformly (fun i t ↦ (μ i).real {x | t < F i x}) (fun t ↦ (Q:Measure ℝ).real (Ioi t)) l := by
  have h := tendstoUniformly_measureReal_Ioi_of_tendsto_of_singletons_null hWeak hNull
  convert h using 1
  funext i t
  change (μ i).real {x | t < F i x} = ((μ i).map (F i)).real (Ioi t)
  rw [map_measureReal_apply (hF i) measurableSet_Ioi]
  rfl

open PlanarPoissonSample

namespace PlanarPoissonSample

theorem tendstoUniformly_measureReal_poissonSwitchEnergy_gt :
    TendstoUniformly (fun n t ↦ law.real {p | t < poissonCountNormalizedSwitchProfileEnergy n p})
      (fun t ↦ (poissonCountNormalizedSwitchBridgeEnergyLimitLaw:Measure ℝ).real (Ioi t)) atTop :=
  tendstoUniformly_measureReal_observation_gt_of_weak_of_singletons_null (fun _ ↦ law)
    measurable_poissonCountNormalizedSwitchProfileEnergy tendsto_poissonCountNormalizedSwitchProfileEnergyLaw
    measure_poissonCountNormalizedSwitchBridgeEnergyLimitLaw_singleton

theorem tendstoUniformly_poissonSwitchEnergyGivenEndpoint_gt (a : ℝ) :
    TendstoUniformly (fun n t ↦
      (conditionedObservationLaw law (measurable_poissonCountNormalizedSwitchProfileEnergy n)
        {p | a < poissonSwitchEndpointFluctuation n p}:Measure ℝ).real (Ioi t))
      (fun t ↦ (poissonCountNormalizedSwitchBridgeEnergyLimitLaw:Measure ℝ).real (Ioi t)) atTop :=
  tendstoUniformly_measureReal_Ioi_of_tendsto_of_singletons_null
    (tendsto_conditioned_poissonSwitchEnergy_given_endpoint_gt a)
    measure_poissonCountNormalizedSwitchBridgeEnergyLimitLaw_singleton

theorem eventually_uniform_switchEnergyTail_error_to_finite_gaussians
    {ι : Type*} {l : Filter ι} {F : ι → ℝ → ℝ}
    (h : TendstoUniformly F (fun t ↦ (poissonCountNormalizedSwitchBridgeEnergyLimitLaw:Measure ℝ).real (Ioi t)) l)
    {N : ℕ} (hN : 2 ≤ N) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in l, ∀ t : ℝ,
      |F i t-(poissonCountNormalizedSwitchBridgeEnergyTruncatedLaw N:Measure ℝ).real (Ioi t)| ≤
        ε+(N:ℝ)⁻¹ := by
  let Q := (poissonCountNormalizedSwitchBridgeEnergyLimitLaw:Measure ℝ)
  let P := (poissonCountNormalizedSwitchBridgeEnergyTruncatedLaw N:Measure ℝ)
  filter_upwards [Metric.tendstoUniformly_iff.mp h ε hε] with i hi t
  have h₁ : |F i t-Q.real (Ioi t)| < ε := by
    have hh := hi t
    rwa [Real.dist_eq,abs_sub_comm] at hh
  obtain ⟨h₀,h₂⟩ := measureReal_poissonCountNormalizedSwitchBridgeEnergy_truncation_le_inv hN t
  change 0 ≤ Q.real (Ioi t)-P.real (Ioi t) at h₀
  change Q.real (Ioi t)-P.real (Ioi t) ≤ (N:ℝ)⁻¹ at h₂
  calc
    |F i t-P.real (Ioi t)| ≤ |F i t-Q.real (Ioi t)|+|Q.real (Ioi t)-P.real (Ioi t)| :=
      abs_sub_le _ _ _
    _ ≤ ε+(N:ℝ)⁻¹ := add_le_add h₁.le (by rwa [abs_of_nonneg h₀])

end PlanarPoissonSample

theorem tendstoUniformly_measureReal_bandSwitchEnergy_gt
    (W L r : ℕ → ℕ) (s : ℕ → ℝ) (z : ℕ → ℂ)
    (hLaw : Tendsto (fun n ↦ bandJointCountNormalizedSwitchProfileEnergyLaw (W:=W n) (L:=L n) (s n) (z n) (r n))
      atTop (𝓝 poissonDiagonalCountNormalizedSwitchBridgeEnergyLimitLaw)) (v : Bool) :
    TendstoUniformly (fun n t ↦ (matrixLaw (W n) (L n)).real
      {A | t < bandJointCountNormalizedSwitchProfileEnergy (s n) (z n) (r n) A v})
      (fun t ↦ (poissonCountNormalizedSwitchBridgeEnergyLimitLaw:Measure ℝ).real (Ioi t)) atTop := by
  let F (n : ℕ) (A : BandMatrix (W n) (L n)) := bandJointCountNormalizedSwitchProfileEnergy (s n) (z n) (r n) A v
  have hF n : Measurable (F n) :=
    (measurable_pi_apply v).comp (measurable_bandJointCountNormalizedSwitchProfileEnergy _ _ _)
  apply tendstoUniformly_measureReal_observation_gt_of_weak_of_singletons_null
    (fun n ↦ matrixLaw (W n) (L n)) hF _ measure_poissonCountNormalizedSwitchBridgeEnergyLimitLaw_singleton
  have h := (ProbabilityMeasure.continuous_map (continuous_apply v)).continuousAt.tendsto.comp hLaw
  rw [poissonDiagonalCountNormalizedSwitchBridgeEnergyLimitLaw_eval] at h
  refine h.congr fun n ↦ ProbabilityMeasure.toMeasure_injective ?_
  let G := bandJointCountNormalizedSwitchProfileEnergy (W:=W n) (L:=L n) (s n) (z n) (r n)
  let M := matrixLaw (W n) (L n)
  change (M.map G).map (fun g ↦ g v) = M.map (F n)
  rw [Measure.map_map (measurable_pi_apply v) (measurable_bandJointCountNormalizedSwitchProfileEnergy _ _ _)]
  rfl

theorem tendstoUniformly_bandSwitchEnergyGivenEndpoint_gt
    (W L r : ℕ → ℕ) (s : ℕ → ℝ) (z : ℕ → ℂ)
    (hLaw : Tendsto (fun n ↦ bandJointSwitchEndpointEnergyLaw (W:=W n) (L:=L n) (s n) (z n) (r n))
      atTop (𝓝 poissonDiagonalSwitchEndpointEnergyLimitLaw)) (v w : Bool) (a : ℝ) :
    TendstoUniformly (fun n t ↦
      (conditionedObservationLaw (matrixLaw (W n) (L n))
        ((measurable_pi_apply w).comp (measurable_bandJointCountNormalizedSwitchProfileEnergy (s n) (z n) (r n)))
        {A | a < bandJointSwitchEndpointFluctuation (s n) (z n) (r n) A v}:Measure ℝ).real (Ioi t))
      (fun t ↦ (poissonCountNormalizedSwitchBridgeEnergyLimitLaw:Measure ℝ).real (Ioi t)) atTop :=
  tendstoUniformly_measureReal_Ioi_of_tendsto_of_singletons_null
    (tendsto_conditioned_bandSwitchEnergy_given_endpoint_gt W L r s z hLaw v w a)
    measure_poissonCountNormalizedSwitchBridgeEnergyLimitLaw_singleton

end NHBandPoisson
