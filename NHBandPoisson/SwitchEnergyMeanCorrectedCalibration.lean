module

public import NHBandPoisson.CountNormalizedSwitchBridgeEnergySecondOrderTruncation
public import NHBandPoisson.SwitchEndpointConditionedTailCalibration

/-! The mean-corrected Gaussian approximation gives a uniform error
bound for matrix tails and retains the common uniform score limit. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped Topology

namespace NHBandPoisson

open PlanarPoissonSample

namespace PlanarPoissonSample

def poissonSwitchEnergyMeanCorrectedTailProbability (N : ℕ) (t : ℝ) : ℝ :=
  (poissonCountNormalizedSwitchBridgeEnergyMeanCorrectedTruncatedLaw N : Measure ℝ).real (Ioi t)

theorem measurable_poissonSwitchEnergyMeanCorrectedTailProbability (N : ℕ) :
    Measurable (poissonSwitchEnergyMeanCorrectedTailProbability N) :=
  (show Antitone (poissonSwitchEnergyMeanCorrectedTailProbability N) from
    fun _ _ hab ↦ measureReal_mono (Ioi_subset_Ioi hab)).measurable

theorem eventually_uniform_switchEnergyTail_error_to_meanCorrected_gaussians
    {ι : Type*} {l : Filter ι} {F : ι → ℝ → ℝ}
    (h : TendstoUniformly F poissonSwitchEnergyTailProbability l)
    {N : ℕ} (hN : 2 ≤ N) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in l, ∀ t : ℝ,
      |F i t - poissonSwitchEnergyMeanCorrectedTailProbability N t| ≤
        ε + Real.sqrt (2/(3*(N:ℝ)^3)) := by
  filter_upwards [Metric.tendstoUniformly_iff.mp h ε hε] with i hi t
  calc
    _ ≤ |F i t - poissonSwitchEnergyTailProbability t| +
        |poissonSwitchEnergyTailProbability t - poissonSwitchEnergyMeanCorrectedTailProbability N t| :=
      abs_sub_le _ _ _
    _ ≤ _ := add_le_add
      (by simpa only [Real.dist_eq, abs_sub_comm] using (hi t).le)
      (abs_measureReal_poissonCountNormalizedSwitchBridgeEnergy_meanCorrected_truncation_le hN t)

theorem eventually_uniform_switchEnergyTail_error_to_meanCorrected_gaussians_invCube
    {ι : Type*} {l : Filter ι} {F : ι → ℝ → ℝ}
    (h : TendstoUniformly F poissonSwitchEnergyTailProbability l)
    {N : ℕ} (hN : 4 ≤ N) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in l, ∀ t : ℝ,
      |F i t - poissonSwitchEnergyMeanCorrectedTailProbability N t| ≤
        ε + 17/(3*(N:ℝ)^3) := by
  filter_upwards [Metric.tendstoUniformly_iff.mp h ε hε] with i hi t
  calc
    _ ≤ |F i t - poissonSwitchEnergyTailProbability t| +
        |poissonSwitchEnergyTailProbability t - poissonSwitchEnergyMeanCorrectedTailProbability N t| :=
      abs_sub_le _ _ _
    _ ≤ _ := add_le_add
      (by simpa only [Real.dist_eq, abs_sub_comm] using (hi t).le)
      (abs_measureReal_poissonCountNormalizedSwitchBridgeEnergy_meanCorrected_truncation_le_invCube hN t)

theorem tendstoUniformly_poissonSwitchEnergyMeanCorrectedTailProbability
    (N : ℕ → ℕ) (hN : Tendsto N atTop atTop) :
    TendstoUniformly (fun n ↦ poissonSwitchEnergyMeanCorrectedTailProbability (N n))
      poissonSwitchEnergyTailProbability atTop := by
  apply Metric.tendstoUniformly_iff.mpr
  intro ε hε
  have hInv : Tendsto (fun n ↦ (N n : ℝ)⁻¹) atTop (𝓝 0) :=
    (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).comp hN
  have hRate : Tendsto (fun n ↦ Real.sqrt (2/(3*(N n:ℝ)^3))) atTop (𝓝 0) := by
    have h := (tendsto_const_nhds (x := (2 / 3 : ℝ))).mul (hInv.pow 3)
    have h' := h.sqrt
    have h'' := h'.congr (f₂ := fun n ↦ Real.sqrt (2/(3*(N n:ℝ)^3))) fun n ↦ by
      congr 1
      change (2/3 : ℝ) * ((N n : ℝ)⁻¹)^3 = 2/(3*(N n : ℝ)^3)
      simp only [inv_pow, div_eq_mul_inv, mul_inv_rev]
      ring
    simpa using h''
  filter_upwards [hN.eventually (eventually_ge_atTop 2), hRate.eventually (gt_mem_nhds hε)]
    with n hn hSmall t
  rw [Real.dist_eq]
  exact (abs_measureReal_poissonCountNormalizedSwitchBridgeEnergy_meanCorrected_truncation_le hn t).trans_lt hSmall

end PlanarPoissonSample

theorem tendsto_map_diagonalSwitchEnergyMeanCorrectedTailProbability
    {P : ℕ → ProbabilityMeasure (Bool → ℝ)}
    (h : Tendsto P atTop (𝓝 poissonDiagonalCountNormalizedSwitchBridgeEnergyLimitLaw))
    (N : ℕ → ℕ) (hN : Tendsto N atTop atTop) :
    Tendsto (fun n ↦ (P n).map
      (fun g v ↦ poissonSwitchEnergyMeanCorrectedTailProbability (N n) (g v)))
        atTop (𝓝 poissonDiagonalSwitchEnergyTailProbabilityLimitLaw) :=
  tendsto_map_diagonalSwitchEnergyTailProbability_of_uniform h
    (fun _ ↦ measurable_poissonSwitchEnergyMeanCorrectedTailProbability _)
    (tendstoUniformly_poissonSwitchEnergyMeanCorrectedTailProbability N hN)

theorem tendsto_bandSwitchEnergyGivenEndpointMeanCorrectedTailProbabilityLaw
    (W L r : ℕ → ℕ) (s : ℕ → ℝ) (z : ℕ → ℂ)
    (hLaw : Tendsto (fun n ↦ bandJointSwitchEndpointEnergyLaw (W:=W n) (L:=L n) (s n) (z n) (r n))
      atTop (𝓝 poissonDiagonalSwitchEndpointEnergyLimitLaw)) (v : Bool) (a : ℝ)
    (N : ℕ → ℕ) (hN : Tendsto N atTop atTop) :
    Tendsto (fun n ↦ (conditionedObservationLaw (matrixLaw (W n) (L n))
      (measurable_bandJointCountNormalizedSwitchProfileEnergy (s n) (z n) (r n))
      {A | a < bandJointSwitchEndpointFluctuation (s n) (z n) (r n) A v}).map
        (fun g w ↦ poissonSwitchEnergyMeanCorrectedTailProbability (N n) (g w))) atTop
        (𝓝 poissonDiagonalSwitchEnergyTailProbabilityLimitLaw) :=
  tendsto_map_diagonalSwitchEnergyMeanCorrectedTailProbability
    (tendsto_conditioned_bandJointSwitchEnergy_given_endpoint_gt W L r s z hLaw v a) N hN

end NHBandPoisson
