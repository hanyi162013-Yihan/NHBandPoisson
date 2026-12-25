module

public import NHBandPoisson.CountNormalizedSwitchBridgeEnergyMomentMatchedFifthPowerTail
public import NHBandPoisson.SwitchEnergyMeanCorrectedCalibration

/-! The variance-matched reference gives a uniform threshold error
and a diagonal uniform score limit on growing matrix windows. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped Topology

namespace NHBandPoisson

open PlanarPoissonSample

namespace PlanarPoissonSample

def poissonSwitchEnergyMomentMatchedTailProbability (N : ℕ) (x : ℝ) : ℝ :=
  (poissonCountNormalizedSwitchBridgeEnergyMomentMatchedLaw N : Measure ℝ).real (Ioi x)

theorem measurable_poissonSwitchEnergyMomentMatchedTailProbability (N : ℕ) :
    Measurable (poissonSwitchEnergyMomentMatchedTailProbability N) :=
  (show Antitone (poissonSwitchEnergyMomentMatchedTailProbability N) from
    fun _ _ h ↦ measureReal_mono (Ioi_subset_Ioi h)).measurable

theorem exists_eventually_uniform_switchEnergyTail_error_to_momentMatched_gaussians :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {ι : Type} {l : Filter ι} {F : ι → ℝ → ℝ},
      TendstoUniformly F poissonSwitchEnergyTailProbability l →
      ∀ N : ℕ, 6 ≤ N → ∀ ε > (0:ℝ),
        ∀ᶠ i in l, ∀ t : ℝ,
          |F i t-poissonSwitchEnergyMomentMatchedTailProbability N t| ≤
            ε+C/((N:ℝ)^3*Real.sqrt ((N:ℝ)^3)) := by
  obtain ⟨C,hC,hB⟩ := exists_abs_measureReal_switchBridgeEnergy_momentMatched_tail_rate
  refine ⟨C,hC,?_⟩
  intro ι l F h N hN ε hε
  filter_upwards [Metric.tendstoUniformly_iff.mp h ε hε] with i hi t
  calc
    _ ≤ |F i t-poissonSwitchEnergyTailProbability t|+
        |poissonSwitchEnergyTailProbability t-poissonSwitchEnergyMomentMatchedTailProbability N t| :=
      abs_sub_le _ _ _
    _ ≤ _ := add_le_add (by simpa only [Real.dist_eq,abs_sub_comm] using (hi t).le) (hB N hN t)

theorem exists_eventually_uniform_switchEnergyTail_error_to_momentMatched_gaussians_fifth_power :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {ι : Type} {l : Filter ι} {F : ι → ℝ → ℝ},
      TendstoUniformly F poissonSwitchEnergyTailProbability l →
      ∀ N : ℕ, 6 ≤ N → ∀ ε > (0:ℝ),
        ∀ᶠ i in l, ∀ t : ℝ,
          |F i t-poissonSwitchEnergyMomentMatchedTailProbability N t| ≤
            ε+C/(N:ℝ)^5 := by
  obtain ⟨C,hC,hB⟩ := exists_abs_measureReal_switchBridgeEnergy_momentMatched_tail_fifth_power
  refine ⟨C,hC,?_⟩
  intro ι l F h N hN ε hε
  filter_upwards [Metric.tendstoUniformly_iff.mp h ε hε] with i hi t
  calc
    _ ≤ |F i t-poissonSwitchEnergyTailProbability t|+
        |poissonSwitchEnergyTailProbability t-poissonSwitchEnergyMomentMatchedTailProbability N t| :=
      abs_sub_le _ _ _
    _ ≤ _ := add_le_add (by simpa only [Real.dist_eq,abs_sub_comm] using (hi t).le) (hB N hN t)

theorem tendstoUniformly_poissonSwitchEnergyMomentMatchedTailProbability
    (N : ℕ → ℕ) (hN : Tendsto N atTop atTop) :
    TendstoUniformly (fun n ↦ poissonSwitchEnergyMomentMatchedTailProbability (N n))
      poissonSwitchEnergyTailProbability atTop := by
  obtain ⟨C,hC,hB⟩ := exists_abs_measureReal_switchBridgeEnergy_momentMatched_tail_rate
  apply Metric.tendstoUniformly_iff.mpr
  intro ε hε
  have hInv : Tendsto (fun n ↦ (N n:ℝ)⁻¹) atTop (𝓝 0) :=
    (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).comp hN
  have hT : Tendsto (fun n ↦ C/(N n:ℝ)^3) atTop (𝓝 0) := by
    simpa only [inv_pow, ← div_eq_mul_inv, zero_pow (by decide : (3:ℕ) ≠ 0), mul_zero] using
      (hInv.pow 3).const_mul C
  filter_upwards [hN.eventually (eventually_ge_atTop 6), hT.eventually (gt_mem_nhds hε)]
    with n hn hSmall t
  rw [Real.dist_eq]
  refine (hB (N n) hn t).trans_lt ((div_le_div_of_nonneg_left hC ?_ ?_).trans_lt hSmall)
  · have h : 0 < (N n:ℝ) := by exact_mod_cast (show 0 < N n by omega)
    positivity
  · have h : (1:ℝ) ≤ (N n:ℝ) := by exact_mod_cast (show 1 ≤ N n by omega)
    have h' : 1 ≤ (N n:ℝ)^3 := one_le_pow₀ h
    have hS := Real.sqrt_le_sqrt h'
    rw [Real.sqrt_one] at hS
    exact le_mul_of_one_le_right (by positivity) hS

end PlanarPoissonSample

theorem tendsto_bandSwitchEnergyGivenEndpointMomentMatchedTailProbabilityLaw
    (W L r : ℕ → ℕ) (s : ℕ → ℝ) (z : ℕ → ℂ)
    (hLaw : Tendsto (fun n ↦ bandJointSwitchEndpointEnergyLaw (W:=W n) (L:=L n) (s n) (z n) (r n))
      atTop (𝓝 poissonDiagonalSwitchEndpointEnergyLimitLaw)) (v : Bool) (a : ℝ)
    (N : ℕ → ℕ) (hN : Tendsto N atTop atTop) :
    Tendsto (fun n ↦ (conditionedObservationLaw (matrixLaw (W n) (L n))
      (measurable_bandJointCountNormalizedSwitchProfileEnergy (s n) (z n) (r n))
      {A | a < bandJointSwitchEndpointFluctuation (s n) (z n) (r n) A v}).map
        (fun g w ↦ poissonSwitchEnergyMomentMatchedTailProbability (N n) (g w))) atTop
        (𝓝 poissonDiagonalSwitchEnergyTailProbabilityLimitLaw) :=
  tendsto_map_diagonalSwitchEnergyTailProbability_of_uniform
    (tendsto_conditioned_bandJointSwitchEnergy_given_endpoint_gt W L r s z hLaw v a)
    (fun _ ↦ measurable_poissonSwitchEnergyMomentMatchedTailProbability _)
    (tendstoUniformly_poissonSwitchEnergyMomentMatchedTailProbability N hN)

end NHBandPoisson
