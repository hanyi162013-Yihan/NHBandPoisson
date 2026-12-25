module

public import NHBandPoisson.CountNormalizedSwitchBridgeEnergyShiftedGammaSharp
public import NHBandPoisson.CountNormalizedSwitchBridgeEnergyShiftedGammaTailLower
public import NHBandPoisson.SwitchEnergyMeanCorrectedCalibration

/-! The shifted gamma reference gives a uniform threshold error
and a diagonal uniform score limit on growing matrix windows. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped Topology

namespace NHBandPoisson

open PlanarPoissonSample

namespace PlanarPoissonSample

def poissonSwitchEnergyShiftedGammaTailProbability (N : ℕ) (x : ℝ) : ℝ :=
  (poissonCountNormalizedSwitchBridgeEnergyShiftedGammaLaw N : Measure ℝ).real (Ioi x)

theorem measurable_poissonSwitchEnergyShiftedGammaTailProbability (N : ℕ) :
    Measurable (poissonSwitchEnergyShiftedGammaTailProbability N) :=
  (show Antitone (poissonSwitchEnergyShiftedGammaTailProbability N) from
    fun _ _ h ↦ measureReal_mono (Ioi_subset_Ioi h)).measurable

theorem exists_eventually_uniform_switchEnergyTail_error_to_shiftedGamma_sixth_power :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {ι : Type} {l : Filter ι} {F : ι → ℝ → ℝ},
      TendstoUniformly F poissonSwitchEnergyTailProbability l →
      ∀ N : ℕ, 8 ≤ N → ∀ ε > (0:ℝ),
        ∀ᶠ i in l, ∀ t : ℝ,
          |F i t-poissonSwitchEnergyShiftedGammaTailProbability N t| ≤
            ε+C/(N:ℝ)^6 := by
  obtain ⟨C,hC,hB⟩ := exists_abs_measureReal_switchBridgeEnergy_shiftedGamma_tail_sixth_power
  refine ⟨C,hC,?_⟩
  intro ι l F h N hN ε hε
  filter_upwards [Metric.tendstoUniformly_iff.mp h ε hε] with i hi t
  calc
    _ ≤ |F i t-poissonSwitchEnergyTailProbability t|+
        |poissonSwitchEnergyTailProbability t-poissonSwitchEnergyShiftedGammaTailProbability N t| :=
      abs_sub_le _ _ _
    _ ≤ _ := add_le_add (by simpa only [Real.dist_eq,abs_sub_comm] using (hi t).le) (hB N hN t)

theorem exists_eventually_uniform_switchEnergyTail_error_to_shiftedGamma_seventh_power :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {ι : Type} {l : Filter ι} {F : ι → ℝ → ℝ},
      TendstoUniformly F poissonSwitchEnergyTailProbability l →
      ∀ N : ℕ, 10 ≤ N → ∀ ε > (0:ℝ),
        ∀ᶠ i in l, ∀ t : ℝ,
          |F i t-poissonSwitchEnergyShiftedGammaTailProbability N t| ≤
            ε+C/(N:ℝ)^7 := by
  obtain ⟨C,hC,hB⟩ := exists_abs_measureReal_switchBridgeEnergy_shiftedGamma_tail_seventh_power
  refine ⟨C,hC,?_⟩
  intro ι l F h N hN ε hε
  filter_upwards [Metric.tendstoUniformly_iff.mp h ε hε] with i hi t
  calc
    _ ≤ |F i t-poissonSwitchEnergyTailProbability t|+
        |poissonSwitchEnergyTailProbability t-poissonSwitchEnergyShiftedGammaTailProbability N t| :=
      abs_sub_le _ _ _
    _ ≤ _ := add_le_add (by simpa only [Real.dist_eq,abs_sub_comm] using (hi t).le) (hB N hN t)

theorem exists_eventually_uniform_and_pos_shiftedGamma_tail_error_seventh_power :
    ∃ d C : ℝ, 0 < d ∧ 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,
      (∀ x : ℝ, |poissonSwitchEnergyTailProbability x-poissonSwitchEnergyShiftedGammaTailProbability N x| ≤ C/(N:ℝ)^7) ∧
      ∃ x : ℝ, d/(N:ℝ)^7 < |poissonSwitchEnergyTailProbability x-poissonSwitchEnergyShiftedGammaTailProbability N x| := by
  obtain ⟨d,hd,hLower⟩ := exists_pos_eventually_shiftedGamma_tail_error_ge_seventh_power
  obtain ⟨C,hC,hUpper⟩ := exists_abs_measureReal_switchBridgeEnergy_shiftedGamma_tail_seventh_power
  refine ⟨d,C,hd,hC,?_⟩
  filter_upwards [eventually_ge_atTop 10,hLower] with N hN hL
  exact ⟨hUpper N hN,hL⟩

theorem tendstoUniformly_poissonSwitchEnergyShiftedGammaTailProbability
    (N : ℕ → ℕ) (hN : Tendsto N atTop atTop) :
    TendstoUniformly (fun n ↦ poissonSwitchEnergyShiftedGammaTailProbability (N n))
      poissonSwitchEnergyTailProbability atTop := by
  obtain ⟨C,hC,hB⟩ := exists_abs_measureReal_switchBridgeEnergy_shiftedGamma_tail_sixth_power
  apply Metric.tendstoUniformly_iff.mpr
  intro ε hε
  have hInv : Tendsto (fun n ↦ (N n:ℝ)⁻¹) atTop (𝓝 0) :=
    (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).comp hN
  have hT : Tendsto (fun n ↦ C/(N n:ℝ)^6) atTop (𝓝 0) := by
    simpa only [inv_pow, ← div_eq_mul_inv, zero_pow (by decide : (6:ℕ) ≠ 0), mul_zero] using
      (hInv.pow 6).const_mul C
  filter_upwards [hN.eventually (eventually_ge_atTop 8), hT.eventually (gt_mem_nhds hε)]
    with n hn hSmall t
  rw [Real.dist_eq]
  exact (hB (N n) hn t).trans_lt hSmall

end PlanarPoissonSample

theorem tendsto_bandSwitchEnergyGivenEndpointShiftedGammaTailProbabilityLaw
    (W L r : ℕ → ℕ) (s : ℕ → ℝ) (z : ℕ → ℂ)
    (hLaw : Tendsto (fun n ↦ bandJointSwitchEndpointEnergyLaw (W:=W n) (L:=L n) (s n) (z n) (r n))
      atTop (𝓝 poissonDiagonalSwitchEndpointEnergyLimitLaw)) (v : Bool) (a : ℝ)
    (N : ℕ → ℕ) (hN : Tendsto N atTop atTop) :
    Tendsto (fun n ↦ (conditionedObservationLaw (matrixLaw (W n) (L n))
      (measurable_bandJointCountNormalizedSwitchProfileEnergy (s n) (z n) (r n))
      {A | a < bandJointSwitchEndpointFluctuation (s n) (z n) (r n) A v}).map
        (fun g w ↦ poissonSwitchEnergyShiftedGammaTailProbability (N n) (g w))) atTop
        (𝓝 poissonDiagonalSwitchEnergyTailProbabilityLimitLaw) :=
  tendsto_map_diagonalSwitchEnergyTailProbability_of_uniform
    (tendsto_conditioned_bandJointSwitchEnergy_given_endpoint_gt W L r s z hLaw v a)
    (fun _ ↦ measurable_poissonSwitchEnergyShiftedGammaTailProbability _)
    (tendstoUniformly_poissonSwitchEnergyShiftedGammaTailProbability N hN)

end NHBandPoisson
