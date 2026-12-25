module

public import NHBandPoisson.SwitchEnergyUniformTailLimit
public import NHBandPoisson.ContinuousProbabilityIntegralTransform

/-! Tail probabilities computed from the limiting energy or a
growing number of Gaussian modes have a uniform limiting law. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory Metric ProbabilityTheory Set
open scoped Topology ENNReal

namespace NHBandPoisson

def unitIntervalUniformProbabilityLaw : ProbabilityMeasure ℝ :=
  ⟨unitIntervalUniformReal,inferInstance⟩

namespace PlanarPoissonSample

def poissonSwitchEnergyTailProbability (t : ℝ) : ℝ :=
  (poissonCountNormalizedSwitchBridgeEnergyLimitLaw:Measure ℝ).real (Ioi t)

def poissonSwitchEnergyFiniteGaussianTailProbability (N : ℕ) (t : ℝ) : ℝ :=
  (poissonCountNormalizedSwitchBridgeEnergyTruncatedLaw N:Measure ℝ).real (Ioi t)

theorem continuous_poissonSwitchEnergyTailProbability : Continuous poissonSwitchEnergyTailProbability := by
  let μ := (poissonCountNormalizedSwitchBridgeEnergyLimitLaw:Measure ℝ)
  have hC : Continuous (cdf μ) := continuous_cdf_of_singletons_null μ
    measure_poissonCountNormalizedSwitchBridgeEnergyLimitLaw_singleton
  have he : poissonSwitchEnergyTailProbability = fun t ↦ 1-cdf μ t :=
    funext (measureReal_Ioi_eq_one_sub_cdf μ)
  rw [he]
  exact continuous_const.sub hC

theorem measurable_poissonSwitchEnergyFiniteGaussianTailProbability (N : ℕ) :
    Measurable (poissonSwitchEnergyFiniteGaussianTailProbability N) := by
  apply Antitone.measurable
  intro a b hab
  exact measureReal_mono (Ioi_subset_Ioi hab)

theorem poissonCountNormalizedSwitchBridgeEnergyLimitLaw_map_tailProbability :
    poissonCountNormalizedSwitchBridgeEnergyLimitLaw.map poissonSwitchEnergyTailProbability =
      unitIntervalUniformProbabilityLaw := by
  apply ProbabilityMeasure.toMeasure_injective
  exact measure_map_tail_eq_unitIntervalUniformReal _
    measure_poissonCountNormalizedSwitchBridgeEnergyLimitLaw_singleton

theorem tendsto_map_poissonSwitchEnergyTailProbability {ι : Type*} {l : Filter ι}
    {P : ι → ProbabilityMeasure ℝ} (h : Tendsto P l (𝓝 poissonCountNormalizedSwitchBridgeEnergyLimitLaw)) :
    Tendsto (fun n ↦ (P n).map poissonSwitchEnergyTailProbability) l (𝓝 unitIntervalUniformProbabilityLaw) := by
  rw [← poissonCountNormalizedSwitchBridgeEnergyLimitLaw_map_tailProbability]
  exact (ProbabilityMeasure.continuous_map continuous_poissonSwitchEnergyTailProbability).continuousAt.tendsto.comp h

theorem tendsto_map_poissonSwitchEnergyFiniteGaussianTailProbability
    {P : ℕ → ProbabilityMeasure ℝ} (h : Tendsto P atTop (𝓝 poissonCountNormalizedSwitchBridgeEnergyLimitLaw))
    (N : ℕ → ℕ) (hN : Tendsto N atTop atTop) :
    Tendsto (fun n ↦ (P n).map (poissonSwitchEnergyFiniteGaussianTailProbability (N n))) atTop
      (𝓝 unitIntervalUniformProbabilityLaw) := by
  let μ (n : ℕ) := (P n:Measure ℝ)
  let F (_ : ℕ) := poissonSwitchEnergyTailProbability
  let G (n : ℕ) := poissonSwitchEnergyFiniteGaussianTailProbability (N n)
  have hF n : Measurable (F n) := continuous_poissonSwitchEnergyTailProbability.measurable
  have hG n : Measurable (G n) := measurable_poissonSwitchEnergyFiniteGaussianTailProbability _
  have hLaw : Tendsto (fun n ↦ observationLaw (μ n) (hF n)) atTop (𝓝 unitIntervalUniformProbabilityLaw) :=
    tendsto_map_poissonSwitchEnergyTailProbability h
  refine tendsto_observationLaw_of_dist_tendsto_zero μ hF hG hLaw ?_
  intro ε hε
  have hInv : Tendsto (fun n ↦ (N n:ℝ)⁻¹) atTop (𝓝 0) :=
    (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).comp hN
  have hBig : ∀ᶠ n in atTop, 2 ≤ N n := hN.eventually (eventually_ge_atTop 2)
  apply tendsto_const_nhds.congr'
  filter_upwards [hBig,hInv.eventually (gt_mem_nhds hε)] with n hn hSmall
  have hEmpty : {x | ε < dist (F n x) (G n x)} = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro x hx
    have hB := measureReal_poissonCountNormalizedSwitchBridgeEnergy_truncation_le_inv hn x
    change 0 ≤ F n x-G n x ∧ F n x-G n x ≤ (N n:ℝ)⁻¹ at hB
    change ε < dist (F n x) (G n x) at hx
    rw [Real.dist_eq,abs_of_nonneg hB.1] at hx
    exact hx.not_ge (hB.2.trans hSmall.le)
  rw [hEmpty,measureReal_empty]

theorem tendsto_poissonSwitchEnergyFiniteGaussianTailProbabilityLaw
    (N : ℕ → ℕ) (hN : Tendsto N atTop atTop) :
    Tendsto (fun n ↦ observationLaw law ((measurable_poissonSwitchEnergyFiniteGaussianTailProbability (N n)).comp
      (measurable_poissonCountNormalizedSwitchProfileEnergy n))) atTop (𝓝 unitIntervalUniformProbabilityLaw) := by
  refine (tendsto_map_poissonSwitchEnergyFiniteGaussianTailProbability
    tendsto_poissonCountNormalizedSwitchProfileEnergyLaw N hN).congr fun n ↦ ProbabilityMeasure.toMeasure_injective ?_
  change ((law.map (poissonCountNormalizedSwitchProfileEnergy n)).map
    (poissonSwitchEnergyFiniteGaussianTailProbability (N n))) = law.map _
  rw [Measure.map_map (measurable_poissonSwitchEnergyFiniteGaussianTailProbability (N n))
    (measurable_poissonCountNormalizedSwitchProfileEnergy n)]

end PlanarPoissonSample

end NHBandPoisson
