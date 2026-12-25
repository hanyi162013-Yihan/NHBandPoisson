module

public import NHBandPoisson.SwitchEnergyTailCalibration
public import NHBandPoisson.SwitchProfileEnergyLaplaceLimit

/-! The two matrix energy tail probabilities share one uniform
limit when computed from a growing Gaussian approximation. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory Metric
open scoped Topology

namespace NHBandPoisson

open PlanarPoissonSample

def poissonDiagonalSwitchEnergyTailProbabilityLimitLaw : ProbabilityMeasure (Bool → ℝ) :=
  unitIntervalUniformProbabilityLaw.map (fun x _ ↦ x)

theorem tendsto_map_diagonalSwitchEnergyTailProbability_of_uniform
    {P : ℕ → ProbabilityMeasure (Bool → ℝ)} {G : ℕ → ℝ → ℝ}
    (h : Tendsto P atTop (𝓝 poissonDiagonalCountNormalizedSwitchBridgeEnergyLimitLaw))
    (hG : ∀ n, Measurable (G n))
    (hUniform : TendstoUniformly G poissonSwitchEnergyTailProbability atTop) :
    Tendsto (fun n ↦ (P n).map (fun g v ↦ G n (g v)))
      atTop (𝓝 poissonDiagonalSwitchEnergyTailProbabilityLimitLaw) := by
  let Q := poissonCountNormalizedSwitchBridgeEnergyLimitLaw
  let μ (n : ℕ) := (P n:Measure (Bool → ℝ))
  let T (g : Bool → ℝ) (v : Bool) := poissonSwitchEnergyTailProbability (g v)
  let Tn (n : ℕ) (g : Bool → ℝ) (v : Bool) := G n (g v)
  let d (x : ℝ) (_ : Bool) := x
  have hT : Continuous T := continuous_pi fun v ↦ continuous_poissonSwitchEnergyTailProbability.comp (continuous_apply v)
  have hTn n : Measurable (Tn n) := Measurable.of_eval fun v ↦
    (hG n).comp (measurable_pi_apply v)
  have hd : Continuous d := continuous_pi fun _ ↦ continuous_id
  have hRead : poissonDiagonalCountNormalizedSwitchBridgeEnergyLimitLaw.map T =
      poissonDiagonalSwitchEnergyTailProbabilityLimitLaw := by
    unfold poissonDiagonalSwitchEnergyTailProbabilityLimitLaw
    rw [poissonDiagonalCountNormalizedSwitchBridgeEnergyLimitLaw_eq_diagonal,
      ← poissonCountNormalizedSwitchBridgeEnergyLimitLaw_map_tailProbability]
    apply ProbabilityMeasure.toMeasure_injective
    change ((Q:Measure ℝ).map d).map T = ((Q:Measure ℝ).map poissonSwitchEnergyTailProbability).map d
    rw [Measure.map_map hT.measurable hd.measurable,
      Measure.map_map hd.measurable continuous_poissonSwitchEnergyTailProbability.measurable]
    rfl
  have hLaw : Tendsto (fun n ↦ observationLaw (μ n) hT.measurable) atTop
      (𝓝 poissonDiagonalSwitchEnergyTailProbabilityLimitLaw) := by
    rw [← hRead]
    exact (ProbabilityMeasure.continuous_map hT).continuousAt.tendsto.comp h
  refine tendsto_observationLaw_of_dist_tendsto_zero μ (fun _ ↦ hT.measurable) hTn hLaw ?_
  intro ε hε
  apply tendsto_const_nhds.congr'
  filter_upwards [Metric.tendstoUniformly_iff.mp hUniform ε hε] with n hn
  have hEmpty : {x | ε < dist (T x) (Tn n x)} = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro x hx
    have hD : dist (T x) (Tn n x) ≤ ε := (dist_pi_le_iff hε.le).mpr
      fun v ↦ (hn (x v)).le
    exact (show ε < dist (T x) (Tn n x) from hx).not_ge hD
  rw [hEmpty,measureReal_empty]

theorem tendsto_map_diagonalSwitchEnergyFiniteGaussianTailProbability
    {P : ℕ → ProbabilityMeasure (Bool → ℝ)}
    (h : Tendsto P atTop (𝓝 poissonDiagonalCountNormalizedSwitchBridgeEnergyLimitLaw))
    (N : ℕ → ℕ) (hN : Tendsto N atTop atTop) :
    Tendsto (fun n ↦ (P n).map (fun g v ↦ poissonSwitchEnergyFiniteGaussianTailProbability (N n) (g v)))
      atTop (𝓝 poissonDiagonalSwitchEnergyTailProbabilityLimitLaw) := by
  refine tendsto_map_diagonalSwitchEnergyTailProbability_of_uniform h
    (fun n ↦ measurable_poissonSwitchEnergyFiniteGaussianTailProbability (N n)) ?_
  apply Metric.tendstoUniformly_iff.mpr
  intro ε hε
  have hInv : Tendsto (fun n ↦ (N n:ℝ)⁻¹) atTop (𝓝 0) :=
    (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).comp hN
  filter_upwards [hN.eventually (eventually_ge_atTop 2), hInv.eventually (gt_mem_nhds hε)]
    with n hn hSmall x
  have hB := measureReal_poissonCountNormalizedSwitchBridgeEnergy_truncation_le_inv hn x
  change 0 ≤ poissonSwitchEnergyTailProbability x - poissonSwitchEnergyFiniteGaussianTailProbability (N n) x ∧ _ at hB
  rw [Real.dist_eq, abs_of_nonneg hB.1]
  exact hB.2.trans_lt hSmall

theorem tendsto_bandSwitchEnergyFiniteGaussianTailProbabilityLaw
    (W L r : ℕ → ℕ) (s : ℕ → ℝ) (z : ℕ → ℂ)
    (hLaw : Tendsto (fun n ↦ bandJointCountNormalizedSwitchProfileEnergyLaw (W:=W n) (L:=L n) (s n) (z n) (r n))
      atTop (𝓝 poissonDiagonalCountNormalizedSwitchBridgeEnergyLimitLaw))
    (N : ℕ → ℕ) (hN : Tendsto N atTop atTop) :
    Tendsto (fun n ↦ (bandJointCountNormalizedSwitchProfileEnergyLaw (W:=W n) (L:=L n) (s n) (z n) (r n)).map
      (fun g v ↦ poissonSwitchEnergyFiniteGaussianTailProbability (N n) (g v))) atTop
      (𝓝 poissonDiagonalSwitchEnergyTailProbabilityLimitLaw) :=
  tendsto_map_diagonalSwitchEnergyFiniteGaussianTailProbability hLaw N hN

end NHBandPoisson
