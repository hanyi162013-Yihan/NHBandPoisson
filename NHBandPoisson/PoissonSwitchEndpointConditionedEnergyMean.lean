module

public import NHBandPoisson.SwitchEndpointConditionedLaws
public import NHBandPoisson.VaryingNonnegativeTailMeanConvergence

/-! Uniform tail domination makes the Poisson mean energy
converge under above-threshold endpoint conditioning. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped Topology ENNReal

namespace NHBandPoisson

open PlanarPoissonSample

theorem tendsto_measureReal_first_observation_gt_of_gaussian_joint_limit {Ω : ℕ → Type*} {Y : Type*}
    [∀ n, MeasurableSpace (Ω n)] [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    [SecondCountableTopology Y] (μ : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
    {X : ∀ n, Ω n → ℝ} {F : ∀ n, Ω n → Y}
    (hX : ∀ n, Measurable (X n)) (hF : ∀ n, Measurable (F n))
    {Q : ProbabilityMeasure Y}
    (h : Tendsto (fun n ↦ observationLaw (μ n) ((hX n).prodMk (hF n))) atTop
      (𝓝 (poissonSwitchGaussianLimitLaw.prod Q))) (a : ℝ) :
    Tendsto (fun n ↦ (μ n).real {p | a < X n p}) atTop
      (𝓝 ((poissonSwitchGaussianLimitLaw:Measure ℝ).real (Ioi a))) := by
  have hLimit : (poissonSwitchGaussianLimitLaw.prod Q).map Prod.fst = poissonSwitchGaussianLimitLaw := by
    apply ProbabilityMeasure.toMeasure_injective
    change (((poissonSwitchGaussianLimitLaw:Measure ℝ).prod (Q:Measure Y)).map Prod.fst) = _
    rw [Measure.map_fst_prod,measure_univ,one_smul]
  have h' := (ProbabilityMeasure.continuous_map continuous_fst).continuousAt.tendsto.comp h
  rw [hLimit] at h'
  have hLaw : Tendsto (fun n ↦ observationLaw (μ n) (hX n)) atTop (𝓝 poissonSwitchGaussianLimitLaw) := by
    refine h'.congr fun n ↦ ProbabilityMeasure.toMeasure_injective ?_
    change (((μ n).map (fun p ↦ (X n p,F n p))).map Prod.fst) = (μ n).map (X n)
    rw [Measure.map_map measurable_fst ((hX n).prodMk (hF n))]
    rfl
  refine (tendsto_measureReal_Ioi_of_tendsto_of_singleton_null hLaw
    (measure_poissonSwitchGaussianLimitLaw_singleton a)).congr fun n ↦ ?_
  exact congrArg ENNReal.toReal (Measure.map_apply (hX n) measurableSet_Ioi)

set_option maxHeartbeats 2000000 in
theorem tendsto_integral_conditionedObservationLaw_of_invSquare_tail
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {F : ℕ → Ω → ℝ} (hF : ∀ n, Measurable (F n)) (hF₀ : ∀ n p, 0 ≤ F n p)
    (E : ℕ → Set Ω) {q : ℝ} (hq : 0 < q) (hMass : ∀ᶠ n in atTop, q ≤ μ.real (E n))
    {K : ℝ} (hK : 0 ≤ K) (hKBound : ∀ n t, 0 < t → μ.real {p | t < F n p} ≤ K/t^2)
    {Q : ProbabilityMeasure ℝ} (hQ₀ : ∀ᵐ x ∂(Q:Measure ℝ), 0 ≤ x)
    (hI : Integrable id (Q:Measure ℝ)) (hNull : ∀ t, (Q:Measure ℝ) {t} = 0)
    (hLaw : Tendsto (fun n ↦ conditionedObservationLaw μ (hF n) (E n)) atTop (𝓝 Q)) :
    Tendsto (fun n ↦ ∫ x, x ∂(conditionedObservationLaw μ (hF n) (E n):Measure ℝ))
      atTop (𝓝 (∫ x, x ∂(Q:Measure ℝ))) := by
  let P (n : ℕ) := conditionedObservationLaw μ (hF n) (E n)
  have hNonneg (n : ℕ) (ν : Measure Ω) : ∀ᵐ x ∂ν.map (F n), 0 ≤ x :=
    (ae_map_iff (hF n).aemeasurable (measurableSet_le measurable_const measurable_id)).mpr
      (ae_of_all _ (hF₀ n))
  have hP₀ (n : ℕ) : ∀ᵐ x ∂(P n:Measure ℝ), 0 ≤ x := by
    by_cases hz : μ (E n) = 0
    · have he : (P n:Measure ℝ) = μ.map (F n) := by simp [P,conditionedObservationLaw,hz,observationLaw]
      rw [he]
      exact hNonneg n μ
    · have he : (P n:Measure ℝ) = (cond μ (E n)).map (F n) :=
        conditionedObservationLaw_toMeasure_of_ne_zero μ (hF n) hz
      rw [he]
      exact hNonneg n _
  let B := inverseSquareTailMajorant (K/q)
  have hB : IntegrableOn B (Ioi 0) := integrableOn_inverseSquareTailMajorant _
  have hBound : ∀ᶠ n in atTop, ∀ t > 0, (P n:Measure ℝ).real (Ioi t) ≤ B t := by
    filter_upwards [hMass] with n hn t ht
    by_cases hSmall : t ≤ 1
    · simpa only [B,inverseSquareTailMajorant,ite_eq_left hSmall] using
        (measureReal_le_one : (P n:Measure ℝ).real (Ioi t) ≤ 1)
    · let U := {p | t < F n p}
      have hU : MeasurableSet U := measurableSet_lt measurable_const (hF n)
      have hPos : 0 < μ.real (E n) := hq.trans_le hn
      have hNZ : μ (E n) ≠ 0 := fun he ↦ hPos.ne' (by simp [measureReal_def,he])
      have hEq : (P n:Measure ℝ) = (cond μ (E n)).map (F n) :=
        conditionedObservationLaw_toMeasure_of_ne_zero μ (hF n) hNZ
      rw [hEq,measureReal_def,Measure.map_apply (hF n) measurableSet_Ioi]
      change (cond μ (E n)).real U ≤ _
      have hC : (cond μ (E n)).real U ≤ μ.real U/μ.real (E n) := by
        rw [measureReal_def,cond_apply' hU,ENNReal.toReal_mul,ENNReal.toReal_inv,div_eq_inv_mul]
        exact mul_le_mul_of_nonneg_left (ENNReal.toReal_mono (measure_ne_top μ U)
          (measure_mono inter_subset_right)) (inv_nonneg.mpr measureReal_nonneg)
      simp only [B,inverseSquareTailMajorant,ite_eq_right hSmall]
      calc
        _ ≤ μ.real U/μ.real (E n) := hC
        _ ≤ (K/t^2)/μ.real (E n) := div_le_div_of_nonneg_right (hKBound n t ht) hPos.le
        _ ≤ (K/t^2)/q := div_le_div_of_nonneg_left (div_nonneg hK (sq_nonneg _)) hq hn
        _ = _ := by ring
  have hTail : ∀ᵐ t ∂volume.restrict (Ioi (0:ℝ)),
      Tendsto (fun n ↦ (P n:Measure ℝ).real (Ioi t)) atTop (𝓝 ((Q:Measure ℝ).real (Ioi t))) :=
    ae_of_all _ fun t ↦ tendsto_measureReal_Ioi_of_tendsto_of_singleton_null hLaw (hNull t)
  exact tendsto_integral_id_of_tendsto_nonnegative_tails_of_eventually_le P Q hP₀ hQ₀ hI hB hBound hTail

namespace PlanarPoissonSample

theorem tendsto_measureReal_poissonSwitchEndpoint_gt (a : ℝ) :
    Tendsto (fun n ↦ law.real {p | a < poissonSwitchEndpointFluctuation n p}) atTop
      (𝓝 ((poissonSwitchGaussianLimitLaw:Measure ℝ).real (Ioi a))) :=
  tendsto_measureReal_first_observation_gt_of_gaussian_joint_limit (fun _ ↦ law)
    measurable_poissonSwitchEndpointFluctuation measurable_poissonCountNormalizedSwitchProfileEnergy
    tendsto_poissonSwitchEndpointEnergyLaw a

set_option maxHeartbeats 2000000 in
theorem tendsto_integral_conditioned_poissonSwitchEnergy_given_endpoint_gt (a : ℝ) :
    Tendsto (fun n ↦ ∫ x, x ∂(conditionedObservationLaw law (measurable_poissonCountNormalizedSwitchProfileEnergy n)
      {p | a < poissonSwitchEndpointFluctuation n p} : Measure ℝ)) atTop
      (𝓝 (poissonSwitchVarianceRate/(6*(4/Real.pi)))) := by
  let E (n : ℕ) := {p : State | a < poissonSwitchEndpointFluctuation n p}
  let Q := poissonCountNormalizedSwitchBridgeEnergyLimitLaw
  let p := (poissonSwitchGaussianLimitLaw:Measure ℝ).real (Ioi a)
  have hp : 0 < p := measureReal_poissonSwitchGaussianLimitLaw_Ioi_pos a
  have hDen : ∀ᶠ n in atTop, p/2 ≤ law.real (E n) :=
    ((tendsto_order.mp (tendsto_measureReal_poissonSwitchEndpoint_gt a)).1 _ (half_lt_self hp)).mono
      fun _ hn ↦ hn.le
  have hQ₀ : ∀ᵐ x ∂(Q:Measure ℝ), 0 ≤ x := by
    let M := (poissonCountNormalizedSwitchBridgePathLimitLaw:Measure C(unitInterval, ℝ))
    change ∀ᵐ x ∂M.map unitIntervalPathEnergy, 0 ≤ x
    exact (ae_map_iff continuous_unitIntervalPathEnergy.measurable.aemeasurable
      (measurableSet_le measurable_const measurable_id)).mpr
      (ae_of_all _ fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
  obtain ⟨hI,hM⟩ := integrable_id_and_integral_poissonCountNormalizedSwitchBridgeEnergyLimitLaw
  obtain ⟨K,hK,hKBound⟩ := exists_measureReal_poissonCountNormalizedSwitchProfileEnergy_gt_le
  have h := tendsto_integral_conditionedObservationLaw_of_invSquare_tail law
    measurable_poissonCountNormalizedSwitchProfileEnergy poissonCountNormalizedSwitchProfileEnergy_nonneg
    E (half_pos hp) hDen hK hKBound hQ₀ hI measure_poissonCountNormalizedSwitchBridgeEnergyLimitLaw_singleton
    (tendsto_conditioned_poissonSwitchEnergy_given_endpoint_gt a)
  rwa [hM] at h

end PlanarPoissonSample

end NHBandPoisson
