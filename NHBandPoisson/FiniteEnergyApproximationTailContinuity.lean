module

public import NHBandPoisson.CountNormalizedSwitchBridgeEnergyShiftedGammaWorstTail
public import NHBandPoisson.VanishingLipschitzDerivative
public import NHBandPoisson.UniformRealDistributionConvergence

/-! The finite energy references have continuous threshold errors.
Each Kolmogorov distance is therefore attained at a threshold. -/

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Interval Topology

namespace NHBandPoisson

theorem probability_tail_eq_one_sub_cdf (P : ProbabilityMeasure ℝ) (t : ℝ) :
    (P:Measure ℝ).real (Ioi t) = 1-cdf (P:Measure ℝ) t := by
  rw [cdf_eq_real,← compl_Ioi,measureReal_compl measurableSet_Ioi,probReal_univ,sub_sub_cancel]

theorem kolmogorovDistance_attained_of_continuous_tail_difference (P Q : ProbabilityMeasure ℝ)
    (hC : Continuous (fun t : ℝ ↦ (P:Measure ℝ).real (Ioi t)-(Q:Measure ℝ).real (Ioi t))) :
    ∃ t : ℝ, |(P:Measure ℝ).real (Ioi t)-(Q:Measure ℝ).real (Ioi t)| = kolmogorovDistance P Q := by
  let f (t : ℝ) := (P:Measure ℝ).real (Ioi t)-(Q:Measure ℝ).real (Ioi t)
  have he (t : ℝ) : f t = cdf (Q:Measure ℝ) t-cdf (P:Measure ℝ) t := by
    unfold f
    rw [probability_tail_eq_one_sub_cdf,probability_tail_eq_one_sub_cdf]
    ring
  have hTop : Tendsto f atTop (𝓝 0) := by
    have h := (tendsto_cdf_atTop (Q:Measure ℝ)).sub (tendsto_cdf_atTop (P:Measure ℝ))
    rw [sub_self] at h
    exact h.congr fun t ↦ (he t).symm
  have hBot : Tendsto f atBot (𝓝 0) := by
    have h := (tendsto_cdf_atBot (Q:Measure ℝ)).sub (tendsto_cdf_atBot (P:Measure ℝ))
    rw [sub_self] at h
    exact h.congr fun t ↦ (he t).symm
  by_cases h : ∃ t : ℝ, 0 < |f t|
  · obtain ⟨t,ht⟩ := h
    exact exists_eq_iSup_abs_of_tendsto_zero_at_ends hC hTop hBot ht
  · have hz (t : ℝ) : |f t| = 0 :=
      le_antisymm (le_of_not_gt fun ht ↦ h ⟨t,ht⟩) (abs_nonneg _)
    refine ⟨0,?_⟩
    change |f 0| = ⨆ t, |f t|
    simp only [hz,ciSup_const]

namespace PlanarPoissonSample

theorem abs_tail_poissonSwitchBridgeEnergyPartialSum_sub_le {N : ℕ} (hN : 4 ≤ N) :
    let μ := (poissonSwitchBrownianBridgePathLaw : Measure C(unitInterval, ℝ))
    let A := μ.map (poissonSwitchBridgeEnergyPartialSum N)
    let a := poissonSwitchVarianceRate/Real.pi^2
    ∀ s t : ℝ, |A.real (Ioi s)-A.real (Ioi t)| ≤ (1/a)*|s-t| := by
  intro μ A a s t
  obtain ⟨g,hg,hB,_,hT⟩ := exists_density_poissonSwitchBridgeEnergyPartialSum_lipschitz hN
  rw [hT]
  rw [← Real.norm_eq_abs,abs_sub_comm s t]
  refine intervalIntegral.norm_integral_le_of_norm_le_const fun u _ ↦ ?_
  rw [Real.norm_of_nonneg (hB u).1]
  exact (hB u).2

theorem continuous_tail_poissonCountNormalizedSwitchBridgeEnergyWithRemainderLaw
    {N : ℕ} (hN : 4 ≤ N) (R : ProbabilityMeasure ℝ) :
    Continuous (fun t : ℝ ↦ (poissonCountNormalizedSwitchBridgeEnergyWithRemainderLaw N R : Measure ℝ).real (Ioi t)) := by
  let μ := (poissonSwitchBrownianBridgePathLaw : Measure C(unitInterval, ℝ))
  let P := μ.map (poissonSwitchBridgeEnergyPartialSum N)
  let h (t : ℝ) := P.real (Ioi t)
  let C := 1/(poissonSwitchVarianceRate/Real.pi^2)
  let c := (4/Real.pi)⁻¹
  have hc : 0 < c := by unfold c; positivity
  have hC : 0 ≤ C := by unfold C; positivity [poissonSwitchVarianceRate_pos]
  have hX := (continuous_poissonSwitchBridgeEnergyPartialSum N).measurable
  have hP : IsProbabilityMeasure P := ⟨by unfold P; rw [Measure.map_apply hX MeasurableSet.univ,preimage_univ,measure_univ]⟩
  have hm : Measurable h := (show Antitone h from fun _ _ h ↦ measureReal_mono (Ioi_subset_Ioi h)).measurable
  have hB (s : ℝ) : |h s| ≤ 1 := by
    rw [abs_of_nonneg (show 0 ≤ h s from ENNReal.toReal_nonneg)]
    exact (measureReal_mono (subset_univ _)).trans_eq probReal_univ
  have hL (s t : ℝ) : |h s-h t| ≤ C*|s-t| := abs_tail_poissonSwitchBridgeEnergyPartialSum_sub_le hN s t
  have hEq (x : ℝ) : (poissonCountNormalizedSwitchBridgeEnergyWithRemainderLaw N R : Measure ℝ).real (Ioi x) =
      ∫ y, h (x/c-y) ∂(R:Measure ℝ) := (measureReal_switchBridgeEnergyWithRemainder_pair_eq_shifted_integrals N R x).2
  simp_rw [hEq]
  have hLip : LipschitzWith C.toNNReal (fun t ↦ ∫ y, h (t-y) ∂(R:Measure ℝ)) := by
    apply LipschitzWith.of_dist_le_mul
    intro s t
    rw [Real.coe_toNNReal _ hC,Real.dist_eq,Real.dist_eq]
    exact abs_integral_shift_sub_le_of_abs_bound (Y := id) measurable_id hm hB hL s t
  exact hLip.continuous.comp (continuous_id.div_const c)

theorem continuous_tail_poissonCountNormalizedSwitchBridgeEnergyLimitLaw :
    Continuous (fun t : ℝ ↦ (poissonCountNormalizedSwitchBridgeEnergyLimitLaw : Measure ℝ).real (Ioi t)) := by
  simp_rw [probability_tail_eq_one_sub_cdf]
  exact continuous_const.sub (continuous_cdf_of_singletons_null _
    measure_poissonCountNormalizedSwitchBridgeEnergyLimitLaw_singleton)

theorem continuous_tailDifference_poissonCountNormalizedSwitchBridgeEnergyMeanCorrectedTruncatedLaw
    {N : ℕ} (hN : 4 ≤ N) :
    Continuous (fun t : ℝ ↦ (poissonCountNormalizedSwitchBridgeEnergyLimitLaw : Measure ℝ).real (Ioi t)-
      (poissonCountNormalizedSwitchBridgeEnergyMeanCorrectedTruncatedLaw N : Measure ℝ).real (Ioi t)) := by
  let μ := (poissonSwitchBrownianBridgePathLaw : Measure C(unitInterval, ℝ))
  let P := μ.map (poissonSwitchBridgeEnergyPartialSum N)
  let E := μ.map unitIntervalPathEnergy
  let c := (4/Real.pi)⁻¹
  let m := poissonSwitchBridgeEnergyOmittedMean N
  let C := 1/(poissonSwitchVarianceRate/Real.pi^2)
  have hC : 0 ≤ C := by unfold C; positivity [poissonSwitchVarianceRate_pos]
  have hPartial : LipschitzWith C.toNNReal (fun t ↦ P.real (Ioi t)) := by
    apply LipschitzWith.of_dist_le_mul
    intro s t
    rw [Real.coe_toNNReal _ hC,Real.dist_eq,Real.dist_eq]
    exact abs_tail_poissonSwitchBridgeEnergyPartialSum_sub_le hN s t
  have hE : ∀ t, E.real (Ioi (t/c)) = (poissonCountNormalizedSwitchBridgeEnergyLimitLaw : Measure ℝ).real (Ioi t) := by
    intro t
    have hc : 0 < c := by unfold c; positivity
    have hMap : (poissonCountNormalizedSwitchBridgeEnergyLimitLaw : Measure ℝ) =
        μ.map (fun f ↦ c*unitIntervalPathEnergy f) := congrArg ProbabilityMeasure.toMeasure
          poissonCountNormalizedSwitchBridgeEnergyLimitLaw_eq_scaledPathEnergy
    rw [hMap,measureReal_map_pos_mul_Ioi μ continuous_unitIntervalPathEnergy.measurable hc t]
  simp_rw [countNormalizedSwitchBridgeEnergyMeanCorrected_tailDifference_eq_unscaled N]
  change Continuous (fun t ↦ E.real (Ioi (t/c))-P.real (Ioi (t/c-m)))
  simp_rw [hE]
  exact continuous_tail_poissonCountNormalizedSwitchBridgeEnergyLimitLaw.sub
    (hPartial.continuous.comp ((continuous_id.div_const c).sub continuous_const))

theorem compensated_energy_kolmogorovDistances_attained {N : ℕ} (hN : 4 ≤ N) :
    let P := poissonCountNormalizedSwitchBridgeEnergyLimitLaw
    let Q₃ := poissonCountNormalizedSwitchBridgeEnergyMeanCorrectedTruncatedLaw N
    let Q₅ := poissonCountNormalizedSwitchBridgeEnergyMomentMatchedLaw N
    let Q₇ := poissonCountNormalizedSwitchBridgeEnergyShiftedGammaLaw N
    ∃ x y z : ℝ,
      |(P:Measure ℝ).real (Ioi x)-(Q₃:Measure ℝ).real (Ioi x)| = kolmogorovDistance P Q₃ ∧
      |(P:Measure ℝ).real (Ioi y)-(Q₅:Measure ℝ).real (Ioi y)| = kolmogorovDistance P Q₅ ∧
      |(P:Measure ℝ).real (Ioi z)-(Q₇:Measure ℝ).real (Ioi z)| = kolmogorovDistance P Q₇ := by
  intro P Q₃ Q₅ Q₇
  have h := continuous_tail_poissonCountNormalizedSwitchBridgeEnergyLimitLaw
  obtain ⟨x,hx⟩ := kolmogorovDistance_attained_of_continuous_tail_difference P Q₃
    (continuous_tailDifference_poissonCountNormalizedSwitchBridgeEnergyMeanCorrectedTruncatedLaw hN)
  obtain ⟨y,hy⟩ := kolmogorovDistance_attained_of_continuous_tail_difference P Q₅
    (h.sub (continuous_tail_poissonCountNormalizedSwitchBridgeEnergyWithRemainderLaw hN
      (poissonSwitchBridgeEnergyGaussianRemainderLaw N)))
  obtain ⟨z,hz⟩ := kolmogorovDistance_attained_of_continuous_tail_difference P Q₇
    (h.sub (continuous_tail_poissonCountNormalizedSwitchBridgeEnergyWithRemainderLaw hN
      (poissonSwitchBridgeEnergyShiftedGammaRemainderLaw N)))
  exact ⟨x,y,z,hx,hy,hz⟩

end PlanarPoissonSample

end NHBandPoisson
