module

public import NHBandPoisson.CountNormalizedSwitchBridgeEnergyShiftedGammaWorstTail
public import NHBandPoisson.ProbabilityTailDensityBehavior

/-! The three leading worst-threshold errors are attained at finite,
strictly positive energy thresholds. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped Interval Topology

namespace NHBandPoisson.PlanarPoissonSample

private theorem exists_pos_eq_iSup_abs_of_zero_left
    {f : ℝ → ℝ} (hC : Continuous f) (hTop : Tendsto f atTop (𝓝 0))
    (hZero : ∀ x ≤ (0:ℝ), f x = 0) (hSup : 0 < ⨆ x, |f x|) :
    ∃ x > (0:ℝ), |f x| = ⨆ t, |f t| := by
  have hBot : Tendsto f atBot (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_le_atBot (0:ℝ)] with x hx
    exact (hZero x hx).symm
  have hP : ∃ x : ℝ, 0 < |f x| := by
    by_contra! h
    exact hSup.not_ge (ciSup_le h)
  obtain ⟨x,hx⟩ := hP
  obtain ⟨y,hy⟩ := exists_eq_iSup_abs_of_tendsto_zero_at_ends hC hTop hBot hx
  refine ⟨y,?_,hy⟩
  by_contra! h
  rw [hZero y h,abs_zero] at hy
  exact hSup.ne' hy.symm

set_option maxHeartbeats 2000000 in
theorem exists_compensated_energy_positive_maximizing_thresholds :
    ∃ g D H J : ℝ → ℝ,
      (∀ t, HasDerivAt g (D t) t) ∧
      (∀ t, HasDerivAt D (H t) t) ∧
      (∀ t, HasDerivAt H (J t) t) ∧
      (∀ s t : ℝ, ((poissonSwitchBrownianBridgePathLaw : Measure C(unitInterval, ℝ)).map
        unitIntervalPathEnergy).real (Ioi s) -
        ((poissonSwitchBrownianBridgePathLaw : Measure C(unitInterval, ℝ)).map
          unitIntervalPathEnergy).real (Ioi t) = ∫ u in s..t, g u) ∧
      Continuous J ∧ (∀ t ≤ (0:ℝ), D t = 0 ∧ H t = 0 ∧ J t = 0) ∧
      Tendsto D atTop (𝓝 0) ∧ Tendsto H atTop (𝓝 0) ∧ Tendsto J atTop (𝓝 0) ∧
      ∃ x y z : ℝ, 0 < x ∧ 0 < y ∧ 0 < z ∧
        (0 < |D x| ∧ |D x| = ⨆ t, |D t|) ∧
        (0 < |H y| ∧ |H y| = ⨆ t, |H t|) ∧
        (0 < |J z| ∧ |J z| = ⨆ t, |J t|) := by
  obtain ⟨M,K,hM,hK,g,D,H,J,hD,hH,hJ,hB,hL,hTail,_⟩ :=
    exists_thrice_smooth_density_poissonSwitchBridgeEnergy_and_partialSums_with_bounds
  obtain ⟨g',D',H',J',hD',hH',hJ',hTail',hLimits⟩ :=
    exists_compensated_energy_kolmogorovDistance_limits
  let μ := (poissonSwitchBrownianBridgePathLaw : Measure C(unitInterval, ℝ))
  let P := μ.map unitIntervalPathEnergy
  have hE := continuous_unitIntervalPathEnergy.measurable
  have hPP : IsProbabilityMeasure P :=
    ⟨by unfold P; rw [Measure.map_apply hE MeasurableSet.univ,preimage_univ,measure_univ]⟩
  have hPos : ∀ᵐ x ∂P, 0 ≤ x := by
    change ∀ᵐ x ∂μ.map unitIntervalPathEnergy, 0 ≤ x
    refine (ae_map_iff hE.aemeasurable measurableSet_Ici).mpr (ae_of_all _ fun f ↦ ?_)
    exact integral_nonneg fun t ↦ sq_nonneg _
  obtain ⟨he,heD,heH,heJ⟩ := eq_of_tail_density_derivatives (P := P) hD hH hJ hD' hH' hJ' hTail hTail'
  subst g'
  subst D'
  subst H'
  subst J'
  obtain ⟨hZero,hDT,hHT,hJT⟩ :=
    probability_tail_density_derivatives_behavior hPos hM hK hD hH hJ (fun t ↦ (hB t).1) hL hTail
  let a := poissonSwitchVarianceRate/Real.pi^2
  have ha : 0 < a := div_pos poissonSwitchVarianceRate_pos (sq_pos_of_pos Real.pi_pos)
  have hSD : 0 < ⨆ t, |D t| :=
    pos_of_mul_pos_right hLimits.1.1 (by positivity : 0 ≤ a^2/3)
  have hSH : 0 < ⨆ t, |H t| :=
    pos_of_mul_pos_right hLimits.2.1.1 (by positivity : 0 ≤ 4*a^3/15)
  have hSJ : 0 < ⨆ t, |J t| :=
    pos_of_mul_pos_right hLimits.2.2.1 (by positivity : 0 ≤ 8*a^4/175)
  have hDC : Continuous D := continuous_iff_continuousAt.mpr fun t ↦ (hH t).continuousAt
  have hHC : Continuous H := continuous_iff_continuousAt.mpr fun t ↦ (hJ t).continuousAt
  have hJC : Continuous J := by
    apply LipschitzWith.continuous (K := K.toNNReal)
    apply LipschitzWith.of_dist_le_mul
    intro s t
    rw [Real.coe_toNNReal _ hK,Real.dist_eq,Real.dist_eq]
    exact (hL s t).2.2
  obtain ⟨x,hx,hX⟩ := exists_pos_eq_iSup_abs_of_zero_left hDC hDT (fun t ht ↦ (hZero t ht).1) hSD
  obtain ⟨y,hy,hY⟩ := exists_pos_eq_iSup_abs_of_zero_left hHC hHT (fun t ht ↦ (hZero t ht).2.1) hSH
  obtain ⟨z,hz,hZ⟩ := exists_pos_eq_iSup_abs_of_zero_left hJC hJT (fun t ht ↦ (hZero t ht).2.2) hSJ
  exact ⟨g,D,H,J,hD,hH,hJ,hTail,hJC,hZero,hDT,hHT,hJT,x,y,z,hx,hy,hz,⟨hX.symm ▸ hSD,hX⟩,
    ⟨hY.symm ▸ hSH,hY⟩,⟨hZ.symm ▸ hSJ,hZ⟩⟩

end NHBandPoisson.PlanarPoissonSample
