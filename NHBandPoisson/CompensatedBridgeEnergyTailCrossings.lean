module

public import NHBandPoisson.CountNormalizedSwitchBridgeEnergyShiftedGammaTailProfile
public import NHBandPoisson.ProbabilityTailDensityBehavior
public import NHBandPoisson.DerivativeSignChanges

/-! Each compensated reference eventually underestimates the exact
tail at one fixed positive threshold and overestimates it at another. -/

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Interval Topology

namespace NHBandPoisson

def EventuallyBothSignsTailError (P : ProbabilityMeasure ℝ) (Q : ℕ → ProbabilityMeasure ℝ) : Prop :=
  ∃ x y : ℝ, 0 < x ∧ 0 < y ∧ ∀ᶠ N : ℕ in atTop,
    (Q N:Measure ℝ).real (Ioi x) < (P:Measure ℝ).real (Ioi x) ∧
      (P:Measure ℝ).real (Ioi y) < (Q N:Measure ℝ).real (Ioi y)

theorem exists_positive_tail_profile_both_signs {J : ℝ → ℝ} {b c : ℝ}
    (hb : b ≠ 0) (hc : 0 < c)
    (hPos : ∃ u > (0:ℝ), 0 < J u) (hNeg : ∃ v > (0:ℝ), J v < 0) :
    ∃ x y : ℝ, 0 < x ∧ 0 < y ∧ 0 < b*J (x/c) ∧ b*J (y/c) < 0 := by
  obtain ⟨u,hu,huJ⟩ := hPos
  obtain ⟨v,hv,hvJ⟩ := hNeg
  rcases lt_or_gt_of_ne hb with hh | hh
  · refine ⟨v*c,u*c,mul_pos hv hc,mul_pos hu hc,?_,?_⟩
    · rw [mul_div_cancel_right₀ _ hc.ne']
      exact mul_pos_of_neg_of_neg hh hvJ
    · rw [mul_div_cancel_right₀ _ hc.ne']
      exact mul_neg_of_neg_of_pos hh huJ
  · refine ⟨u*c,v*c,mul_pos hu hc,mul_pos hv hc,?_,?_⟩
    · rw [mul_div_cancel_right₀ _ hc.ne']
      exact mul_pos hh huJ
    · rw [mul_div_cancel_right₀ _ hc.ne']
      exact mul_neg_of_pos_of_neg hh hvJ

theorem eventuallyBothSignsTailError_of_profile
    (p : ℕ) (P : ProbabilityMeasure ℝ) (Q : ℕ → ProbabilityMeasure ℝ)
    {J : ℝ → ℝ} {b c : ℝ} (hb : b ≠ 0) (hc : 0 < c)
    (hPos : ∃ u > (0:ℝ), 0 < J u) (hNeg : ∃ v > (0:ℝ), J v < 0)
    (h : TendstoUniformly (fun (N : ℕ) x ↦ (N:ℝ)^p*
      ((P:Measure ℝ).real (Ioi x)-(Q N:Measure ℝ).real (Ioi x))) (fun x ↦ b*J (x/c)) atTop) :
    EventuallyBothSignsTailError P Q := by
  obtain ⟨x,y,hx,hy,hx',hy'⟩ := exists_positive_tail_profile_both_signs hb hc hPos hNeg
  refine ⟨x,y,hx,hy,?_⟩
  filter_upwards [(h.tendsto_at x).eventually (lt_mem_nhds hx'),(h.tendsto_at y).eventually (gt_mem_nhds hy')]
    with N h₁ h₂
  have hn : 0 ≤ (N:ℝ)^p := by positivity
  constructor
  · by_contra! hbad
    exact h₁.not_ge (mul_nonpos_of_nonneg_of_nonpos hn (sub_nonpos.mpr hbad))
  · by_contra! hbad
    exact h₂.not_ge (mul_nonneg hn (sub_nonneg.mpr hbad))

namespace PlanarPoissonSample

set_option maxHeartbeats 2500000 in
theorem exists_bridge_energy_density_derivatives_both_signs :
    ∃ g D H J : ℝ → ℝ,
      (∀ t, HasDerivAt g (D t) t) ∧
      (∀ t, HasDerivAt D (H t) t) ∧
      (∀ t, HasDerivAt H (J t) t) ∧
      (∀ s t : ℝ, ((poissonSwitchBrownianBridgePathLaw : Measure C(unitInterval, ℝ)).map
        unitIntervalPathEnergy).real (Ioi s) -
        ((poissonSwitchBrownianBridgePathLaw : Measure C(unitInterval, ℝ)).map
          unitIntervalPathEnergy).real (Ioi t) = ∫ u in s..t, g u) ∧
      ((∃ x > (0:ℝ), 0 < D x) ∧ ∃ x > (0:ℝ), D x < 0) ∧
      ((∃ x > (0:ℝ), 0 < H x) ∧ ∃ x > (0:ℝ), H x < 0) ∧
      ((∃ x > (0:ℝ), 0 < J x) ∧ ∃ x > (0:ℝ), J x < 0) := by
  obtain ⟨M,K,hM,hK,g,D,H,J,hD,hH,hJ,hB,hL,hTail,_⟩ :=
    exists_thrice_smooth_density_poissonSwitchBridgeEnergy_and_partialSums_with_bounds
  let μ := (poissonSwitchBrownianBridgePathLaw : Measure C(unitInterval, ℝ))
  let P := μ.map unitIntervalPathEnergy
  have hE := continuous_unitIntervalPathEnergy.measurable
  have hPP : IsProbabilityMeasure P :=
    ⟨by unfold P; rw [Measure.map_apply hE MeasurableSet.univ,preimage_univ,measure_univ]⟩
  have hPos : ∀ᵐ x ∂P, 0 ≤ x := by
    change ∀ᵐ x ∂μ.map unitIntervalPathEnergy, 0 ≤ x
    refine (ae_map_iff hE.aemeasurable measurableSet_Ici).mpr (ae_of_all _ fun f ↦ ?_)
    exact integral_nonneg fun t ↦ sq_nonneg _
  obtain ⟨hZero,hGT,hDT,hHT,_⟩ :=
    probability_tail_density_and_derivatives_behavior hPos hM hK hD hH hJ (fun t ↦ (hB t).1) hL hTail
  let F := cdf P
  have hg : Continuous g := continuous_iff_continuousAt.mpr fun t ↦ (hD t).continuousAt
  have hF (t : ℝ) : HasDerivAt F (g t) t := by
    refine (hasDerivAt_cdf_of_tail_integral (A := P) hg hTail t).congr_of_eventuallyEq
      (Eventually.of_forall fun x ↦ ?_)
    unfold F
    rw [cdf_eq_real,← compl_Ioi,measureReal_compl measurableSet_Ioi,probReal_univ]
  have hF₀ : F (-1) = 0 := by
    have hS : ∀ᵐ x ∂P, x ∉ Iic (-1:ℝ) := hPos.mono fun _ hx ↦ not_le.mpr (by linarith)
    have hz : P (Iic (-1:ℝ)) = 0 := by simpa only [not_not,setOf_mem_eq] using ae_iff.mp hS
    unfold F
    rw [cdf_eq_real,measureReal_def,hz,ENNReal.toReal_zero]
  obtain ⟨z,hz,hzF⟩ := ((eventually_gt_atTop (0:ℝ)).and
    ((tendsto_cdf_atTop P).eventually (lt_mem_nhds (show (0:ℝ)<1 by norm_num)))).exists
  have hFC : Continuous F := continuous_iff_continuousAt.mpr fun t ↦ (hF t).continuousAt
  obtain ⟨x,hx,hxD⟩ := exists_hasDerivAt_eq_slope F g (show (-1:ℝ)<z by linarith)
    hFC.continuousOn (fun t _ ↦ hF t)
  have hxG : 0 < g x := by rw [hxD,hF₀,sub_zero]; exact div_pos hzF (by linarith)
  have hx₀ : 0 < x := by
    by_contra! h
    exact hxG.ne' (hZero x h).1
  obtain ⟨hDpos,hDneg⟩ := exists_positive_derivative_both_signs_of_zero_ends
    hD (hZero 0 le_rfl).1 hGT hx₀ hxG.ne'
  obtain ⟨y,hy,hyD⟩ := hDpos
  obtain ⟨hHpos,hHneg⟩ := exists_positive_derivative_both_signs_of_zero_ends
    hH (hZero 0 le_rfl).2.1 hDT hy hyD.ne'
  obtain ⟨w,hw,hwH⟩ := hHpos
  obtain ⟨hJpos,hJneg⟩ := exists_positive_derivative_both_signs_of_zero_ends
    hJ (hZero 0 le_rfl).2.2.1 hHT hw hwH.ne'
  exact ⟨g,D,H,J,hD,hH,hJ,hTail,⟨⟨y,hy,hyD⟩,hDneg⟩,⟨⟨w,hw,hwH⟩,hHneg⟩,⟨hJpos,hJneg⟩⟩

set_option maxHeartbeats 2500000 in
theorem compensated_energy_tail_errors_eventually_both_signs :
    let P := poissonCountNormalizedSwitchBridgeEnergyLimitLaw
    EventuallyBothSignsTailError P poissonCountNormalizedSwitchBridgeEnergyMeanCorrectedTruncatedLaw ∧
      EventuallyBothSignsTailError P poissonCountNormalizedSwitchBridgeEnergyMomentMatchedLaw ∧
      EventuallyBothSignsTailError P poissonCountNormalizedSwitchBridgeEnergyShiftedGammaLaw := by
  intro Q
  obtain ⟨g,D,H,J,hD,hH,hJ,hTail,⟨hDpos,hDneg⟩,⟨hHpos,hHneg⟩,⟨hJpos,hJneg⟩⟩ :=
    exists_bridge_energy_density_derivatives_both_signs
  obtain ⟨g',D',H',J',hD',hH',hJ',hTail',_,h₃,h₅,h₇⟩ :=
    exists_tendstoUniformly_compensated_energy_tail_profiles
  obtain ⟨he,heD,heH,heJ⟩ := eq_of_tail_density_derivatives hD hH hJ hD' hH' hJ' hTail hTail'
  subst g'
  subst D'
  subst H'
  subst J'
  let a := poissonSwitchVarianceRate/Real.pi^2
  have ha : 0 < a := div_pos poissonSwitchVarianceRate_pos (sq_pos_of_pos Real.pi_pos)
  have hc : 0 < (4/Real.pi)⁻¹ := by positivity
  exact ⟨eventuallyBothSignsTailError_of_profile 3 Q _ (neg_ne_zero.mpr (by positivity : 0 < a^2/3).ne')
      hc hDpos hDneg h₃,
    eventuallyBothSignsTailError_of_profile 5 Q _ (show 4*a^3/15 ≠ 0 by positivity)
      hc hHpos hHneg h₅,
    eventuallyBothSignsTailError_of_profile 7 Q _ (neg_ne_zero.mpr (by positivity : 0 < 8*a^4/175).ne')
      hc hJpos hJneg h₇⟩

end PlanarPoissonSample

end NHBandPoisson
