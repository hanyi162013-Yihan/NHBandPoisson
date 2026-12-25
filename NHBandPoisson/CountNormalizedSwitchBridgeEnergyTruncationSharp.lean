module

public import NHBandPoisson.PoissonSwitchBridgeEnergyLaplaceApproximationAsymptotic
public import NHBandPoisson.SwitchProfileEnergyLaplaceLimit
public import NHBandPoisson.LaplaceTestTailBound

/-! The inverse-cubic order is sharp for the mean-corrected
approximation, because a Laplace test has a nonzero cubic-order bias. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped Topology BigOperators

namespace NHBandPoisson.PlanarPoissonSample

private theorem poissonCountNormalizedSwitchBridgeEnergyMeanCorrectedTruncatedLaw_eq_scaled
    (N : ℕ) :
    (poissonCountNormalizedSwitchBridgeEnergyMeanCorrectedTruncatedLaw N : Measure ℝ) =
      (poissonSwitchBrownianBridgePathLaw : Measure C(unitInterval, ℝ)).map
        (fun f ↦ (4/Real.pi)⁻¹ *
          (poissonSwitchBridgeEnergyPartialSum N f + poissonSwitchBridgeEnergyOmittedMean N)) := by
  let μ := (poissonSwitchBrownianBridgePathLaw : Measure C(unitInterval, ℝ))
  let c := (4/Real.pi)⁻¹
  let S := poissonSwitchBridgeEnergyPartialSum N
  let m := poissonSwitchBridgeEnergyOmittedMean N
  have hS : Measurable S := (continuous_poissonSwitchBridgeEnergyPartialSum N).measurable
  change (μ.map (fun f ↦ c*S f)).map (fun x ↦ x+c*m) = μ.map (fun f ↦ c*(S f+m))
  have hShift : Measurable (fun x : ℝ ↦ x+c*m) := measurable_id.add_const _
  rw [Measure.map_map hShift (hS.const_mul c)]
  congr 1
  funext f
  simp only [Function.comp_apply, mul_add]

theorem ae_poissonCountNormalizedSwitchBridgeEnergyMeanCorrectedTruncatedLaw_nonneg (N : ℕ) :
    ∀ᵐ x ∂(poissonCountNormalizedSwitchBridgeEnergyMeanCorrectedTruncatedLaw N : Measure ℝ), 0 ≤ x := by
  rw [poissonCountNormalizedSwitchBridgeEnergyMeanCorrectedTruncatedLaw_eq_scaled]
  have hS : Measurable (fun f ↦ (4/Real.pi)⁻¹ *
      (poissonSwitchBridgeEnergyPartialSum N f + poissonSwitchBridgeEnergyOmittedMean N)) :=
    ((continuous_poissonSwitchBridgeEnergyPartialSum N).measurable.add_const _).const_mul _
  refine (ae_map_iff hS.aemeasurable (measurableSet_le measurable_const measurable_id)).mpr ?_
  have hm : 0 ≤ poissonSwitchBridgeEnergyOmittedMean N := by
    rw [← integral_poissonSwitchBridgeEnergy_remainder_eq_omittedMean]
    exact integral_nonneg fun f ↦ sub_nonneg.mpr (poissonSwitchBridgeEnergyPartialSum_le N f)
  exact ae_of_all _ fun f ↦ mul_nonneg (by positivity)
    (add_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hm)

theorem integral_exp_neg_mul_poissonCountNormalizedSwitchBridgeEnergyMeanCorrectedTruncatedLaw
    {u : ℝ} (N : ℕ) :
    (∫ x, Real.exp (-u*x) ∂(poissonCountNormalizedSwitchBridgeEnergyMeanCorrectedTruncatedLaw N : Measure ℝ)) =
      poissonSwitchBridgeEnergyMeanCorrectedLaplace (u/(4/Real.pi)) N := by
  let S := poissonSwitchBridgeEnergyPartialSum N
  let m := poissonSwitchBridgeEnergyOmittedMean N
  let c := (4/Real.pi)⁻¹
  let E (f : C(unitInterval, ℝ)) := c*(S f+m)
  let G (x : ℝ) := Real.exp (-u*x)
  have hE : Measurable E :=
    ((continuous_poissonSwitchBridgeEnergyPartialSum N).measurable.add_const m).const_mul c
  have hG : Measurable G := Real.continuous_exp.measurable.comp (measurable_id.const_mul (-u))
  rw [poissonCountNormalizedSwitchBridgeEnergyMeanCorrectedTruncatedLaw_eq_scaled]
  change (∫ x, G x ∂((poissonSwitchBrownianBridgePathLaw:Measure C(unitInterval, ℝ)).map E)) = _
  rw [integral_map hE.aemeasurable hG.aestronglyMeasurable]
  have he (f : C(unitInterval, ℝ)) : G (E f) = Real.exp (-(u/(4/Real.pi))*m) *
      Real.exp (-(u/(4/Real.pi))*S f) := by
    unfold E G c
    rw [← Real.exp_add]
    congr 1
    rw [div_eq_mul_inv]
    ring
  change (∫ f, G (E f) ∂(poissonSwitchBrownianBridgePathLaw : Measure C(unitInterval, ℝ))) = _
  simp_rw [he, integral_const_mul]
  rfl

theorem eventually_exists_tail_error_ge_invCube
    {d : ℝ} (hd : d <
      poissonSwitchBridgeEnergyLaplace 1 * ((poissonSwitchVarianceRate/Real.pi^2)^2/3)) :
    ∀ᶠ N : ℕ in atTop, ∃ x : ℝ,
      d/(N:ℝ)^3 <
        |(poissonCountNormalizedSwitchBridgeEnergyLimitLaw : Measure ℝ).real (Ioi x) -
          (poissonCountNormalizedSwitchBridgeEnergyMeanCorrectedTruncatedLaw N : Measure ℝ).real (Ioi x)| := by
  let Q := (poissonCountNormalizedSwitchBridgeEnergyLimitLaw : Measure ℝ)
  let P (N : ℕ) := (poissonCountNormalizedSwitchBridgeEnergyMeanCorrectedTruncatedLaw N : Measure ℝ)
  let u := 4/Real.pi
  have hu : 0 < u := by unfold u; positivity
  have hQ : (∫ x, Real.exp (-u*x) ∂Q) = poissonSwitchBridgeEnergyLaplace 1 := by
    rw [integral_exp_neg_mul_poissonCountNormalizedSwitchBridgeEnergyLimitLaw hu.le]
    change poissonSwitchBridgeEnergyLaplace (u/u) = _
    rw [div_self hu.ne']
  have hP (N : ℕ) : (∫ x, Real.exp (-u*x) ∂(P N)) =
      poissonSwitchBridgeEnergyMeanCorrectedLaplace 1 N := by
    rw [integral_exp_neg_mul_poissonCountNormalizedSwitchBridgeEnergyMeanCorrectedTruncatedLaw]
    change poissonSwitchBridgeEnergyMeanCorrectedLaplace (u/u) N = _
    rw [div_self hu.ne']
  have hT := tendsto_cube_mul_poissonSwitchBridgeEnergyLaplace_sub_meanCorrectedLaplace
    (u := 1) (by norm_num)
  rw [one_mul] at hT
  filter_upwards [hT.eventually (lt_mem_nhds hd), eventually_gt_atTop (0:ℕ)] with N hN hN₀
  by_contra! h
  have hAbs := abs_integral_exp_neg_mul_sub_le_of_uniform_tail Q (P N)
    ae_poissonCountNormalizedSwitchBridgeEnergyLimitLaw_nonneg
    (ae_poissonCountNormalizedSwitchBridgeEnergyMeanCorrectedTruncatedLaw_nonneg N) hu h
  rw [hQ, hP N] at hAbs
  have hn : 0 < (N:ℝ)^3 := pow_pos (by exact_mod_cast hN₀) _
  have hh := mul_le_mul_of_nonneg_left ((le_abs_self _).trans hAbs) hn.le
  rw [mul_div_cancel₀ _ hn.ne'] at hh
  exact hN.not_ge hh

theorem exists_pos_eventually_tail_error_ge_invCube :
    ∃ d : ℝ, 0 < d ∧ ∀ᶠ N : ℕ in atTop, ∃ x : ℝ,
      d/(N:ℝ)^3 <
        |(poissonCountNormalizedSwitchBridgeEnergyLimitLaw : Measure ℝ).real (Ioi x) -
          (poissonCountNormalizedSwitchBridgeEnergyMeanCorrectedTruncatedLaw N : Measure ℝ).real (Ioi x)| := by
  let c := poissonSwitchBridgeEnergyLaplace 1 * ((poissonSwitchVarianceRate/Real.pi^2)^2/3)
  have hc : 0 < c := mul_pos (poissonSwitchBridgeEnergyLaplace_pos zero_le_one)
    (div_pos (sq_pos_of_pos (div_pos poissonSwitchVarianceRate_pos (sq_pos_of_pos Real.pi_pos)))
      (by norm_num))
  exact ⟨c/2, half_pos hc, eventually_exists_tail_error_ge_invCube (half_lt_self hc)⟩

end NHBandPoisson.PlanarPoissonSample
