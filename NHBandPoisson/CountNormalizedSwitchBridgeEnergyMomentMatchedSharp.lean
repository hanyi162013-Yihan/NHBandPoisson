module

public import NHBandPoisson.CountNormalizedSwitchBridgeEnergyMomentMatchedFifthPowerTail
public import NHBandPoisson.CountNormalizedSwitchBridgeEnergyMomentMatchedLaplace
public import NHBandPoisson.PoissonSwitchBridgeEnergyOmittedMeanBounds
public import NHBandPoisson.GaussianNegativeLaplaceLeakage
public import NHBandPoisson.SwitchProfileEnergyLaplaceLimit
public import NHBandPoisson.LaplaceTestTailBound

/-! The fifth-power Laplace bias supplies a sharp lower bound for
threshold error. The Gaussian replacement's negative support contributes
only exponentially small error to the bounded Laplace test. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace NHBandPoisson.PlanarPoissonSample

set_option maxHeartbeats 1800000 in
theorem eventually_momentMatched_laplace_clipping_error_le :
    ∀ᶠ N : ℕ in atTop,
      let P := (poissonCountNormalizedSwitchBridgeEnergyMomentMatchedLaw N : Measure ℝ)
      let u := 4/Real.pi
      0 ≤ (∫ x, Real.exp (-u*x) ∂P)-(∫ x, Real.exp (-u*max x 0) ∂P) ∧
        (∫ x, Real.exp (-u*x) ∂P)-(∫ x, Real.exp (-u*max x 0) ∂P) ≤
          Real.exp (-(3*(N:ℝ)/16)) := by
  filter_upwards [eventually_poissonSwitchBridgeEnergyOmittedGaussian_parameters] with N h
  dsimp only
  let μ := (poissonSwitchBrownianBridgePathLaw : Measure C(unitInterval, ℝ))
  let ν := (poissonSwitchBridgeEnergyGaussianRemainderLaw N : Measure ℝ)
  let u := 4/Real.pi
  let c := (4/Real.pi)⁻¹
  let X := poissonSwitchBridgeEnergyPartialSum N
  let W (p : C(unitInterval, ℝ) × ℝ) := X p.1+p.2
  have hu : 0 < u := by unfold u; positivity
  have hc : 0 < c := inv_pos.mpr hu
  have he : u*c = 1 := mul_inv_cancel₀ hu.ne'
  have hX : Measurable X := (continuous_poissonSwitchBridgeEnergyPartialSum N).measurable
  have hW : Measurable W := (hX.comp measurable_fst).add measurable_snd
  have hx (f : C(unitInterval, ℝ)) : 0 ≤ X f := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hE : Measurable (fun t : ℝ ↦ Real.exp (-u*t)) :=
    Real.continuous_exp.measurable.comp (measurable_id.const_mul _)
  have hF : Measurable (fun t : ℝ ↦ Real.exp (-u*max t 0)) :=
    Real.continuous_exp.measurable.comp ((measurable_id.max measurable_const).const_mul _)
  have hRaw (t : ℝ) : -u*(c*t) = -t := by rw [← mul_assoc, neg_mul, he, neg_one_mul]
  have hClip (t : ℝ) : -u*max (c*t) 0 = -max t 0 := by
    rcases le_or_gt 0 t with ht | ht
    · rw [max_eq_left ht, max_eq_left (mul_nonneg hc.le ht), hRaw]
    · rw [max_eq_right ht.le, max_eq_right (mul_nonpos_of_nonneg_of_nonpos hc.le ht.le),mul_zero,neg_zero]
  have hPair := integral_exp_neg_add_sub_clipped_le_of_gaussian (μ := μ) hX hx
    (poissonSwitchBridgeEnergyOmittedVariance_pos N) h.1
  have h₁ :
      (∫ x, Real.exp (-u*x) ∂(poissonCountNormalizedSwitchBridgeEnergyMomentMatchedLaw N : Measure ℝ)) =
        ∫ p, Real.exp (-W p) ∂μ.prod ν := by
    change (∫ x, Real.exp (-u*x) ∂(μ.prod ν).map (fun p ↦ c*W p)) = _
    rw [integral_map (hW.const_mul c).aemeasurable hE.aestronglyMeasurable]
    change (∫ p, Real.exp (-u*(c*W p)) ∂μ.prod ν) = _
    simp_rw [hRaw]
  have h₂ :
      (∫ x, Real.exp (-u*max x 0) ∂(poissonCountNormalizedSwitchBridgeEnergyMomentMatchedLaw N : Measure ℝ)) =
        ∫ p, Real.exp (-max (W p) 0) ∂μ.prod ν := by
    change (∫ x, Real.exp (-u*max x 0) ∂(μ.prod ν).map (fun p ↦ c*W p)) = _
    rw [integral_map (hW.const_mul c).aemeasurable hF.aestronglyMeasurable]
    change (∫ p, Real.exp (-u*max (c*W p) 0) ∂μ.prod ν) = _
    simp_rw [hClip]
  change 0 ≤ (∫ p, Real.exp (-W p) ∂μ.prod ν)-(∫ p, Real.exp (-max (W p) 0) ∂μ.prod ν) ∧
    (∫ p, Real.exp (-W p) ∂μ.prod ν)-(∫ p, Real.exp (-max (W p) 0) ∂μ.prod ν) ≤ _ at hPair
  rw [← h₁, ← h₂] at hPair
  refine ⟨hPair.1, hPair.2.trans (Real.exp_le_exp.mpr ?_)⟩
  rw [neg_div]
  exact neg_le_neg h.2

set_option maxHeartbeats 1800000 in
theorem eventually_exists_momentMatched_tail_error_ge_fifth_power
    {d : ℝ} (hd : d < poissonSwitchBridgeEnergyLaplace 1 *
      (4*(poissonSwitchVarianceRate/Real.pi^2)^3/15)) :
    ∀ᶠ N : ℕ in atTop, ∃ x : ℝ,
      d/(N:ℝ)^5 <
        |(poissonCountNormalizedSwitchBridgeEnergyLimitLaw : Measure ℝ).real (Ioi x) -
          (poissonCountNormalizedSwitchBridgeEnergyMomentMatchedLaw N : Measure ℝ).real (Ioi x)| := by
  let Q := (poissonCountNormalizedSwitchBridgeEnergyLimitLaw : Measure ℝ)
  let P (N : ℕ) := (poissonCountNormalizedSwitchBridgeEnergyMomentMatchedLaw N : Measure ℝ)
  let u := 4/Real.pi
  have hu : 0 < u := by unfold u; positivity
  let L (ν : Measure ℝ) := ∫ x, Real.exp (-u*x) ∂ν
  let J (ν : Measure ℝ) := ∫ x, Real.exp (-u*max x 0) ∂ν
  let κ := poissonSwitchBridgeEnergyLaplace 1 * (4*(poissonSwitchVarianceRate/Real.pi^2)^3/15)
  have hT : Tendsto (fun N : ℕ ↦ (N:ℝ)^5*(L (P N)-L Q)) atTop (𝓝 κ) := by
    have h := tendsto_fifth_power_mul_normalized_momentMatchedLaplace_sub_laplace hu.le
    dsimp only at h
    change Tendsto (fun N : ℕ ↦ (N:ℝ)^5*(L (P N)-L Q)) atTop
      (𝓝 (poissonSwitchBridgeEnergyLaplace (u/u) *
        (4*(u/u*(poissonSwitchVarianceRate/Real.pi^2))^3/15))) at h
    simpa only [div_self hu.ne',one_mul,κ] using h
  have hE : Tendsto (fun N : ℕ ↦ (N:ℝ)^5*Real.exp (-(3*(N:ℝ)/16))) atTop (𝓝 0) := by
    have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 5 (3/16) (by norm_num)).comp
      (tendsto_natCast_atTop_atTop : Tendsto (fun N : ℕ ↦ (N:ℝ)) atTop atTop)
    refine h.congr fun N ↦ ?_
    change (N:ℝ)^(5:ℝ)*Real.exp (-(3/16)*(N:ℝ)) = _
    rw [show (5:ℝ) = ((5:ℕ):ℝ) by norm_num, Real.rpow_natCast]
    congr 2
    ring
  have hSub : Tendsto (fun N : ℕ ↦ (N:ℝ)^5*(L (P N)-L Q) -
      (N:ℝ)^5*Real.exp (-(3*(N:ℝ)/16))) atTop (𝓝 κ) := by simpa only [sub_zero] using hT.sub hE
  have hQ : J Q = L Q := by
    refine integral_congr_ae ?_
    filter_upwards [ae_poissonCountNormalizedSwitchBridgeEnergyLimitLaw_nonneg] with x hx
    rw [max_eq_left hx]
  filter_upwards [hSub.eventually (lt_mem_nhds hd), eventually_momentMatched_laplace_clipping_error_le,
    eventually_gt_atTop (0:ℕ)] with N hN hC hn₀
  by_contra! h
  have hJ : |J Q-J (P N)| ≤ d/(N:ℝ)^5 :=
    abs_integral_exp_neg_mul_clipped_sub_le_of_uniform_tail Q (P N) hu h
  have hAbs : J (P N)-J Q ≤ d/(N:ℝ)^5 := (le_abs_self _).trans (by rwa [abs_sub_comm])
  have hDiff : L (P N)-L Q ≤ Real.exp (-(3*(N:ℝ)/16))+d/(N:ℝ)^5 := by
    have hc := hC.2
    change L (P N)-J (P N) ≤ _ at hc
    linarith [hc,hAbs,hQ]
  have hn : 0 < (N:ℝ)^5 := pow_pos (by exact_mod_cast hn₀) _
  have hLe := mul_le_mul_of_nonneg_left hDiff hn.le
  rw [mul_add, mul_div_cancel₀ _ hn.ne'] at hLe
  exact hN.not_ge (by linarith)

theorem exists_pos_eventually_momentMatched_tail_error_ge_fifth_power :
    ∃ d : ℝ, 0 < d ∧ ∀ᶠ N : ℕ in atTop, ∃ x : ℝ,
      d/(N:ℝ)^5 <
        |(poissonCountNormalizedSwitchBridgeEnergyLimitLaw : Measure ℝ).real (Ioi x) -
          (poissonCountNormalizedSwitchBridgeEnergyMomentMatchedLaw N : Measure ℝ).real (Ioi x)| := by
  let a := poissonSwitchVarianceRate/Real.pi^2
  let κ := poissonSwitchBridgeEnergyLaplace 1 * (4*a^3/15)
  have ha : 0 < a := div_pos poissonSwitchVarianceRate_pos (sq_pos_of_pos Real.pi_pos)
  have hκ : 0 < κ := mul_pos (poissonSwitchBridgeEnergyLaplace_pos zero_le_one) (by positivity)
  exact ⟨κ/2,half_pos hκ,eventually_exists_momentMatched_tail_error_ge_fifth_power (half_lt_self hκ)⟩

end NHBandPoisson.PlanarPoissonSample
