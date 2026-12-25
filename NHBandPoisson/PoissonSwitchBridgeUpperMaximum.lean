module

public import NHBandPoisson.GaussianIntervalDensityLimit
public import NHBandPoisson.PoissonSwitchBridgeCrossingBounds
public import NHBandPoisson.PoissonSwitchBrownianUpperMaximum
public import NHBandPoisson.PoissonSwitchVariancePositive

/-! The one-sided Brownian bridge maximum has the exact Rayleigh
tail at the Poisson switch variance rate. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace NHBandPoisson.PlanarPoissonSample

private theorem tendsto_switchGaussian_mass_over_near_interval {e : ℕ → ℝ}
    (he : ∀ n, 0 < e n) (hE : Tendsto e atTop (𝓝 0)) (c t : ℝ) :
    Tendsto (fun n ↦ (poissonSwitchGaussianLimitLaw:Measure ℝ).real
      (Ioc (c+t*e n) (c+(t+2)*e n))/(2*e n)) atTop
      (𝓝 (gaussianPDFReal 0 poissonSwitchVarianceRate.toNNReal c)) := by
  have hV : poissonSwitchVarianceRate.toNNReal ≠ 0 :=
    (Real.toNNReal_pos.mpr poissonSwitchVarianceRate_pos).ne'
  have hA : Tendsto (fun n ↦ c+t*e n) atTop (𝓝 c) := by
    simpa only [mul_zero,add_zero] using (hE.const_mul t).const_add c
  have hB : Tendsto (fun n ↦ c+(t+2)*e n) atTop (𝓝 c) := by
    simpa only [mul_zero,add_zero] using (hE.const_mul (t+2)).const_add c
  have h := tendsto_gaussianReal_interval_mass_div_length 0 hV hA hB (fun n ↦ by nlinarith [he n])
  refine h.congr fun n ↦ ?_
  change (poissonSwitchGaussianLimitLaw:Measure ℝ).real (Ioc (c+t*e n) (c+(t+2)*e n))/
    ((c+(t+2)*e n)-(c+t*e n)) = _
  rw [show (c+(t+2)*e n)-(c+t*e n) = 2*e n by ring]

private theorem measureReal_poissonSwitchBrownianBridgePathLaw_crossing_pos {a : ℝ} (ha : 0 < a) :
    (poissonSwitchBrownianBridgePathLaw:Measure C(unitInterval, ℝ)).real (pathAbove a) =
      Real.exp (-(2*a^2)/poissonSwitchVarianceRate) := by
  let V := poissonSwitchVarianceRate
  let G := (poissonSwitchGaussianLimitLaw:Measure ℝ)
  let B := (poissonSwitchBrownianBridgePathLaw:Measure C(unitInterval, ℝ)).real (pathAbove a)
  let e (m : ℕ) := (a/4)*((2:ℝ)^m)⁻¹
  have hPos (m : ℕ) : 0 < e m := by unfold e; positivity
  have hE : Tendsto e atTop (𝓝 0) := by
    have h := ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2)).inv_tendsto_atTop).const_mul (a/4)
    rwa [mul_zero] at h
  have hSmall (m : ℕ) : 2*e m ≤ a := by
    have hi : ((2:ℝ)^m)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
    have he : e m ≤ a/4 := mul_le_of_le_one_right (by positivity) hi
    linarith
  let L (m : ℕ) := G.real (Ioc (2*a+e m) (2*a+3*e m))/(2*e m)
  let U (m : ℕ) := G.real (Ioc (2*a-3*e m) (2*a-e m))/(2*e m)
  let D (m : ℕ) := G.real (Ioc (-e m) (e m))/(2*e m)
  let g := gaussianPDFReal 0 V.toNNReal
  have hL : Tendsto L atTop (𝓝 (g (2*a))) := by
    simpa only [one_mul,show (1:ℝ)+2=3 by norm_num] using
      tendsto_switchGaussian_mass_over_near_interval hPos hE (2*a) 1
  have hU : Tendsto U atTop (𝓝 (g (2*a))) := by
    simpa only [U,G,g,V,show (-3:ℝ)+2 = -1 by norm_num,neg_mul,one_mul,sub_eq_add_neg] using
      tendsto_switchGaussian_mass_over_near_interval hPos hE (2*a) (-3)
  have hD : Tendsto D atTop (𝓝 (g 0)) := by
    simpa only [show (-1:ℝ)+2 = 1 by norm_num,neg_mul,one_mul,zero_add] using
      tendsto_switchGaussian_mass_over_near_interval hPos hE 0 (-1)
  have hP (m : ℕ) : L m ≤ D m*B ∧ D m*B ≤ U m := by
    have h := poissonSwitchBridgeCrossing_endpoint_band_bounds (hPos m) (hSmall m)
    have hDen : 0 ≤ 2*e m := by positivity
    change G.real (Ioc (2*a+e m) (2*a+3*e m)) ≤ G.real (Ioc (-e m) (e m))*B ∧
      G.real (Ioc (-e m) (e m))*B ≤ G.real (Ioc (2*a-3*e m) (2*a-e m)) at h
    unfold L D U
    rw [div_mul_eq_mul_div]
    exact ⟨div_le_div_of_nonneg_right h.1 hDen,div_le_div_of_nonneg_right h.2 hDen⟩
  have hDB := hD.mul_const B
  have hEq : g 0*B = g (2*a) :=
    (le_of_tendsto_of_tendsto' hDB hU (fun m ↦ (hP m).2)).antisymm
      (le_of_tendsto_of_tendsto' hL hDB (fun m ↦ (hP m).1))
  have hV : V.toNNReal ≠ 0 := (Real.toNNReal_pos.mpr poissonSwitchVarianceRate_pos).ne'
  have hg₀ : 0 < g 0 := gaussianPDFReal_pos _ _ _ hV
  have hExp : g (2*a) = g 0*Real.exp (-(2*a^2)/V) := by
    unfold g gaussianPDFReal
    rw [Real.coe_toNNReal _ poissonSwitchVarianceRate_nonneg]
    simp only [sub_zero,zero_pow (by decide : (2:ℕ) ≠ 0),neg_zero,zero_div,Real.exp_zero,mul_one]
    congr 2
    dsimp [V]
    field_simp [poissonSwitchVarianceRate_pos.ne']
  rw [hExp] at hEq
  exact mul_left_cancel₀ hg₀.ne' hEq

theorem measureReal_poissonSwitchBrownianBridgePathLaw_crossing {a : ℝ} (ha : 0 ≤ a) :
    (poissonSwitchBrownianBridgePathLaw:Measure C(unitInterval, ℝ)).real (pathAbove a) =
      Real.exp (-(2*a^2)/poissonSwitchVarianceRate) := by
  rcases ha.eq_or_lt with he | ha
  · subst a
    simp only [zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero,neg_zero,zero_div,Real.exp_zero]
    let Q := (poissonSwitchBrownianBridgePathLaw:Measure C(unitInterval, ℝ))
    let d (m : ℕ) := ((2:ℝ)^m)⁻¹
    have h₀ (m : ℕ) : 0 < d m := by unfold d; positivity
    have hD : Tendsto d atTop (𝓝 0) :=
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2)).inv_tendsto_atTop
    have h := (Real.continuous_exp.continuousAt.tendsto.comp
      ((((hD.pow 2).const_mul 2).neg).div_const poissonSwitchVarianceRate))
    simp only [zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero,neg_zero,zero_div,Real.exp_zero] at h
    have hL : 1 ≤ Q.real (pathAbove 0) := by
      apply le_of_tendsto h
      apply Eventually.of_forall
      intro m
      change Real.exp (-(2*(d m)^2)/poissonSwitchVarianceRate) ≤ _
      rw [← measureReal_poissonSwitchBrownianBridgePathLaw_crossing_pos (h₀ m)]
      exact measureReal_mono (fun _ ⟨t,ht⟩ ↦ ⟨t,(h₀ m).trans ht⟩)
    exact (measureReal_le_one).antisymm hL
  · exact measureReal_poissonSwitchBrownianBridgePathLaw_crossing_pos ha

def poissonSwitchBrownianBridgeUpperMaximumLaw : ProbabilityMeasure ℝ :=
  poissonSwitchBrownianBridgePathLaw.map unitIntervalSupremum

theorem measureReal_poissonSwitchBrownianBridgeUpperMaximumLaw_Ioi {a : ℝ} (ha : 0 ≤ a) :
    (poissonSwitchBrownianBridgeUpperMaximumLaw:Measure ℝ).real (Ioi a) =
      Real.exp (-(2*a^2)/poissonSwitchVarianceRate) := by
  have h : unitIntervalSupremum ⁻¹' Ioi a = pathAbove a := by
    ext f
    exact lt_unitIntervalSupremum_iff a f
  unfold poissonSwitchBrownianBridgeUpperMaximumLaw Measure.real
  rw [ProbabilityMeasure.toMeasure_map,Measure.map_apply continuous_unitIntervalSupremum.measurable
    measurableSet_Ioi,h]
  exact measureReal_poissonSwitchBrownianBridgePathLaw_crossing ha

end NHBandPoisson.PlanarPoissonSample
