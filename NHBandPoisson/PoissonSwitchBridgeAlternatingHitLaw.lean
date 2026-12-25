module

public import NHBandPoisson.PoissonSwitchBridgeAlternatingHitBounds
public import NHBandPoisson.GaussianIntervalDensityLimit
public import NHBandPoisson.PoissonSwitchVariancePositive

/-! Shrinking the endpoint band gives the exact probability of every
finite alternating crossing sequence in the Brownian bridge. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped NNReal Topology

namespace NHBandPoisson.PlanarPoissonSample

private theorem tendsto_switchGaussian_open_band_mass_div_length
    {b e : ℕ → ℝ} {c : ℝ} (hb : Tendsto b atTop (𝓝 c)) (he : Tendsto e atTop (𝓝 0))
    (hePos : ∀ m, 0 < e m) :
    Tendsto (fun m ↦ (poissonSwitchGaussianLimitLaw : Measure ℝ).real
      (Ioo (b m-e m) (b m+e m))/(2*e m)) atTop
        (𝓝 (gaussianPDFReal 0 poissonSwitchVarianceRate.toNNReal c)) := by
  have hV : poissonSwitchVarianceRate.toNNReal ≠ 0 :=
    (Real.toNNReal_pos.mpr poissonSwitchVarianceRate_pos).ne'
  have hA : Tendsto (fun m ↦ b m-e m) atTop (𝓝 c) := by simpa only [sub_zero] using hb.sub he
  have hB : Tendsto (fun m ↦ b m+e m) atTop (𝓝 c) := by simpa only [add_zero] using hb.add he
  refine (tendsto_gaussianReal_open_interval_mass_div_length 0 hV hA hB
    (fun m ↦ by linarith [hePos m])).congr fun m ↦ ?_
  change (poissonSwitchGaussianLimitLaw : Measure ℝ).real (Ioo (b m-e m) (b m+e m))/
    ((b m+e m)-(b m-e m)) = _
  rw [show (b m+e m)-(b m-e m) = 2*e m by ring]

set_option maxHeartbeats 6000000 in
theorem measureReal_poissonSwitchBrownianBridgePathLaw_alternating_hits_up_center
    {a c : ℝ} (hC : |c| < a) (n : ℕ) :
    (poissonSwitchBrownianBridgePathLaw : Measure C(unitInterval, ℝ)).real
      (unitIntervalAlternatingHitSet a c n true) =
      Real.exp (-(bridgeAlternatingEndpointCenter c a n)^2/(2*poissonSwitchVarianceRate)) := by
  let V := poissonSwitchVarianceRate
  let G := (poissonSwitchGaussianLimitLaw : Measure ℝ)
  let B := (poissonSwitchBrownianBridgePathLaw : Measure C(unitInterval, ℝ)).real
    (unitIntervalAlternatingHitSet a c n true)
  have hGap : 0 < a-|c| := sub_pos.mpr hC
  let e (m : ℕ) := ((a-|c|)/4)*((2:ℝ)^m)⁻¹
  have hPos (m : ℕ) : 0 < e m := by unfold e; positivity
  have hE : Tendsto e atTop (𝓝 0) := by
    have h := ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2)).inv_tendsto_atTop).const_mul ((a-|c|)/4)
    rwa [mul_zero] at h
  have hSmall (m : ℕ) : 2*e m+|c| ≤ a := by
    have hi : ((2:ℝ)^m)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
    have h : e m ≤ (a-|c|)/4 := mul_le_of_le_one_right (by positivity) hi
    linarith
  let d := 2*(n:ℝ)
  let p := (-1:ℝ)^n*(-c)
  let C := bridgeAlternatingEndpointCenter c a n
  let bL (m : ℕ) := bridgeAlternatingEndpointCenter c (a+e m) n
  let bU (m : ℕ) := bridgeAlternatingEndpointCenter c (a-e m) n
  let L (m : ℕ) := G.real (Ioo (bL m-e m) (bL m+e m))/(2*e m)
  let U (m : ℕ) := G.real (Ioo (bU m-e m) (bU m+e m))/(2*e m)
  let D (m : ℕ) := G.real (Ioo (-e m) (e m))/(2*e m)
  let g := gaussianPDFReal 0 V.toNNReal
  have hbL : Tendsto bL atTop (𝓝 C) := by
    simpa only [bL,C,bridgeAlternatingEndpointCenter,d,p,add_zero] using
      (((hE.const_add a).const_mul d).const_add c).add_const p
  have hbU : Tendsto bU atTop (𝓝 C) := by
    simpa only [bU,C,bridgeAlternatingEndpointCenter,d,p,sub_zero] using
      (((hE.const_sub a).const_mul d).const_add c).add_const p
  have hL : Tendsto L atTop (𝓝 (g C)) := tendsto_switchGaussian_open_band_mass_div_length hbL hE hPos
  have hU : Tendsto U atTop (𝓝 (g C)) := tendsto_switchGaussian_open_band_mass_div_length hbU hE hPos
  have hD : Tendsto D atTop (𝓝 (g 0)) := by
    simpa only [zero_sub,zero_add] using tendsto_switchGaussian_open_band_mass_div_length (b:=fun _ : ℕ ↦ (0:ℝ))
      tendsto_const_nhds hE hPos
  have hP (m : ℕ) : L m ≤ D m*B ∧ D m*B ≤ U m := by
    have h := poissonSwitchBridgeAlternatingHits_endpoint_band_bounds_center (hPos m) (hSmall m) n
    unfold L D U
    rw [div_mul_eq_mul_div]
    have hDen : 0 ≤ 2*e m := by positivity
    exact ⟨div_le_div_of_nonneg_right h.1 hDen,div_le_div_of_nonneg_right h.2 hDen⟩
  have hDB := hD.mul_const B
  have hEq : g 0*B = g C :=
    (le_of_tendsto_of_tendsto' hDB hU (fun m ↦ (hP m).2)).antisymm
      (le_of_tendsto_of_tendsto' hL hDB (fun m ↦ (hP m).1))
  have hV : V.toNNReal ≠ 0 := (Real.toNNReal_pos.mpr poissonSwitchVarianceRate_pos).ne'
  have hg₀ : 0 < g 0 := gaussianPDFReal_pos _ _ _ hV
  have hExp : g C = g 0*Real.exp (-C^2/(2*V)) := by
    unfold g gaussianPDFReal
    rw [Real.coe_toNNReal _ poissonSwitchVarianceRate_nonneg]
    simp only [V,sub_zero,zero_pow (by decide : (2:ℕ) ≠ 0),neg_zero,zero_div,Real.exp_zero,mul_one]
  rw [hExp] at hEq
  exact mul_left_cancel₀ hg₀.ne' hEq

theorem measureReal_poissonSwitchBrownianBridgePathLaw_alternating_hits_down_center
    {a c : ℝ} (hC : |c| < a) (n : ℕ) :
    (poissonSwitchBrownianBridgePathLaw : Measure C(unitInterval, ℝ)).real
      (unitIntervalAlternatingHitSet a c n false) =
      Real.exp (-(bridgeAlternatingEndpointCenter (-c) a n)^2/(2*poissonSwitchVarianceRate)) := by
  rw [measureReal_poissonSwitchBrownianBridgePathLaw_alternating_hits_down_eq_up_neg_center]
  exact measureReal_poissonSwitchBrownianBridgePathLaw_alternating_hits_up_center
    (by simpa only [abs_neg] using hC) n

set_option maxHeartbeats 6000000 in
theorem measureReal_poissonSwitchBrownianBridgePathLaw_alternating_hits_up
    {a : ℝ} (ha : 0 < a) (n : ℕ) :
    (poissonSwitchBrownianBridgePathLaw : Measure C(unitInterval, ℝ)).real
      (unitIntervalAlternatingHitSet a 0 n true) =
      Real.exp (-(2*((n:ℝ)*a)^2)/poissonSwitchVarianceRate) := by
  have h := measureReal_poissonSwitchBrownianBridgePathLaw_alternating_hits_up_center
    (c:=0) (by simpa only [abs_zero] using ha) n
  simp only [bridgeAlternatingEndpointCenter,neg_zero,mul_zero,zero_add,add_zero] at h
  rw [h]
  congr 1
  field_simp [poissonSwitchVarianceRate_pos.ne']

theorem measureReal_poissonSwitchBrownianBridgePathLaw_alternating_hits
    {a : ℝ} (ha : 0 < a) (n : ℕ) (up : Bool) :
    (poissonSwitchBrownianBridgePathLaw : Measure C(unitInterval, ℝ)).real
      (unitIntervalAlternatingHitSet a 0 n up) =
      Real.exp (-(2*((n:ℝ)*a)^2)/poissonSwitchVarianceRate) := by
  cases up
  · rw [measureReal_poissonSwitchBrownianBridgePathLaw_alternating_hits_down_eq_up]
    exact measureReal_poissonSwitchBrownianBridgePathLaw_alternating_hits_up ha n
  · exact measureReal_poissonSwitchBrownianBridgePathLaw_alternating_hits_up ha n

end NHBandPoisson.PlanarPoissonSample
