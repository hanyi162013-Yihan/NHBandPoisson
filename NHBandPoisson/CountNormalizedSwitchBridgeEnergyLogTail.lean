module

public import NHBandPoisson.CountNormalizedSwitchBridgeEnergyTailLower

/-! The largest Gaussian sine mode determines the exact
logarithmic tail decay rate of the normalized bridge energy. -/

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology ProbabilityTheory NNReal

namespace NHBandPoisson.PlanarPoissonSample

set_option maxHeartbeats 2000000 in
theorem tendsto_log_measureReal_poissonCountNormalizedSwitchBridgeEnergyLimitLaw_Ioi :
    Tendsto (fun t : ℝ ↦ Real.log ((poissonCountNormalizedSwitchBridgeEnergyLimitLaw:Measure ℝ).real (Ioi t))/t)
      atTop (𝓝 (-poissonCountNormalizedSwitchBridgeEnergyCriticalExponent)) := by
  let intensity := 4/Real.pi
  let V := poissonSwitchBridgeSineVariance 0
  let β := poissonCountNormalizedSwitchBridgeEnergyCriticalExponent
  let r (t : ℝ) := Real.sqrt (intensity*t)
  let C := (Real.sqrt (2*Real.pi*V))⁻¹
  let P (t : ℝ) := (poissonCountNormalizedSwitchBridgeEnergyLimitLaw:Measure ℝ).real (Ioi t)
  have hIntensity : 0 < intensity := by unfold intensity; positivity
  have hV : 0 < V := poissonSwitchBridgeSineVariance_pos 0
  have hC : 0 < C := by unfold C; positivity
  have hβ : β = intensity/(2*V) := poissonCountNormalizedSwitchBridgeEnergyCriticalExponent_eq_leadingMode
  have hβ₀ : 0 < β := hβ ▸ div_pos hIntensity (by positivity)
  have hLow (t : ℝ) (ht : 0 ≤ t) :
      C*Real.exp (-(r t+2)^2/(2*V)) ≤ P t := by
    have h := gaussianPDFReal_le_measureReal_poissonCountNormalizedSwitchBridgeEnergyLimitLaw_Ioi ht
    simpa only [gaussianPDFReal_def,sub_zero,
      Real.coe_toNNReal _ (poissonSwitchBridgeSineVariance_pos 0).le] using h
  have hPos (t : ℝ) (ht : 0 ≤ t) : 0 < P t :=
    (mul_pos hC (Real.exp_pos _)).trans_le (hLow t ht)
  have hInv : Tendsto (fun t : ℝ ↦ t⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have hRt : Tendsto r atTop atTop :=
    Real.tendsto_sqrt_atTop.comp ((tendsto_const_mul_atTop_of_pos hIntensity).mpr tendsto_id)
  have hRDiv : Tendsto (fun t : ℝ ↦ r t/t) atTop (𝓝 0) := by
    have h := (hInv.comp hRt).const_mul intensity
    rw [mul_zero] at h
    apply h.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    have hr : 0 < r t := Real.sqrt_pos_of_pos (mul_pos hIntensity ht)
    change intensity*(r t)⁻¹ = r t/t
    field_simp [hr.ne',ht.ne']
    nlinarith [show (r t)^2 = intensity*t from Real.sq_sqrt (mul_nonneg hIntensity.le ht.le)]
  let D (t : ℝ) := Real.log C*t⁻¹-(intensity+4*(r t/t)+4*t⁻¹)/(2*V)
  have hD : Tendsto D atTop (𝓝 (-β)) := by
    have h := (hInv.const_mul (Real.log C)).sub
      ((((hRDiv.const_mul 4).const_add intensity).add (hInv.const_mul 4)).div_const (2*V))
    simpa only [D,hβ,mul_zero,add_zero,zero_sub] using h
  have hLogLower (t : ℝ) (ht : 0 < t) : D t ≤ Real.log (P t)/t := by
    have h := Real.log_le_log (mul_pos hC (Real.exp_pos _)) (hLow t ht.le)
    rw [Real.log_mul hC.ne' (Real.exp_ne_zero _),Real.log_exp] at h
    have he : D t = (Real.log C+(-(r t+2)^2/(2*V)))/t := by
      unfold D
      field_simp [ht.ne',hV.ne']
      nlinarith [show (r t)^2 = intensity*t from Real.sq_sqrt (mul_nonneg hIntensity.le ht.le)]
    exact he ▸ div_le_div_of_nonneg_right h ht.le
  change Tendsto (fun t : ℝ ↦ Real.log (P t)/t) atTop (𝓝 (-β))
  apply tendsto_order.mpr
  constructor
  · intro b hb
    filter_upwards [(tendsto_order.mp hD).1 b hb,eventually_gt_atTop (0:ℝ)] with t hD' ht
    exact hD'.trans_le (hLogLower t ht)
  · intro b hb
    let δ := min (β/2) ((b+β)/2)
    let a := β-δ
    have hδ : 0 < δ := lt_min_iff.mpr ⟨by linarith,by linarith⟩
    have ha : 0 < a := by
      have h := min_le_left (β/2) ((b+β)/2)
      change δ ≤ β/2 at h
      unfold a
      linarith
    have hcrit : a < β := sub_lt_self _ hδ
    have hb' : -a < b := by
      have h := min_le_right (β/2) ((b+β)/2)
      change δ ≤ (b+β)/2 at h
      unfold a
      linarith
    let x := Real.sqrt (2*(a/intensity)*poissonSwitchVarianceRate)
    let M := Real.sqrt (x/Real.sin x)
    have hCher (t : ℝ) : P t ≤ M*Real.exp (-a*t) :=
      measureReal_poissonCountNormalizedSwitchBridgeEnergyLimitLaw_chernoff ha hcrit t
    have hM : 0 < M := by
      have h := hCher 0
      rw [mul_zero,Real.exp_zero,mul_one] at h
      exact (hPos 0 le_rfl).trans_le h
    let U (t : ℝ) := Real.log M*t⁻¹-a
    have hU : Tendsto U atTop (𝓝 (-a)) := by
      simpa only [U,mul_zero,zero_sub] using (hInv.const_mul (Real.log M)).sub_const a
    filter_upwards [(tendsto_order.mp hU).2 b hb',eventually_gt_atTop (0:ℝ)] with t hU' ht
    apply lt_of_le_of_lt _ hU'
    have h := Real.log_le_log (hPos t ht.le) (hCher t)
    rw [Real.log_mul hM.ne' (Real.exp_ne_zero _),Real.log_exp] at h
    have he : (Real.log M+(-a*t))/t = U t := by
      unfold U
      field_simp [ht.ne']
      ring
    rw [← he]
    exact div_le_div_of_nonneg_right h ht.le

end NHBandPoisson.PlanarPoissonSample
