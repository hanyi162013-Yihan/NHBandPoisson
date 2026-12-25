module

public import NHBandPoisson.RingCenteredBridgeMaximumUpperTail
public import NHBandPoisson.RingBlockMassMaximumLimit
public import NHBandPoisson.GaussianSquareTailAsymptotic

/-! The centered bridge has the same quadratic logarithmic tail
exponent as one of its Gaussian coordinates. -/

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal Topology

namespace NHBandPoisson

theorem eventually_pos_le_scaled_measureReal_centeredBridge_norm_gt {q : ℝ}
    (hq : 0 ≤ q) (hq' : q < 1) :
    ∃ c > (0 : ℝ), ∀ᶠ x : ℝ in atTop, c ≤ x * Real.exp ((4 * (1 - q)) * x ^ 2) *
      (quadraticRingCenteredBridgeLaw q hq hq' : Measure C(unitInterval, ℝ)).real {f | x < ‖f‖} := by
  let μ := (quadraticRingCenteredBridgeLaw q hq hq' : Measure C(unitInterval, ℝ))
  let v := (1 / (8 * (1 - q)) : ℝ).toNNReal
  let G := gaussianReal 0 v
  let E (f : C(unitInterval, ℝ)) := f 0
  let S (x : ℝ) := x ^ 2
  let c := gaussianSquareTailConstant v
  have hv : 0 < v := Real.toNNReal_pos.mpr (by positivity)
  have hc : 0 < c := by unfold c gaussianSquareTailConstant; positivity
  have hG : μ.map E = G := quadraticRingCenteredBridgeLaw_map_eval hq hq' 0
  have hE : Measurable E := ContinuousMap.measurable_eval _
  have hS : Measurable S := measurable_id.pow_const 2
  have hRate : gaussianSquareTailRate v = 4 * (1 - q) := by
    rw [gaussianSquareTailRate, show (v : ℝ) = 1 / (8 * (1 - q)) from Real.coe_toNNReal _ (by positivity)]
    field_simp [(sub_pos.mpr hq').ne']
    ring
  have hLim := (tendsto_gaussianSquare_scaled_tail hv).comp (tendsto_pow_atTop (by decide : 2 ≠ 0))
  have hTail (x : ℝ) (hx : 0 < x) :
      (G.map S).real (Ioi (x ^ 2)) = μ.real {f | x < |E f|} := by
    have he : S ⁻¹' Ioi (x ^ 2) = {t : ℝ | x < |t|} := by
      ext t
      change x ^ 2 < t ^ 2 ↔ x < |t|
      rw [← sq_lt_sq₀ hx.le (abs_nonneg t), sq_abs]
    rw [map_measureReal_apply hS measurableSet_Ioi, he, ← hG,
      map_measureReal_apply hE (measurableSet_lt measurable_const continuous_abs.measurable)]
    rfl
  refine ⟨c / 2, half_pos hc, ?_⟩
  filter_upwards [eventually_gt_atTop (0 : ℝ), hLim.eventually (Ioi_mem_nhds (half_lt_self hc))]
    with x hx hAbove
  change c / 2 < Real.sqrt (x ^ 2) * Real.exp (gaussianSquareTailRate v * x ^ 2) *
    (G.map S).real (Ioi (x ^ 2)) at hAbove
  rw [Real.sqrt_sq hx.le, hRate, hTail x hx] at hAbove
  have hSub : {f | x < |E f|} ⊆ {f : C(unitInterval, ℝ) | x < ‖f‖} := fun f hf ↦
    (show x < |E f| from hf).trans_le (by
      simpa only [E, Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm f 0)
  exact hAbove.le.trans (mul_le_mul_of_nonneg_left (measureReal_mono hSub) (by positivity))

theorem tendsto_log_measureReal_centeredBridge_norm_gt_div_sq {q : ℝ}
    (hq : 0 ≤ q) (hq' : q < 1) :
    Tendsto (fun x : ℝ ↦ Real.log
      ((quadraticRingCenteredBridgeLaw q hq hq' : Measure C(unitInterval, ℝ)).real {f | x < ‖f‖}) /
        x ^ 2) atTop (𝓝 (-(4 * (1 - q)))) := by
  let B := 4 * (1 - q)
  let T (x : ℝ) := (quadraticRingCenteredBridgeLaw q hq hq' : Measure C(unitInterval, ℝ)).real {f | x < ‖f‖}
  have hB : 0 < B := by dsimp [B]; positivity
  have hPower : Tendsto (fun x : ℝ ↦ x ^ 2) atTop atTop := tendsto_pow_atTop (by decide)
  have hConst (c : ℝ) : Tendsto (fun x : ℝ ↦ Real.log c / x ^ 2) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero, Function.comp_def] using
      ((tendsto_inv_atTop_zero.comp hPower).const_mul (Real.log c))
  have hLoss : Tendsto (fun x : ℝ ↦ Real.log x / x ^ 2) atTop (𝓝 0) := by
    have hLog : Tendsto (fun x : ℝ ↦ Real.log x / x) atTop (𝓝 0) := by
      simpa only [pow_one, one_mul, add_zero] using
        Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    have h := hLog.mul tendsto_inv_atTop_zero
    rw [mul_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    change (Real.log x / x) * x⁻¹ = Real.log x / x ^ 2
    field_simp [hx.ne']
  obtain ⟨c, hc, hLower⟩ := eventually_pos_le_scaled_measureReal_centeredBridge_norm_gt hq hq'
  have hTpos : ∀ᶠ x : ℝ in atTop, 0 < T x := by
    filter_upwards [eventually_gt_atTop (0 : ℝ), hLower] with x hx h
    change c ≤ x * Real.exp (B * x ^ 2) * T x at h
    by_contra! hNonpos
    exact (not_le_of_gt hc) (h.trans (mul_nonpos_of_nonneg_of_nonpos (by positivity) hNonpos))
  apply tendsto_order.mpr
  constructor
  · intro a ha
    have hV : Tendsto (fun x : ℝ ↦ -B + (Real.log c - Real.log x) / x ^ 2) atTop (𝓝 (-B)) := by
      simpa only [sub_div, sub_zero, add_zero] using ((hConst c).sub hLoss).const_add (-B)
    filter_upwards [hLower, hTpos, eventually_gt_atTop (0 : ℝ), hV.eventually (Ioi_mem_nhds ha)]
      with x h hT hx hA
    change c ≤ x * Real.exp (B * x ^ 2) * T x at h
    have hlog := Real.log_le_log hc h
    rw [Real.log_mul (mul_pos hx (Real.exp_pos _)).ne' hT.ne',
      Real.log_mul hx.ne' (Real.exp_pos _).ne', Real.log_exp] at hlog
    have hxSq := sq_pos_of_pos hx
    refine hA.trans_le ((le_div_iff₀ hxSq).mpr ?_)
    rw [show (-B + (Real.log c - Real.log x) / x ^ 2) * x ^ 2 =
      -B * x ^ 2 + (Real.log c - Real.log x) by
      rw [add_mul, div_mul_cancel₀ _ hxSq.ne']]
    linarith only [hlog]
  · intro a ha
    obtain ⟨b, hb, hb'⟩ := exists_between (show max 0 (-a) < B from
      max_lt_iff.mpr ⟨hB, by linarith only [ha]⟩)
    have hb0 := (le_max_left _ _).trans_lt hb
    have hab : -b < a := by linarith only [(le_max_right 0 (-a)).trans_lt hb]
    obtain ⟨K, hK, hUpper⟩ := eventually_measureReal_centeredBridge_norm_gt_le_exp hq hq' hb0 hb'
    have hV : Tendsto (fun x : ℝ ↦ -b + Real.log K / x ^ 2) atTop (𝓝 (-b)) := by
      simpa only [add_zero] using (hConst K).const_add (-b)
    filter_upwards [hUpper, hTpos, eventually_gt_atTop (0 : ℝ), hV.eventually (Iio_mem_nhds hab)]
      with x h hT hx hA
    change T x ≤ K * Real.exp (-b * x ^ 2) at h
    have hlog := Real.log_le_log hT h
    rw [Real.log_mul hK.ne' (Real.exp_pos _).ne', Real.log_exp] at hlog
    have hxSq := sq_pos_of_pos hx
    refine lt_of_le_of_lt ((div_le_iff₀ hxSq).mpr ?_) hA
    rw [show (-b + Real.log K / x ^ 2) * x ^ 2 = -b * x ^ 2 + Real.log K by
      rw [add_mul, div_mul_cancel₀ _ hxSq.ne']]
    linarith only [hlog]

theorem tendsto_log_one_sub_cdf_centeredBridgeNorm_div_sq {q : ℝ} (hq : 0 ≤ q) (hq' : q < 1) :
    Tendsto (fun x : ℝ ↦ Real.log
      (1 - cdf (quadraticRingCenteredBridgeNormLaw q hq hq' : Measure ℝ) x) / x ^ 2)
      atTop (𝓝 (-(4 * (1 - q)))) := by
  refine (tendsto_log_measureReal_centeredBridge_norm_gt_div_sq hq hq').congr fun x ↦ ?_
  let Q := (quadraticRingCenteredBridgeNormLaw q hq hq' : Measure ℝ)
  have hNorm : Q.real (Ioi x) =
      (quadraticRingCenteredBridgeLaw q hq hq' : Measure C(unitInterval, ℝ)).real {f | x < ‖f‖} :=
    map_measureReal_apply continuous_norm.measurable measurableSet_Ioi
  have hAdd := measureReal_add_measureReal_compl (μ := Q) (measurableSet_Iic (a := x))
  rw [compl_Iic, probReal_univ, hNorm] at hAdd
  have he : (quadraticRingCenteredBridgeLaw q hq hq' : Measure C(unitInterval, ℝ)).real {f | x < ‖f‖} =
      1 - cdf Q x := by
    rw [cdf_eq_real]
    linarith only [hAdd]
  rw [he]

end NHBandPoisson

