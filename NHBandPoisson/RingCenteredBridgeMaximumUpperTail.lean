module

public import NHBandPoisson.RingCenteredBridgeGaussianIncrements
public import NHBandPoisson.UnitDyadicGaussianNormTail

/-! Refining the reference grid makes its remainder negligible at any
Gaussian exponent below the one-coordinate exponent. -/

@[expose] public noncomputable section

open Filter MeasureTheory Metric ProbabilityTheory Set
open scoped NNReal Topology

namespace NHBandPoisson

theorem measureReal_abs_eval_quadraticRingCenteredBridge_gt_le {q : ℝ}
    (hq : 0 ≤ q) (hq' : q < 1) (t : unitInterval) {x : ℝ} (hx : 0 ≤ x) :
    (quadraticRingCenteredBridgeLaw q hq hq' : Measure C(unitInterval, ℝ)).real
      {f | x < |f t|} ≤ 2 * Real.exp (-(4 * (1 - q)) * x ^ 2) := by
  have h := measureReal_abs_gt_le_of_subgaussian (hasSubgaussianMGF_quadraticRingCenteredBridge_eval hq hq' t) hx
  rw [Real.coe_toNNReal _ (by positivity)] at h
  have he : -x ^ 2 / (2 * (1 / (8 * (1 - q)))) = -(4 * (1 - q)) * x ^ 2 := by
    field_simp [(sub_pos.mpr hq').ne']
    ring
  simpa only [he] using h

theorem measureReal_dyadicEdge_quadraticRingCenteredBridge_gt_le {q : ℝ}
    (hq : 0 ≤ q) (hq' : q < 1) (m : ℕ) (i : Fin (2 ^ m)) {x : ℝ} (hx : 0 ≤ x) :
    (quadraticRingCenteredBridgeLaw q hq hq' : Measure C(unitInterval, ℝ)).real
      {f | x < dist (f (unitDyadicGrid m i.castSucc)) (f (unitDyadicGrid m i.succ))} ≤
        2 * Real.exp (-(2 * (1 - q) / 3) * (2 : ℝ) ^ m * x ^ 2 / 2) := by
  let s := unitDyadicGrid m i.castSucc
  let t := unitDyadicGrid m i.succ
  let D := 2 * (1 - q) / 3
  have hD : 0 < D := by dsimp [D]; positivity
  have hDist : dist s t = ((2 : ℝ) ^ m)⁻¹ :=
    (dist_comm _ _).trans (dist_unitDyadicGrid_adjacent m i)
  have h := measureReal_abs_gt_le_of_subgaussian
    (hasSubgaussianMGF_quadraticRingCenteredBridge_eval_sub hq hq' s t) hx
  change _ ≤ 2 * Real.exp (-x ^ 2 / (2 * (((dist s t / D).toNNReal : ℝ≥0) : ℝ))) at h
  rw [Real.coe_toNNReal _ (div_nonneg dist_nonneg hD.le), hDist] at h
  have he : -x ^ 2 / (2 * (((2 : ℝ) ^ m)⁻¹ / D)) = -D * (2 : ℝ) ^ m * x ^ 2 / 2 := by
    field_simp [hD.ne', pow_ne_zero m (by norm_num : (2 : ℝ) ≠ 0)]
  change (quadraticRingCenteredBridgeLaw q hq hq' : Measure C(unitInterval, ℝ)).real
    {f | x < dist (f s) (f t)} ≤ 2 * Real.exp (-D * (2 : ℝ) ^ m * x ^ 2 / 2)
  simpa only [Real.dist_eq, he] using h

theorem eventually_measureReal_centeredBridge_norm_gt_le_exp {q : ℝ}
    (hq : 0 ≤ q) (hq' : q < 1) {b : ℝ} (hb : 0 < b) (hb' : b < 4 * (1 - q)) :
    ∃ K > (0 : ℝ), ∀ᶠ x : ℝ in atTop,
      (quadraticRingCenteredBridgeLaw q hq hq' : Measure C(unitInterval, ℝ)).real
        {f | x < ‖f‖} ≤ K * Real.exp (-b * x ^ 2) := by
  let B := 4 * (1 - q)
  let D := 2 * (1 - q) / 3
  let t := Real.sqrt (b / B)
  let d := (1 - t) / 4
  have hB : 0 < B := by dsimp [B]; positivity
  have hD : 0 < D := by dsimp [D]; positivity
  have hT : 0 < t := Real.sqrt_pos.mpr (div_pos hb hB)
  have htSq : t ^ 2 = b / B := Real.sq_sqrt (div_nonneg hb.le hB.le)
  have ht' : t < 1 := by
    have h : t ^ 2 < 1 := htSq ▸ (div_lt_one hB).mpr hb'
    exact lt_of_not_ge fun ht₁ ↦ (not_le_of_gt h)
      (by simpa only [one_pow] using pow_le_pow_left₀ zero_le_one ht₁ 2)
  have hd : 0 < d := div_pos (sub_pos.mpr ht') (by norm_num)
  have hBD : B * t ^ 2 = b := by rw [htSq, mul_div_cancel₀ _ hB.ne']
  have hmT := (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).const_mul_atTop
    (mul_pos hD (sq_pos_of_pos hd))
  obtain ⟨m, hm⟩ := (hmT.eventually (eventually_ge_atTop b)).exists
  let M := D * (2 : ℝ) ^ m * d ^ 2
  have hM : b ≤ M := by simpa only [M, mul_assoc, mul_comm (d ^ 2)] using hm
  have hMpos : 0 < M := hb.trans_le hM
  let K := 2 * ((2 : ℝ) ^ m + 1) + (2 : ℝ) ^ (m + 3)
  have hK : 0 < K := by dsimp [K]; positivity
  refine ⟨K, hK, ?_⟩
  have hPower : Tendsto (fun x : ℝ ↦ x ^ 2) atTop atTop := tendsto_pow_atTop (by decide)
  have hExp : Tendsto (fun x : ℝ ↦ Real.exp (-(M * x ^ 2) / 8)) atTop (𝓝 0) := by
    have h : 0 < M / 8 := div_pos hMpos (by norm_num)
    refine (Real.tendsto_exp_atBot.comp
      (tendsto_neg_atTop_atBot.comp (hPower.const_mul_atTop h))).congr ?_
    intro x
    change Real.exp (-(M / 8 * x ^ 2)) = _
    congr 1
    ring
  filter_upwards [eventually_ge_atTop (0 : ℝ),
    hExp.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))] with x hx hExpSmall
  have hSmall : Real.exp (-(D * (2 : ℝ) ^ m * (d * x) ^ 2) / 8) ≤ 1 / 4 := by
    rw [show D * (2 : ℝ) ^ m * (d * x) ^ 2 = M * x ^ 2 by dsimp only [M]; ring]
    exact hExpSmall.le
  have h := measureReal_norm_gt_le_of_unitDyadicGaussianBounds
    (quadraticRingCenteredBridgeLaw q hq hq' : Measure C(unitInterval, ℝ)) hD.le
    (fun t x hx ↦ measureReal_abs_eval_quadraticRingCenteredBridge_gt_le hq hq' t hx)
    (fun m i x hx ↦ measureReal_dyadicEdge_quadraticRingCenteredBridge_gt_le hq hq' m i hx)
    m (mul_nonneg hT.le hx) (mul_nonneg hd.le hx) hSmall
  rw [show t * x + 4 * (d * x) = x by dsimp only [d]; ring,
    show -B * (t * x) ^ 2 = -b * x ^ 2 by rw [mul_pow]; linear_combination -(x^2) * hBD,
    show D * (2 : ℝ) ^ m * (d * x) ^ 2 = M * x ^ 2 by dsimp only [M]; ring] at h
  have hTail : Real.exp (-(M * x ^ 2)) ≤ Real.exp (-b * x ^ 2) :=
    Real.exp_le_exp.mpr (by nlinarith only [mul_le_mul_of_nonneg_right hM (sq_nonneg x)])
  refine (h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hTail (by positivity)))).trans_eq ?_
  exact (add_mul _ _ _).symm

end NHBandPoisson

