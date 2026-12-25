module

public import NHBandPoisson.QuadraticRingIncrementCubeTail
public import NHBandPoisson.UnitDyadicGaussianNormTail

/-! Uniform Gaussian tails for the interpolated quadratic ring path. -/

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology NNReal

namespace NHBandPoisson

set_option maxHeartbeats 6000000 in
theorem hasSubgaussianMGF_quadraticRingInterpolatedPath_eval_sub
    {q δ W : ℝ} (hq : 0 ≤ q) (hδ : 0 < δ) (hδ' : δ ≤ 1) (hBulk : q ≤ 1-δ) (hW : 0 < W)
    {ℓ : ℕ} (hℓ : 0 < ℓ) (s t : unitInterval) {v : ℝ≥0}
    (hv : dist s t/(2*δ/9) ≤ (v:ℝ)) :
    HasSubgaussianMGF (fun f : C(unitInterval, ℝ) ↦ f s-f t) v
      (quadraticRingInterpolatedPathLaw q W ℓ : Measure _) := by
  let P := (quadraticRingInterpolatedPathLaw q W ℓ : Measure C(unitInterval, ℝ))
  let μ := quadraticRingReferenceGaussian q W ℓ
  let T := quadraticRingInterpolatedPath ℓ (Real.sqrt (W/(ℓ:ℝ)))
  let D : C(unitInterval, ℝ) →L[ℝ] ℝ := ContinuousMap.evalCLM ℝ s - ContinuousMap.evalCLM ℝ t
  let a := 2*δ/9
  have ha : 0 < a := by dsimp [a]; positivity
  let _ : IsGaussian μ := by unfold μ quadraticRingReferenceGaussian; infer_instance
  let _ : IsGaussian P := by change IsGaussian (μ.map T); infer_instance
  have hD : HasGaussianLaw (fun f ↦ D f) P := (IsGaussian.hasGaussianLaw_id (μ := P)).map_fun D
  have hMean : (∫ f, D f ∂P) = 0 := by
    change (∫ f, D f ∂μ.map T) = _
    rw [integral_map T.continuous.measurable.aemeasurable D.continuous.aestronglyMeasurable]
    change (∫ x, D.comp T (id x) ∂μ) = _
    rw [(D.comp T).integral_comp_comm IsGaussian.integrable_id]
    simp only [id_eq]
    rw [show (∫ x, x ∂μ) = 0 from integral_id_multivariateGaussian,map_zero]
  have h4 := (fourth_increment_quadraticRingInterpolatedPathLaw hq hδ hδ' hBulk hW hℓ s t).2
  change (∫ f, dist (f s) (f t)^4 ∂P) ≤ 3/a^2*dist s t^2 at h4
  have he (f : C(unitInterval, ℝ)) : dist (f s) (f t)^4 = (D f)^4 := by
    change dist (f s) (f t)^4 = (f s-f t)^4
    rw [Real.dist_eq,show (4:ℕ) = 2*2 from rfl,pow_mul,pow_mul,sq_abs]
  simp_rw [he] at h4
  rw [integral_four_of_hasGaussianLaw_mean_zero hD hMean] at h4
  have hV : variance (fun f ↦ D f) P ≤ dist s t/a := by
    apply (sq_le_sq₀ (variance_nonneg _ _) (div_nonneg dist_nonneg ha.le)).mp
    rw [div_pow]
    rw [show 3/a^2*dist s t^2 = 3*(dist s t^2/a^2) by ring] at h4
    linarith only [h4]
  exact hasSubgaussianMGF_of_centered_hasGaussianLaw_le hD hMean (hV.trans hv)

theorem ae_quadraticRingInterpolatedPathLaw_at_zero (q W : ℝ) (ℓ : ℕ) :
    ∀ᵐ f ∂(quadraticRingInterpolatedPathLaw q W ℓ : Measure C(unitInterval, ℝ)), f 0 = 0 := by
  let T := quadraticRingInterpolatedPath ℓ (Real.sqrt (W/(ℓ:ℝ)))
  let μ := quadraticRingReferenceGaussian q W ℓ
  have hF : MeasurableSet {f : C(unitInterval, ℝ) | f 0 = 0} :=
    measurableSet_eq_fun (ContinuousMap.measurable_eval _) measurable_const
  change ∀ᵐ f ∂μ.map T, f ∈ {f : C(unitInterval, ℝ) | f 0 = 0}
  exact (ae_map_iff T.continuous.measurable.aemeasurable hF).mpr
    (ae_of_all _ (quadraticRingInterpolatedPath_zero _))

theorem measureReal_abs_eval_quadraticRingInterpolatedPath_gt_le
    {q δ W : ℝ} (hq : 0 ≤ q) (hδ : 0 < δ) (hδ' : δ ≤ 1) (hBulk : q ≤ 1-δ) (hW : 0 < W)
    {ℓ : ℕ} (hℓ : 0 < ℓ) (t : unitInterval) {x : ℝ} (hx : 0 ≤ x) :
    (quadraticRingInterpolatedPathLaw q W ℓ : Measure C(unitInterval, ℝ)).real
      {f | x < |f t|} ≤ 2*Real.exp (-(δ/9)*x^2) := by
  let a := 2*δ/9
  have ha : 0 < a := by dsimp [a]; positivity
  have hDist : dist t (0:unitInterval) ≤ 1 := by
    rw [Subtype.dist_eq,show ((0:unitInterval):ℝ) = 0 from rfl,Real.dist_eq,sub_zero,
      abs_of_nonneg t.property.1]
    exact t.property.2
  have hv : dist t (0:unitInterval)/a ≤ (((1/a).toNNReal:ℝ≥0):ℝ) := by
    rw [Real.coe_toNNReal _ (by positivity)]
    exact div_le_div_of_nonneg_right hDist ha.le
  have h := measureReal_abs_gt_le_of_subgaussian
    (hasSubgaussianMGF_quadraticRingInterpolatedPath_eval_sub hq hδ hδ' hBulk hW hℓ t 0 hv) hx
  rw [Real.coe_toNNReal _ (by positivity)] at h
  have he : -x^2/(2*(1/a)) = -(δ/9)*x^2 := by dsimp [a]; field_simp [hδ.ne']
  rw [he] at h
  refine le_trans (le_of_eq ?_) h
  apply measureReal_congr
  filter_upwards [ae_quadraticRingInterpolatedPathLaw_at_zero q W ℓ] with f hf
  rw [hf,sub_zero]

theorem measureReal_dyadicEdge_quadraticRingInterpolatedPath_gt_le
    {q δ W : ℝ} (hq : 0 ≤ q) (hδ : 0 < δ) (hδ' : δ ≤ 1) (hBulk : q ≤ 1-δ) (hW : 0 < W)
    {ℓ : ℕ} (hℓ : 0 < ℓ) (m : ℕ) (i : Fin (2^m)) {x : ℝ} (hx : 0 ≤ x) :
    (quadraticRingInterpolatedPathLaw q W ℓ : Measure C(unitInterval, ℝ)).real
      {f | x < dist (f (unitDyadicGrid m i.castSucc)) (f (unitDyadicGrid m i.succ))} ≤
        2*Real.exp (-(2*δ/9)*(2:ℝ)^m*x^2/2) := by
  let a := 2*δ/9
  let s := unitDyadicGrid m i.castSucc
  let t := unitDyadicGrid m i.succ
  have ha : 0 < a := by dsimp [a]; positivity
  have hv : dist s t/a ≤ (((dist s t/a).toNNReal:ℝ≥0):ℝ) := by
    rw [Real.coe_toNNReal _ (div_nonneg dist_nonneg ha.le)]
  have h := measureReal_abs_gt_le_of_subgaussian
    (hasSubgaussianMGF_quadraticRingInterpolatedPath_eval_sub hq hδ hδ' hBulk hW hℓ s t hv) hx
  have hd : dist s t = ((2:ℝ)^m)⁻¹ := (dist_comm _ _).trans (dist_unitDyadicGrid_adjacent m i)
  rw [Real.coe_toNNReal _ (div_nonneg dist_nonneg ha.le),hd] at h
  have he : -x^2/(2*(((2:ℝ)^m)⁻¹/a)) = -a*(2:ℝ)^m*x^2/2 := by
    field_simp [ha.ne',pow_ne_zero m (by norm_num : (2:ℝ) ≠ 0)]
  simpa only [Real.dist_eq,he] using h

theorem eventually_measureReal_quadraticRingInterpolatedPath_norm_gt_le_exp
    {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1) :
    ∀ᶠ x : ℝ in atTop, ∀ {q W : ℝ}, 0 ≤ q → q ≤ 1-δ → 0 < W →
      ∀ {ℓ : ℕ}, 0 < ℓ →
        (quadraticRingInterpolatedPathLaw q W ℓ : Measure C(unitInterval, ℝ)).real
          {f | x < ‖f‖} ≤ 12*Real.exp (-(δ/288)*x^2) := by
  let D := 2*δ/9
  have hD : 0 < D := by dsimp [D]; positivity
  have hDecay : Tendsto (fun x : ℝ ↦ Real.exp (-(D*(x/8)^2)/8)) atTop (𝓝 0) := by
    have h := Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
      ((tendsto_pow_atTop (show (2:ℕ) ≠ 0 by decide)).const_mul_atTop
        (div_pos hD (by norm_num : (0:ℝ) < 512))))
    refine h.congr fun x ↦ ?_
    change Real.exp (-(D/512*x^2)) = _
    congr 1
    ring
  filter_upwards [eventually_ge_atTop (0:ℝ),
    hDecay.eventually (Iio_mem_nhds (by norm_num : (0:ℝ) < 1/4))] with x hx hSmall
  intro q W hq hBulk hW ℓ hℓ
  have he : Real.exp (-(D*(2:ℝ)^0*(x/8)^2)/8) ≤ 1/4 := by simpa only [pow_zero,mul_one] using hSmall.le
  have h := measureReal_norm_gt_le_of_unitDyadicGaussianBounds
    (quadraticRingInterpolatedPathLaw q W ℓ : Measure C(unitInterval, ℝ)) hD.le
    (fun t _ hr ↦ measureReal_abs_eval_quadraticRingInterpolatedPath_gt_le hq hδ hδ' hBulk hW hℓ t hr)
    (fun m i _ hr ↦ measureReal_dyadicEdge_quadraticRingInterpolatedPath_gt_le hq hδ hδ' hBulk hW hℓ m i hr)
    0 (a := x/2) (C := x/8) (by positivity) (by positivity) he
  rw [show x/2+4*(x/8) = x by ring] at h
  norm_num only [pow_zero,Nat.zero_add,mul_one] at h
  have h₁ : Real.exp (-(δ/9)*(x/2)^2) ≤ Real.exp (-(δ/288)*x^2) := by
    apply Real.exp_le_exp.mpr
    nlinarith [mul_nonneg hδ.le (sq_nonneg x)]
  have h₂ : -(D*(x/8)^2) = -(δ/288)*x^2 := by dsimp [D]; ring
  rw [h₂] at h
  exact h.trans (by nlinarith [h₁])

end NHBandPoisson
