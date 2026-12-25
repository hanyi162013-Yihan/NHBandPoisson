module

public import NHBandPoisson.PinnedRingGibbsLogSquaredWidthLimit
public import NHBandPoisson.RingSmoothClippedEnergyConcentration
public import NHBandPoisson.GibbsScoreCubeSublinearVaryingSlopeRates
public import NHBandPoisson.CenteredExponentialSparseComparison
public import NHBandPoisson.CenteredExponentialWeight

/-! The Gaussian ring comparison holds at all sublinear lengths. -/

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology BigOperators ENNReal

namespace NHBandPoisson

private theorem eventually_one_le_centered_ring_exp
    (k : ℕ → ℕ) (μ : (n : ℕ) → Measure (RingIncrements (k n + 1)))
    [∀ n, IsProbabilityMeasure (μ n)]
    (F : (n : ℕ) → RingIncrements (k n + 1) → ℝ)
    (hF : ∀ n, Measurable (F n)) (hB : ∀ᶠ n in atTop, ∃ B, ∀ x, |F n x| ≤ B) (t : ℝ) :
    ∀ᶠ n in atTop, 1 ≤ ∫ x, Real.exp (t * (F n x - ∫ y, F n y ∂μ n)) ∂μ n := by
  filter_upwards [hB] with n hn
  obtain ⟨B, hB⟩ := hn
  have h := one_le_integral_exp_centered_of_bounded (μ n) ((hF n).const_mul t)
    (fun x ↦ show |t * F n x| ≤ |t| * B by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hB x) (abs_nonneg _))
  simp only [integral_const_mul] at h
  simpa only [mul_sub] using h

theorem centered_clippedRingLogPrefactor_exp_le
    {q δ W L r : ℝ} (hq : 0 ≤ q) (hδ : 0 < δ) (hδ' : δ ≤ 1) (hBulk : q ≤ 1 - δ)
    (hW : 0 < W) (hL : 0 ≤ L) (k : ℕ) (H : RingIncrements (k + 1) → ℝ)
    (hH : Measurable H) (hLip : ∀ x y, H x - H y ≤ L * ∑ i, |x.val i - y.val i|)
    (t : ℝ) (hBound : ∃ B : ℝ, ∀ x, |H (ringIncrementClip r x)| ≤ B) :
    let Q := (quadraticRingGaussianIncrementLaw q W k : Measure (RingIncrements (k + 1)))
    let G := H ∘ ringIncrementClip r
    (∫ x, Real.exp (t * (G x - ∫ y, G y ∂Q)) ∂Q) ≤
      Real.exp (t ^ 2 * (24 * L / δ) ^ 2 * ((k + 1 : ℕ) : ℝ) / W) := by
  intro Q G
  obtain ⟨B, hB⟩ := hBound
  let ℓ := k + 1
  let a := (24 * L) / (δ * Real.sqrt W)
  have ha : 0 ≤ a := by unfold a; positivity
  obtain ⟨T, hT, hQT, hTLip⟩ := exists_quadraticRingGaussianIncrementLaw_iid_map hq hδ hδ' hBulk hW k
  let ν := Measure.pi (fun _ : Fin ℓ ↦ gaussianReal 0 1)
  have hG : Measurable G := hH.comp (continuous_ringIncrementClip r).measurable
  have hV (x y : RingIncrements ℓ) : |G x - G y| ≤ (2 * L) * ∑ i, |x.val i - y.val i| := by
    let x' := ringIncrementClip r x
    let y' := ringIncrementClip r y
    have hp := hLip x' y'
    have hn := hLip y' x'
    simp_rw [abs_sub_comm (y'.val _)] at hn
    have h := abs_le.mpr ⟨by linarith only [hn], hp⟩
    exact h.trans ((mul_le_mul_of_nonneg_left (sum_abs_ringIncrementClip_sub_le (Nat.zero_lt_succ k) r x y) hL).trans_eq (by ring))
  have hGL : ∀ x y : Fin ℓ → ℝ, |G (T x) - G (T y)| ≤ a * ∑ i, |x i - y i| := by
    intro x y
    have h := mul_le_mul_of_nonneg_left (hTLip x y) (show 0 ≤ 2 * L by positivity)
    exact (hV _ _).trans (h.trans_eq (by unfold a; ring))
  have hQ : Q = ν.map T := hQT
  let m := ∫ y, G (T y) ∂ν
  have hM : (∫ y, G y ∂Q) = m := by rw [hQ, integral_map hT.aemeasurable hG.aestronglyMeasurable]
  have hGM : Measurable (fun x ↦ Real.exp (t * (G x - m))) := ((hG.sub_const _).const_mul _).exp
  rw [hM, hQ, integral_map hT.aemeasurable hGM.aestronglyMeasurable]
  have h := integral_exp_centered_gaussian_product_lipschitz_le ℓ (t := t) ha
    (hG.comp hT) (fun x ↦ hB (T x)) hGL
  refine h.trans_eq ?_
  congr 1
  unfold a ℓ
  simp only [div_pow, mul_pow, Real.sq_sqrt hW.le]
  field_simp [hδ.ne', hW.ne']

set_option maxHeartbeats 5500000 in
theorem tendsto_tvDist_pinnedRingGibbsProbabilityLaw_of_sublinearWidth_varyingEnergyAndSlope
    (q : ℕ → ℝ) (hq : ∀ n, 0 ≤ q n) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (hBulk : ∀ᶠ n in atTop, q n ≤ 1 - δ)
    (k : ℕ → ℕ) (hk : ∀ n, 2 ≤ k n + 1)
    (W L : ℕ → ℝ) (hW : ∀ n, 0 < W n) (hL : ∀ n, 0 ≤ L n) (hWidth : Tendsto W atTop atTop)
    (H : ∀ n, RingIncrements (k n + 1) → ℝ) (hH : ∀ n, Measurable (H n))
    (hLip : ∀ n y z, H n y - H n z ≤ L n * ∑ i, |y.val i - z.val i|)
    (hFin : ∀ n, (∫⁻ y, gibbsWeight (q n) (W n) (H n) y ∂pinnedIncrementMeasure (k n)) ≠ ∞)
    (hScale : Tendsto (fun n ↦ ((k n + 1 : ℕ) : ℝ) / W n) atTop (𝓝 0))
    (hSlope : Tendsto (fun n ↦ ((k n + 1 : ℕ) : ℝ) * L n ^ 2 / W n) atTop (𝓝 0)) :
    Tendsto (fun n ↦ tvDist
      (pinnedRingGibbsProbabilityLaw (k n) (q n) (W n) (H n) (hFin n) : Measure (RingIncrements (k n + 1)))
      (quadraticRingGaussianIncrementLaw (q n) (W n) (k n) : Measure (RingIncrements (k n + 1)))) atTop (𝓝 0) := by
  let ℓ (n : ℕ) := k n + 1
  let u (n : ℕ) := 2 * Real.log (W n)
  let r (n : ℕ) := gibbsIncrementRadius δ (W n) (L n) (u n)
  let T (n : ℕ) := Real.sqrt (W n) * r n
  let e (n : ℕ) := 2 * (ℓ n : ℝ) * Real.exp (-(u n))
  let P (n : ℕ) := (pinnedRingGibbsProbabilityLaw (k n) (q n) (W n) (H n) (hFin n) : Measure (RingIncrements (ℓ n)))
  let Q (n : ℕ) := (quadraticRingGaussianIncrementLaw (q n) (W n) (k n) : Measure (RingIncrements (ℓ n)))
  let F (n : ℕ) := ringClippedEnergyOnIncrements (ℓ := ℓ n) (q n) (W n) (T n)
  let H' (n : ℕ) (x : RingIncrements (ℓ n)) := H n x - H n 0
  let G (n : ℕ) := (H' n) ∘ ringIncrementClip (r n)
  let V (n : ℕ) (x : RingIncrements (ℓ n)) := F n x + G n x
  let : ∀ n, IsProbabilityMeasure (P n) := fun n ↦ by unfold P; infer_instance
  let : ∀ n, IsProbabilityMeasure (Q n) := fun n ↦ by unfold Q; infer_instance
  obtain ⟨hu, hr, hR, hT, he, hgap⟩ := scoreCubeClippedRates_of_sublinearWidth_varyingSlope hδ
    ℓ W L (fun _ ↦ by unfold ℓ; omega) hW hL hWidth hScale hSlope
  have hT₀ : ∀ᶠ n in atTop, 0 < T n := hr.mono fun n h ↦ mul_pos (Real.sqrt_pos.mpr (hW n)) h
  have hRn : ∀ᶠ n in atTop, r n ≤ 1 / 2 :=
    (hR.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).mono fun _ h ↦ h.le
  have hTs : ∀ᶠ n in atTop, 2 * T n ≤ Real.sqrt (W n) := by
    filter_upwards [hRn] with n hn
    have h := mul_le_mul_of_nonneg_left hn (show 0 ≤ 2 * Real.sqrt (W n) by positivity)
    unfold T
    linarith only [h]
  have hFM (n : ℕ) : Measurable (F n) := measurable_ringClippedEnergyOnIncrements _ _ _ _
  have hH'M (n : ℕ) : Measurable (H' n) := (hH n).sub_const _
  have hH'L (n : ℕ) (x y : RingIncrements (ℓ n)) :
      H' n x - H' n y ≤ (L n) * ∑ i, |x.val i - y.val i| := by
    change (H n x - H n 0) - (H n y - H n 0) ≤ _
    linarith only [hLip n x y]
  have hGM (n : ℕ) : Measurable (G n) := (hH'M n).comp (continuous_ringIncrementClip _).measurable
  have hVM (n : ℕ) : Measurable (V n) := (hFM n).add (hGM n)
  have hFB : ∀ᶠ n in atTop, ∃ B, ∀ x, |F n x| ≤ B := by
    filter_upwards [hTs, hT₀, hBulk] with n hn hT hqB
    obtain ⟨B, hB⟩ := exists_abs_ringSmoothClippedEnergyLogRatio_le (hq n)
      (by linarith only [hδ, hqB]) (hW n) hT hn (ℓ n)
    exact ⟨B, fun x ↦ hB (WithLp.toLp 2 (fun i ↦ Real.sqrt (W n) * x.val i))⟩
  have hGB : ∀ᶠ n in atTop, ∃ B, ∀ x, |G n x| ≤ B := by
    filter_upwards [hr] with n hR
    refine ⟨(L n) * ((ℓ n : ℝ) * (2 * r n)), fun x ↦ ?_⟩
    let y := ringIncrementClip (r n) x
    have hY (i : Fin (ℓ n)) : |y.val i| ≤ 2 * r n :=
      ringIncrementClip_mem_cube (Nat.zero_lt_succ _) hR.le x i
    have hp := hLip n y 0
    have hn := hLip n 0 y
    simp only [Submodule.coe_zero, Pi.zero_apply, sub_zero, zero_sub, abs_neg] at hp hn
    have h : |H n y - H n 0| ≤ (L n) * ∑ i, |y.val i| := abs_le.mpr ⟨by linarith only [hn], hp⟩
    have hs : (∑ i, |y.val i|) ≤ (ℓ n : ℝ) * (2 * r n) :=
      (Finset.sum_le_sum fun i _ ↦ hY i).trans_eq (by simp [nsmul_eq_mul])
    exact h.trans (mul_le_mul_of_nonneg_left hs (hL n))
  obtain ⟨C, hC, hExp⟩ := exists_integral_exp_centered_ringClippedEnergyOnIncrements_le_of_bulk hδ hδ'
  have hFExp (t : ℝ) : Tendsto (fun n ↦ ∫ x, Real.exp (t * (F n x - ∫ y, F n y ∂Q n)) ∂Q n)
      atTop (𝓝 1) := by
    have hRate := hScale.const_mul (C * t ^ 2)
    simp only [mul_zero] at hRate
    have hLim := (Real.continuous_exp.tendsto 0).comp hRate
    rw [Real.exp_zero] at hLim
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hLim
      (eventually_one_le_centered_ring_exp k Q F hFM hFB t) ?_
    have hSmall := hT.const_mul (C * t ^ 2)
    simp only [mul_zero] at hSmall
    filter_upwards [hTs, hT₀, hBulk, hSmall.eventually (Iio_mem_nhds zero_lt_one)] with n hN hT hqB hN'
    exact hExp (hq n) hqB (k n) (hW n) hT hN t (by
      change (C * t ^ 2) * (T n ^ 3 / W n) < 1 at hN'
      simpa only [mul_div_assoc] using hN'.le)
  have hGExp (t : ℝ) : Tendsto (fun n ↦ ∫ x, Real.exp (t * (G n x - ∫ y, G n y ∂Q n)) ∂Q n)
      atTop (𝓝 1) := by
    have hRate := hSlope.const_mul (t ^ 2 * (24 / δ) ^ 2)
    simp only [mul_zero] at hRate
    have hLim := (Real.continuous_exp.tendsto 0).comp hRate
    rw [Real.exp_zero] at hLim
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hLim
      (eventually_one_le_centered_ring_exp k Q G hGM hGB t) ?_
    filter_upwards [hGB, hBulk] with n hGBn hqB
    have h := centered_clippedRingLogPrefactor_exp_le (hq n) hδ hδ' hqB
      (hW n) (hL n) (k n) (H' n) (hH'M n) (hH'L n) t hGBn
    refine h.trans_eq ?_
    congr 1
    ring
  let J (n : ℕ) := ∫ x, Real.exp (2 * (V n x - ∫ y, V n y ∂Q n)) ∂Q n
  have hJV : Tendsto J atTop (𝓝 1) :=
    tendsto_integral_exp_centered_add Q F G hFM hGM (hFB.and hGB) hFExp hGExp 2
  have hVB : ∀ᶠ n in atTop, ∃ B, ∀ x, |V n x| ≤ B := by
    filter_upwards [hFB, hGB] with n h h'
    obtain ⟨B, hB⟩ := h
    obtain ⟨C, hC⟩ := h'
    exact ⟨B + C, fun x ↦ (abs_add_le _ _).trans (add_le_add (hB x) (hC x))⟩
  have hJ₁ : ∀ᶠ n in atTop, 1 ≤ J n := eventually_one_le_centered_ring_exp k Q V hVM hVB 2
  have hD := hJV.sub_const 1
  rw [sub_self] at hD
  have hL' := (Real.continuous_sqrt.tendsto 0).comp hD
  rw [Real.sqrt_zero] at hL'
  change Tendsto (fun n ↦ Real.sqrt (J n - 1)) atTop (𝓝 0) at hL'
  have hK := (he.const_mul (4 : ℝ)).add (hL'.const_mul (2 : ℝ))
  rw [mul_zero, mul_zero, add_zero] at hK
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ tvDist_nonneg) ?_ hK
  filter_upwards [hVB, hJ₁, hRn, hu, hr, hgap, hBulk] with n hV hJ hR huₙ hrₙ hGap hqB
  let Q' := (Q n).tilted (V n)
  let A := incrementCube (ℓ n) (r n)
  have hA : MeasurableSet A := measurableSet_incrementCube _ _
  have hI : Integrable (fun x ↦ Real.exp (V n x)) (Q n) :=
    integrable_exp_of_measurable_abs_le (hVM n) hV.choose_spec
  let : IsProbabilityMeasure Q' := isProbabilityMeasure_tilted hI
  have hMoment : tvDist Q' (Q n) ≤ Real.sqrt (J n - 1) := by
    have hJpos := zero_lt_one.trans_le hJ
    exact (tvDist_tilted_le_sqrt_centered_exp_secondMoment (Q n) (hVM n) hV.choose_spec
      (a := Real.log (J n)) (by change J n ≤ _; rw [Real.exp_log hJpos])).trans_eq
        (by rw [Real.exp_log hJpos])
  have hU : Integrable (fun x ↦ Real.exp (ringGibbsLogRatio (q n) (W n) (H n) x)) (Q n) :=
    (ringGibbsLogRatio_tilt_eq_density (hq n) hδ hδ' hqB (hW n) hGap (k n) (hH n) (hLip n)).1
  have hP' := toMeasure_pinnedRingGibbsProbabilityLaw_eq_tilt (hq n) hδ hδ' hqB
    (hW n) hGap (k n) (hH n) (hLip n) (hFin n)
  have hPR : tvDist (P n) Q' ≤ 2 * ((P n).real Aᶜ + Q'.real Aᶜ) := by
    change P n = _ at hP'
    rw [hP']
    refine tvDist_tilts_le_of_eq_on (Q n) hU hI hA fun x hx ↦ ?_
    have hTr : T n / Real.sqrt (W n) = r n := by
      unfold T
      field_simp [(Real.sqrt_pos.mpr (hW n)).ne']
    have hx' : x ∈ incrementCube (ℓ n) (T n / Real.sqrt (W n)) := hTr.symm ▸ hx
    have hF := ringClippedEnergyOnIncrements_eq_of_mem_cube (q := (q n)) (hW n) hx'
    change _ = F n x + (H n (ringIncrementClip (r n) x) - H n 0)
    rw [ringIncrementClip_eq_self hx, show F n x = _ from hF]
    unfold ringGibbsLogRatio
    ring
  have hSmall : 2 * (2 * (L n) / W n + Real.sqrt (28 * u n / W n)) ≤ 1 / 4 := by
    have hEq : δ * r n = 1000 * (2 * (L n) / W n + Real.sqrt (28 * u n / W n)) := by
      unfold r gibbsIncrementRadius
      field_simp [hδ.ne']
    have h := mul_le_mul hδ' hR hrₙ.le zero_le_one
    nlinarith only [hEq, h]
  have hPTail : (P n).real Aᶜ ≤ e n :=
    measureReal_pinnedRingGibbsProbabilityLaw_cube_compl_le (hq n) hδ hδ' hqB (hW n) (hL n) hGap
      huₙ.le hSmall (k n) (hk n) (hH n) (hLip n) (hFin n)
  have hQTail : (Q n).real Aᶜ ≤ e n := by
    have h := measureReal_quadraticRingGaussianIncrementLaw_cube_compl_le
      (hq n) hδ hδ' hqB (hW n) hrₙ.le (k n)
    have hexp := Real.exp_le_exp.mpr (neg_le_neg
      (score_radius_gaussian_tail_exponent_le hδ hδ' (hW n) (hL n) huₙ.le))
    exact h.trans (mul_le_mul_of_nonneg_left hexp (by positivity))
  have hRTail : Q'.real Aᶜ - (Q n).real Aᶜ ≤ tvDist Q' (Q n) / 2 :=
    (le_abs_self _).trans (abs_probReal_sub_le_half_tvDist Q' (Q n) hA.compl)
  change tvDist (P n) (Q n) ≤ 4 * e n + 2 * Real.sqrt (J n - 1)
  exact (tvDist_triangle (P n) Q' (Q n)).trans (by linarith only [hPR, hPTail, hQTail, hRTail, hMoment])

theorem tendsto_tvDist_pinnedRingGibbsProbabilityLaw_zero_of_sublinearWidth
    {q δ L : ℝ} (hq : 0 ≤ q) (hδ : 0 < δ) (hδ' : δ ≤ 1) (hBulk : q ≤ 1 - δ) (hL : 0 ≤ L)
    (k : ℕ → ℕ) (hk : ∀ n, 2 ≤ k n + 1)
    (W : ℕ → ℝ) (hW : ∀ n, Real.exp 1 ≤ W n) (hWidth : Tendsto W atTop atTop)
    (_hgap : ∀ n, L < W n / 2)
    (H : ∀ n, RingIncrements (k n + 1) → ℝ) (hH : ∀ n, Measurable (H n))
    (hLip : ∀ n y z, H n y - H n z ≤ L * ∑ i, |y.val i - z.val i|)
    (hFin : ∀ n, (∫⁻ y, gibbsWeight q (W n) (H n) y ∂pinnedIncrementMeasure (k n)) ≠ ∞)
    (hScale : Tendsto (fun n ↦ ((k n + 1 : ℕ) : ℝ) / W n) atTop (𝓝 0)) :
    Tendsto (fun n ↦ tvDist
      (pinnedRingGibbsProbabilityLaw (k n) q (W n) (H n) (hFin n) : Measure (RingIncrements (k n + 1)))
      (quadraticRingGaussianIncrementLaw q (W n) (k n) : Measure (RingIncrements (k n + 1)))) atTop (𝓝 0) := by
  have hSlope : Tendsto (fun n ↦ ((k n + 1 : ℕ) : ℝ) * L ^ 2 / W n) atTop (𝓝 0) := by
    have h := hScale.const_mul (L ^ 2)
    rw [mul_zero] at h
    exact h.congr (fun _ ↦ by ring)
  exact tendsto_tvDist_pinnedRingGibbsProbabilityLaw_of_sublinearWidth_varyingEnergyAndSlope
    (fun _ ↦ q) (fun _ ↦ hq) hδ hδ' (Eventually.of_forall fun _ ↦ hBulk) k hk W (fun _ ↦ L)
    (fun n ↦ (Real.exp_pos 1).trans_le (hW n)) (fun _ ↦ hL) hWidth H hH hLip hFin hScale hSlope

end NHBandPoisson
