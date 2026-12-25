module

public import NHBandPoisson.CriticalRingClippedEnergyBridge
public import NHBandPoisson.ObservationTotalVariationLimit
public import NHBandPoisson.AdditionalExponentialTiltVariation

/-! The nonlinear Gibbs bridge at bounded length-to-width ratio is
unchanged by prefactor slopes of vanishing Gaussian variance cost. -/

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology ENNReal

namespace NHBandPoisson

set_option maxHeartbeats 4100000 in
theorem exists_tvDist_pinnedRingGibbsProbabilityLaw_energyOnlyClip_le {δ : ℝ}
    (hδ : 0 < δ) (hδ' : δ ≤ 1) :
    ∃ D > (0 : ℝ), ∀ {q W u L : ℝ}, 0 ≤ q → q ≤ 1 - δ → 0 < W → 0 < u →
      0 ≤ L → L < W / 2 → ∀ k : ℕ, 2 ≤ k + 1 →
      ∀ H : RingIncrements (k + 1) → ℝ, Measurable H →
      (∀ x y, H x - H y ≤ L * ∑ i, |x.val i - y.val i|) →
      ∀ hFin : (∫⁻ y, gibbsWeight q W H y ∂pinnedIncrementMeasure k) ≠ ∞,
      let r := gibbsIncrementRadius δ W L u
      let T := Real.sqrt W * r
      let E := 2 * ((k + 1 : ℕ) : ℝ) * Real.exp (-u)
      let J := Real.exp (4 * D * (((k + 1 : ℕ) : ℝ) / W))
      let K := Real.exp (4 * (24 / δ) ^ 2 * (((k + 1 : ℕ) : ℝ) * L ^ 2 / W))
      2 * r ≤ 1 → 4 * D * T ^ 3 / W ≤ 1 →
      tvDist (pinnedRingGibbsProbabilityLaw k q W H hFin : Measure (RingIncrements (k + 1)))
          ((quadraticRingGaussianIncrementLaw q W k : Measure (RingIncrements (k + 1))).tilted
            (ringClippedEnergyOnIncrements q W T)) ≤
        2 * (E + J * Real.sqrt E) + 4 * Real.sqrt J * Real.sqrt (K - 1) := by
  obtain ⟨D, hD, hMom⟩ := exists_integral_exp_centered_ringClippedEnergyOnIncrements_le_of_bulk hδ hδ'
  refine ⟨D, hD, ?_⟩
  intro q W u L hq hBulk hW hu hL hgap k hk H hH hLip hFin r T E J K hr hSmall
  let ℓ := k + 1
  have hq' : q ≤ 1 := hBulk.trans (sub_le_self 1 hδ.le)
  let P := (pinnedRingGibbsProbabilityLaw k q W H hFin : Measure (RingIncrements ℓ))
  let Q := (quadraticRingGaussianIncrementLaw q W k : Measure (RingIncrements ℓ))
  let F := ringClippedEnergyOnIncrements (ℓ := ℓ) q W T
  let H' (x : RingIncrements ℓ) := H x - H 0
  let G := H' ∘ ringIncrementClip r
  let R := Q.tilted F
  let S := Q.tilted (F + G)
  let A := incrementCube ℓ r
  have hr₀ : 0 < r := by
    have hv : 0 < Real.sqrt (28 * u / W) := Real.sqrt_pos.mpr (by positivity)
    unfold r gibbsIncrementRadius
    exact div_pos (mul_pos (by norm_num) (add_pos_of_nonneg_of_pos (by positivity) hv)) hδ
  have hT₀ : 0 < T := mul_pos (Real.sqrt_pos.mpr hW) hr₀
  have hTs : 2 * T ≤ Real.sqrt W := by
    have h := mul_le_mul_of_nonneg_left hr (Real.sqrt_nonneg W)
    unfold T
    nlinarith only [h]
  obtain ⟨M, hM⟩ := exists_abs_ringSmoothClippedEnergyLogRatio_le hq hq' hW hT₀ hTs ℓ
  have hFB (x : RingIncrements ℓ) : |F x| ≤ M := hM (WithLp.toLp 2 (fun i ↦ Real.sqrt W * x.val i))
  have hF := measurable_ringClippedEnergyOnIncrements ℓ q W T
  have hRI := integrable_exp_of_measurable_abs_le (μ := Q) hF hFB
  let : IsProbabilityMeasure R := isProbabilityMeasure_tilted hRI
  have hH' : Measurable H' := hH.sub_const _
  have hG : Measurable G := hH'.comp (continuous_ringIncrementClip r).measurable
  have hLip' (x y : RingIncrements ℓ) : H' x - H' y ≤ L * ∑ i, |x.val i - y.val i| := by
    unfold H'
    linarith only [hLip x y]
  let B := L * ((ℓ : ℝ) * (2 * r))
  have hGB (x : RingIncrements ℓ) : |G x| ≤ B := by
    let y := ringIncrementClip r x
    have hy (i : Fin ℓ) : |y.val i| ≤ 2 * r :=
      ringIncrementClip_mem_cube (Nat.succ_pos _) hr₀.le x i
    have h₁ := hLip y 0
    have h₂ := hLip 0 y
    simp only [Submodule.coe_zero, Pi.zero_apply, sub_zero, zero_sub, abs_neg] at h₁ h₂
    have hp : |H y - H 0| ≤ L * ∑ i, |y.val i| := abs_le.mpr ⟨by linarith only [h₂], h₁⟩
    have hs : (∑ i, |y.val i|) ≤ (ℓ : ℝ) * (2 * r) :=
      (Finset.sum_le_sum fun i _ ↦ hy i).trans_eq (by simp [nsmul_eq_mul])
    exact hp.trans (mul_le_mul_of_nonneg_left hs hL)
  have hSI : Integrable (fun x ↦ Real.exp ((F + G) x)) Q :=
    integrable_exp_of_measurable_abs_le (hF.add hG) (fun x ↦ (abs_add_le _ _).trans (add_le_add (hFB x) (hGB x)))
  let : IsProbabilityMeasure S := isProbabilityMeasure_tilted hSI
  have hA := measurableSet_incrementCube ℓ r
  have hV := (ringGibbsLogRatio_tilt_eq_density hq hδ hδ' hBulk hW hgap k hH hLip).1
  have hP : P = Q.tilted (ringGibbsLogRatio q W H) :=
    toMeasure_pinnedRingGibbsProbabilityLaw_eq_tilt hq hδ hδ' hBulk hW hgap k hH hLip hFin
  have hTV : tvDist P S ≤ 2 * (P.real Aᶜ + S.real Aᶜ) := by
    rw [hP]
    refine tvDist_tilts_le_of_eq_on Q hV hSI hA fun x hx ↦ ?_
    have ht : T / Real.sqrt W = r := by unfold T; field_simp [(Real.sqrt_pos.mpr hW).ne']
    have hx' : x ∈ incrementCube ℓ (T / Real.sqrt W) := by rw [ht]; exact hx
    have hFx := ringClippedEnergyOnIncrements_eq_of_mem_cube (q := q) hW hx'
    change _ = F x + (H (ringIncrementClip r x) - H 0)
    rw [ringIncrementClip_eq_self hx, show F x = _ from hFx]
    unfold ringGibbsLogRatio
    ring
  have hSmall' : 2 * (2 * L / W + Real.sqrt (28 * u / W)) ≤ 1 / 4 := by
    have hEq : δ * r = 1000 * (2 * L / W + Real.sqrt (28 * u / W)) := by
      unfold r gibbsIncrementRadius
      field_simp [hδ.ne']
    have h := mul_le_mul hδ' (show r ≤ 1 / 2 by linarith only [hr]) hr₀.le zero_le_one
    nlinarith only [hEq, h]
  have hPE : P.real Aᶜ ≤ E :=
    measureReal_pinnedRingGibbsProbabilityLaw_cube_compl_le hq hδ hδ' hBulk hW hL hgap hu.le hSmall'
      k hk hH hLip hFin
  have hQE : Q.real Aᶜ ≤ E :=
    (measureReal_quadraticRingGaussianIncrementLaw_cube_compl_le hq hδ hδ' hBulk hW hr₀.le k).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg
        (score_radius_gaussian_tail_exponent_le hδ hδ' hW hL hu.le))) (by positivity))
  have hM₂ : (∫ x, Real.exp (2 * (F x - ∫ y, F y ∂Q)) ∂Q) ≤ J := by
    have h := hMom hq hBulk k hW hT₀ hTs 2 (by convert hSmall using 1; ring)
    exact h.trans_eq (by unfold J; congr 1; ring)
  have hJ : 1 ≤ J := Real.one_le_exp (by positivity)
  have hRE : R.real Aᶜ ≤ J * Real.sqrt E := by
    exact (measureReal_tilted_le_sqrt_of_centered_exp_secondMoment Q hF hFB hM₂ hA.compl).trans
      (mul_le_mul (Real.sqrt_le_self_iff.mpr (Or.inr hJ)) (Real.sqrt_le_sqrt hQE)
        (Real.sqrt_nonneg _) (Real.exp_pos _).le)
  have hG₂ : (∫ x, Real.exp (2 * (G x - ∫ y, G y ∂Q)) ∂Q) ≤ K := by
    have h := centered_clippedRingLogPrefactor_exp_le hq hδ hδ' hBulk hW hL k H' hH' hLip' 2
      (r := r) ⟨B, hGB⟩
    exact h.trans_eq (by unfold K; congr 1; ring)
  have hSR : tvDist S R ≤ 2 * Real.sqrt J * Real.sqrt (K - 1) :=
    tvDist_tilted_add_le_of_centered_exp_secondMoments Q hF hG hFB hGB hM₂ hG₂
  have hSE : S.real Aᶜ ≤ J * Real.sqrt E + Real.sqrt J * Real.sqrt (K - 1) := by
    have hB := (le_abs_self _).trans (abs_probReal_sub_le_half_tvDist S R hA.compl)
    linarith only [hB, hRE, hSR]
  exact (tvDist_triangle P S R).trans (by linarith only [hTV, hPE, hSE, hSR])

set_option maxHeartbeats 3500000 in
theorem tendsto_pinnedRingGibbsInterpolatedPathLaw_of_boundedWidth_smallPrefactor
    (q : ℕ → ℝ) {q₀ δ : ℝ} (hq₀ : 0 ≤ q₀) (hq₀' : q₀ < 1) (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (hq : ∀ n, 0 ≤ q n) (hBulk : ∀ n, q n ≤ 1 - δ) (hQL : Tendsto q atTop (𝓝 q₀))
    (k : ℕ → ℕ) (hk : ∀ n, 2 ≤ k n + 1) (hK : Tendsto k atTop atTop)
    (W L : ℕ → ℝ) (hW : ∀ n, 0 < W n) (hWidth : Tendsto W atTop atTop) (hL : ∀ n, 0 ≤ L n)
    (H : ∀ n, RingIncrements (k n + 1) → ℝ) (hH : ∀ n, Measurable (H n))
    (hLip : ∀ n x y, H n x - H n y ≤ L n * ∑ i, |x.val i - y.val i|)
    (hFin : ∀ n, (∫⁻ y, gibbsWeight (q n) (W n) (H n) y ∂pinnedIncrementMeasure (k n)) ≠ ∞)
    {A : ℝ} (hScale : ∀ᶠ n in atTop, ((k n + 1 : ℕ) : ℝ) / W n ≤ A)
    (hSlope : Tendsto (fun n ↦ ((k n + 1 : ℕ) : ℝ) * L n ^ 2 / W n) atTop (𝓝 0)) :
    Tendsto (fun n ↦ (pinnedRingGibbsProbabilityLaw (k n) (q n) (W n) (H n) (hFin n)).map
        (ringIncrementPathReadout (k n + 1) (Real.sqrt (W n / ((k n + 1 : ℕ) : ℝ))))) atTop
      (𝓝 (quadraticRingBrownianBridgePathLaw q₀ hq₀ hq₀')) := by
  let ℓ (n : ℕ) := k n + 1
  let v (n : ℕ) := 2 * Real.log (W n)
  let u (n : ℕ) := max 1 (v n)
  let r₀ (n : ℕ) := gibbsIncrementRadius δ (W n) (L n) (v n)
  let r (n : ℕ) := min (gibbsIncrementRadius δ (W n) (L n) (u n)) (1 / 2)
  let T (n : ℕ) := Real.sqrt (W n) * r n
  let E (n : ℕ) := 2 * (ℓ n : ℝ) * Real.exp (-(v n))
  have hSlopeB : ∀ᶠ n in atTop, (ℓ n : ℝ) * L n ^ 2 / W n ≤ 1 :=
    (hSlope.eventually (Iio_mem_nhds zero_lt_one)).mono fun _ hn ↦ hn.le
  obtain ⟨_, _, hr₀Lim, hT₀Lim, hE, hgap⟩ := scoreCubeClippedRates_of_boundedWidth_varyingSlope
    hδ ℓ W L (fun _ ↦ Nat.succ_pos _) hW hL hWidth zero_le_one hScale hSlopeB
  have hu (n : ℕ) : 0 < u n := zero_lt_one.trans_le (le_max_left _ _)
  have hr (n : ℕ) : 0 < r n := by
    have hv : 0 < Real.sqrt (28 * u n / W n) :=
      Real.sqrt_pos.mpr (div_pos (mul_pos (by norm_num) (hu n)) (hW n))
    unfold r gibbsIncrementRadius
    apply lt_min _ (by norm_num)
    have hL' : 0 ≤ 2 * L n / W n := div_nonneg (by positivity [hL n]) (hW n).le
    exact div_pos (mul_pos (by norm_num) (add_pos_of_nonneg_of_pos hL' hv)) hδ
  have hT (n : ℕ) : 0 < T n := mul_pos (Real.sqrt_pos.mpr (hW n)) (hr n)
  have hTwo (n : ℕ) : 2 * r n ≤ 1 := by
    have h : r n ≤ 1 / 2 := min_le_right _ _
    linarith only [h]
  have hTs (n : ℕ) : 2 * T n ≤ Real.sqrt (W n) := by
    have h := mul_le_mul_of_nonneg_left (hTwo n) (Real.sqrt_nonneg (W n))
    unfold T
    nlinarith only [h]
  have huEq : u =ᶠ[atTop] v := by
    filter_upwards [hWidth.eventually_ge_atTop (Real.exp (1 / 2))] with n hn
    have h : (1 / 2 : ℝ) ≤ Real.log (W n) := (Real.le_log_iff_exp_le (hW n)).mpr hn
    exact max_eq_right (by unfold v; linarith only [h])
  have hrEq : r =ᶠ[atTop] r₀ := by
    filter_upwards [huEq, hr₀Lim.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with n hn h
    unfold r
    rw [hn]
    exact min_eq_left h.le
  have hrLim : Tendsto (fun n ↦ T n / Real.sqrt (W n)) atTop (𝓝 0) := by
    have he (n : ℕ) : T n / Real.sqrt (W n) = r n := by
      unfold T
      field_simp [(Real.sqrt_pos.mpr (hW n)).ne']
    simp_rw [he]
    exact hr₀Lim.congr' hrEq.symm
  have hTLim : Tendsto (fun n ↦ T n ^ 3 / W n) atTop (𝓝 0) := by
    refine hT₀Lim.congr' (hrEq.mono fun n hn ↦ ?_)
    change (Real.sqrt (W n) * r₀ n) ^ 3 / W n = (Real.sqrt (W n) * r n) ^ 3 / W n
    rw [hn]
  have hq' (n : ℕ) : q n ≤ 1 := (hBulk n).trans (sub_le_self 1 hδ.le)
  let P (n : ℕ) := pinnedRingGibbsProbabilityLaw (k n) (q n) (W n) (H n) (hFin n)
  let R (n : ℕ) := ringClippedEnergyTiltProbabilityLaw (k n) (hq n) (hq' n) (hW n) (hT n) (hTs n)
  let F (n : ℕ) := ringIncrementPathReadout (ℓ n) (Real.sqrt (W n / (ℓ n : ℝ)))
  have hF (n : ℕ) : Measurable (F n) := (continuous_ringIncrementPathReadout _ _).measurable
  have hR : Tendsto (fun n ↦ (R n).map (F n)) atTop (𝓝 (quadraticRingBrownianBridgePathLaw q₀ hq₀ hq₀')) :=
    tendsto_ringClippedEnergyTiltInterpolatedPathLaw_of_boundedWidth q hq₀ hq₀' hδ hδ' hq hBulk hQL
      k hK W T hW hT hTs hScale hrLim hTLim
  refine tendsto_probabilityMeasure_map_of_tvDist_tendsto_zero P R F hF ?_ hR
  obtain ⟨D, hD, hTV⟩ := exists_tvDist_pinnedRingGibbsProbabilityLaw_energyOnlyClip_le hδ hδ'
  let J := Real.exp (4 * D * A)
  let K (n : ℕ) := Real.exp (4 * (24 / δ) ^ 2 * ((ℓ n : ℝ) * L n ^ 2 / W n))
  have hKLim : Tendsto (fun n ↦ K n - 1) atTop (𝓝 0) := by
    have h₀ := hSlope.const_mul (4 * (24 / δ) ^ 2)
    rw [mul_zero] at h₀
    have h := ((Real.continuous_exp.tendsto 0).comp h₀).sub (tendsto_const_nhds (x := (1 : ℝ)))
    simpa only [K, Function.comp_apply, mul_zero, Real.exp_zero, sub_self] using h
  have hUpper : Tendsto (fun n ↦ 2 * (E n + J * Real.sqrt (E n)) +
      4 * Real.sqrt J * Real.sqrt (K n - 1)) atTop (𝓝 0) := by
    have h := (hE.add (((Real.continuous_sqrt.tendsto 0).comp hE).const_mul J)).const_mul (2 : ℝ)
    have h' := ((Real.continuous_sqrt.tendsto 0).comp hKLim).const_mul (4 * Real.sqrt J)
    simpa only [Function.comp_apply, Real.sqrt_zero, mul_zero, add_zero] using h.add h'
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ tvDist_nonneg) ?_ hUpper
  have hDsmall : ∀ᶠ n in atTop, 4 * D * T n ^ 3 / W n ≤ 1 := by
    have h := hTLim.const_mul (4 * D)
    rw [mul_zero] at h
    filter_upwards [h.eventually (Iio_mem_nhds zero_lt_one)] with n hn
    exact (le_of_lt (by rw [mul_div_assoc]; exact hn))
  filter_upwards [huEq, hrEq, hDsmall, hScale, hgap] with n huv hrr hDn hAn hGap
  have hv : 0 < v n := huv ▸ hu n
  have hTwoₙ : 2 * r₀ n ≤ 1 := hrr ▸ hTwo n
  have hTn : T n = Real.sqrt (W n) * r₀ n := by unfold T; rw [hrr]
  have h := hTV (hq n) (hBulk n) (hW n) hv (hL n) hGap (k n) (hk n)
    (H n) (hH n) (hLip n) (hFin n) hTwoₙ (hTn ▸ hDn)
  have hJ : Real.exp (4 * D * ((ℓ n : ℝ) / W n)) ≤ J :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hAn (by positivity))
  change tvDist (P n : Measure (RingIncrements (ℓ n))) ((quadraticRingGaussianIncrementLaw (q n) (W n) (k n) :
    Measure (RingIncrements (ℓ n))).tilted (ringClippedEnergyOnIncrements (q n) (W n) (T n))) ≤ _
  rw [hTn]
  refine h.trans (add_le_add
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_right hJ (Real.sqrt_nonneg _))) (by norm_num))
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hJ) (by norm_num)) (Real.sqrt_nonneg _)))

end NHBandPoisson
