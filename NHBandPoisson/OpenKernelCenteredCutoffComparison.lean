module

public import NHBandPoisson.OpenKernelNearTwoFifthsTwoThirdsMediumTail
public import NHBandPoisson.OpenKernelNearTwoFifthsThreeFifthsWidth

/-! The Gaussian comparison at a central cutoff uses only the
concentration variance and the weighted exterior estimate at that cutoff. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators Matrix Topology

namespace NHBandPoisson

theorem tendsto_openKernelNearTwoFifths_centered_weighted_difference_of_centered_exp_cutoff
    (m w : ℕ → ℕ) (hw : Tendsto w atTop atTop) (z : ℕ → ℂ)
    (T : ℕ → ℝ) (hT : ∀ n, 1 ≤ T n)
    (hTs : ∀ n, T n ≤ Real.sqrt ((w n + 2 : ℕ) : ℝ))
    (hMW : Tendsto (fun n ↦ ((m n + 1 : ℕ) : ℝ) / ((w n + 2 : ℕ) : ℝ)) atTop (𝓝 0))
    (hFast : Tendsto (fun n ↦ ((w n + 2 : ℕ) : ℝ) * Real.exp (-((1 / 15) * T n ^ 2))) atTop (𝓝 0))
    {B : ℝ} (hB : 0 ≤ B)
    (hRadius : ∀ᶠ n in atTop, Real.sqrt ((w n + 2 : ℕ) : ℝ) * |‖z n‖ ^ 2 - 2 / 5| ≤ B)
    (A : ℕ → ℝ) (hA : Tendsto A atTop (𝓝 0))
    (hExp : ∀ᶠ n in atTop,
      let S := openKernelClippedHomogeneousLogRatio (n := m n) (w n) (z n) (T n)
      let d := openKernelClippedLogRatioCenter (m n) (w n) (z n) (T n)
      let μ := (openPathFlatQuadraticIncrementLaw (2 / 5) 1 (m n)).map (fun x ↦ x.ofLp)
      (∫ x, Real.exp (2 * (S x - d)) ∂μ) ≤ Real.exp (A n))
    (χ : (n : ℕ) → (Fin (m n + 1) → ℝ) → ℝ)
    (hχ : ∀ n, Measurable (χ n)) (hχ₀ : ∀ n x, 0 ≤ χ n x) {J : ℝ}
    (hWeight : ∀ᶠ n in atTop,
      let v := openKernelBoundaryTiltVector (m n) ((w n + 2 : ℕ) : ℝ) (‖z n‖ ^ 2)
      let μ := (openPathFlatQuadraticIncrementLaw (2 / 5) 1 (m n)).map (fun x ↦ x.ofLp)
      let ψ (x : Fin (m n + 1) → ℝ) := Real.exp (v ⬝ᵥ x) * χ n x
      Integrable (fun x ↦ ψ x ^ 2) μ ∧ (∫ x, ψ x ^ 2 ∂μ) ≤ J)
    (hActual :
      let F (n : ℕ) (x : Fin (m n + 1) → ℝ) :=
        Real.exp (-openKernelClippedLogRatioCenter (m n) (w n) (z n) (T n)) * scaledOpenKernelHomogeneousDensity (w n) (z n) x
      ∀ᶠ n in atTop, Integrable (fun x ↦ F n x * χ n x))
    (hTail :
      let F (n : ℕ) (x : Fin (m n + 1) → ℝ) :=
        Real.exp (-openKernelClippedLogRatioCenter (m n) (w n) (z n) (T n)) * scaledOpenKernelHomogeneousDensity (w n) (z n) x
      let Z (n : ℕ) := ∫ x : Fin (m n + 1) → ℝ, openPathFlatGaussianWeight (2 / 5) x
      Tendsto (fun n ↦ (∫ x in (openPathIncrementCube (m n) (T n))ᶜ, F n x * χ n x) / Z n) atTop (𝓝 0)) :
    let W (n : ℕ) : ℝ := (w n + 2 : ℕ)
    let v (n : ℕ) := openKernelBoundaryTiltVector (m n) (W n) (‖z n‖ ^ 2)
    let F (n : ℕ) (x : Fin (m n + 1) → ℝ) :=
      Real.exp (-openKernelClippedLogRatioCenter (m n) (w n) (z n) (T n)) * scaledOpenKernelHomogeneousDensity (w n) (z n) x
    let G (n : ℕ) := openPathFlatLinearTiltedWeight (2 / 5) (v n)
    let Z (n : ℕ) := ∫ x : Fin (m n + 1) → ℝ, openPathFlatGaussianWeight (2 / 5) x
    (∀ᶠ n in atTop, Integrable (fun x ↦ G n x * χ n x)) ∧
      Tendsto (fun n ↦ (∫ x, |F n x - G n x| * χ n x) / Z n) atTop (𝓝 0) := by
  intro W v F G Z
  let q : ℝ := 2 / 5
  have hq : 0 ≤ q := by norm_num [q]
  have hq' : q < 1 := by norm_num [q]
  let a := 2 * (1 - q) / 9
  let s (n : ℕ) := Real.sqrt (W n)
  let M (n : ℕ) : ℝ := (m n + 1 : ℕ)
  let U (n : ℕ) := openPathIncrementCube (m n) (T n)
  let S (n : ℕ) := openKernelClippedHomogeneousLogRatio (n := m n) (w n) (z n) (T n)
  let d (n : ℕ) := openKernelClippedLogRatioCenter (m n) (w n) (z n) (T n)
  let τ (n : ℕ) (x : Fin (m n + 1) → ℝ) := Real.exp (v n ⬝ᵥ x)
  let ψ (n : ℕ) (x : Fin (m n + 1) → ℝ) := τ n x * χ n x
  let μ (n : ℕ) := (openPathFlatQuadraticIncrementLaw q 1 (m n)).map (fun x ↦ x.ofLp)
  let g (n : ℕ) := openPathFlatGaussianWeight (n := m n) q
  have hW (n : ℕ) : 1 ≤ W n := by unfold W; push_cast; linarith only [Nat.cast_nonneg (α := ℝ) (w n)]
  have hWp (n : ℕ) : 0 < W n := zero_lt_one.trans_le (hW n)
  have hs (n : ℕ) : 0 < s n := Real.sqrt_pos.mpr (hWp n)
  have hT₀ (n : ℕ) : 0 ≤ T n := zero_le_one.trans (hT n)
  have hGM (n : ℕ) : Measurable (g n) := measurable_openPathFlatGaussianWeight q _
  have hGI (n : ℕ) : Integrable (g n) := integrable_openPathFlatGaussianWeight hq hq' _
  have hG₀ (n : ℕ) (x : Fin (m n + 1) → ℝ) : 0 < g n x := Real.exp_pos _
  have hZ (n : ℕ) : 0 < Z n := integral_pos_of_measurable_pos volume (hGM n) (hGI n) (hG₀ n)
  have hμ (n : ℕ) : μ n = (normalizedPositiveDensityLaw volume (g n) (hGM n) (hGI n) (hG₀ n) : Measure _) :=
    openPathFlatQuadraticIncrementLaw_ofLp_eq_normalized_density hq hq' (m n) (hGI n)
  have hF₀ (n : ℕ) (x : Fin (m n + 1) → ℝ) : 0 < F n x :=
    mul_pos (Real.exp_pos _) (scaledOpenKernelHomogeneousDensity_pos _ _ _)
  have hSM (n : ℕ) : Measurable (S n) := measurable_openKernelClippedHomogeneousLogRatio _ _ _ _
  have hτ (n : ℕ) : Measurable (τ n) := by unfold τ dotProduct; fun_prop
  have hψM (n : ℕ) : Measurable (ψ n) := (hτ n).mul (hχ n)
  have hψ₀ (n : ℕ) (x : Fin (m n + 1) → ℝ) : 0 ≤ ψ n x := mul_nonneg (Real.exp_pos _).le (hχ₀ n x)
  have hNear := eventually_openKernel_radius_le_twentyOneFiftieths w hw z hRadius
  obtain ⟨C, hC, hLog⟩ := exists_openKernelClippedHomogeneousLogRatio_bounds hB
  let L (n : ℕ) := C * T n ^ 2 / s n
  have hgψ (n : ℕ) : (fun x ↦ g n x * ψ n x) = fun x ↦ G n x * χ n x :=
    funext fun _ ↦ (mul_assoc _ _ _).symm
  have hGInt : ∀ᶠ n in atTop, Integrable (fun x ↦ G n x * χ n x) := by
    filter_upwards [hWeight] with n hn
    have h := (openPathFlatGaussian_weighted_setIntegral_le hq hq' MeasurableSet.univ
      (hψM n) (hψ₀ n) hn.1).1
    rwa [← hgψ n]
  have hLoc : Tendsto (fun n ↦ (∫ x in U n, |F n x - G n x| * χ n x) / Z n) atTop (𝓝 0) := by
    have h := (Real.continuous_exp.tendsto 0).comp hA
    rw [Real.exp_zero] at h
    have h₀ := h.sub_const 1
    rw [sub_self] at h₀
    have h' := ((Real.continuous_sqrt.tendsto 0).comp h₀).mul_const (Real.sqrt J)
    simp only [Function.comp_def, Real.sqrt_zero, zero_mul] at h'
    refine squeeze_zero' (Eventually.of_forall fun n ↦
      div_nonneg (integral_nonneg fun x ↦ mul_nonneg (abs_nonneg _) (hχ₀ n x)) (hZ n).le) ?_ h'
    filter_upwards [hNear, hRadius, hw.eventually_ge_atTop 100, hWeight, hExp] with n hn hR hwn hψn hCov
    let _ : IsProbabilityMeasure (μ n) := hμ n ▸ inferInstance
    obtain ⟨_, hAbs⟩ := hLog (n := m n) hwn (z n) hn hR (hT n) (hTs n)
    have hL₀ : 0 ≤ L n := div_nonneg (mul_nonneg hC.le (sq_nonneg _)) (hs n).le
    have hBound (x : Fin (m n + 1) → ℝ) : |S n x| ≤ 765000 * |‖z n‖ ^ 2 - 2 / 5| + L n * (M n * T n) := by
      refine (hAbs x).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ hL₀))
      calc
        _ ≤ ∑ _i : Fin (m n + 1), T n := Finset.sum_le_sum fun _ _ ↦ min_le_right _ _
        _ = _ := by simp [M]
    have hC := integral_abs_exp_centered_sub_one_mul_le (μ n) (hSM n) hBound hCov (hψM n) (hψ₀ n) hψn.1
    let e (x : Fin (m n + 1) → ℝ) := |Real.exp (S n x - d n) - 1| * ψ n x
    have hE : Integrable e (μ n) := hC.1
    have h := integrable_mul_normalizedPositiveDensityLaw volume (hGM n) (hGI n) (hG₀ n) (hμ n ▸ hE)
    rw [← hμ n] at h
    have hU : MeasurableSet (U n) := measurableSet_openPathIncrementCube _ _
    have hI : (∫ x in U n, |F n x - G n x| * χ n x) = (∫ x in U n, g n x * e x) := by
      apply setIntegral_congr_fun hU
      intro x hx
      change |Real.exp (-d n) * scaledOpenKernelHomogeneousDensity (w n) (z n) x - G n x| * χ n x = _
      rw [scaledOpenKernelHomogeneousDensity_eq_exp_clippedLogRatio_mul (z n) hx]
      change |Real.exp (-d n) * (Real.exp (S n x) * (g n x * τ n x)) - g n x * τ n x| * χ n x = _
      rw [← mul_assoc (Real.exp (-d n)), ← Real.exp_add, neg_add_eq_sub,
        show Real.exp (S n x - d n) * (g n x * τ n x) - g n x * τ n x =
          (g n x * τ n x) * (Real.exp (S n x - d n) - 1) by ring,
        abs_mul, abs_of_nonneg (mul_nonneg (hG₀ n x).le (Real.exp_pos _).le)]
      unfold e ψ
      ring
    rw [hI]
    have hL := setIntegral_le_integral (s := U n) h.1 (ae_of_all _ fun x ↦
      mul_nonneg (hG₀ n x).le (mul_nonneg (abs_nonneg _) (hψ₀ n x)))
    refine (div_le_div_of_nonneg_right hL (hZ n).le).trans ?_
    rw [h.2]
    change (Z n * ∫ x, e x ∂μ n) / Z n ≤ _
    rw [mul_comm (Z n), mul_div_cancel_right₀ _ (hZ n).ne']
    exact hC.2.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hψn.2) (Real.sqrt_nonneg _))
  have hGT : Tendsto (fun n ↦ (∫ x in (U n)ᶜ, G n x * χ n x) / Z n) atTop (𝓝 0) := by
    let e (n : ℕ) := Real.exp (-(a * T n ^ 2 / 2))
    have hE : Tendsto (fun n ↦ 2 * W n * e n) atTop (𝓝 0) := by
      have h := hFast.const_mul (2 : ℝ)
      simp only [mul_zero, ← mul_assoc] at h
      refine h.congr fun n ↦ ?_
      unfold e
      rw [show (1 / 15) * T n ^ 2 = a * T n ^ 2 / 2 by unfold a q; ring]
    have h := ((Real.continuous_sqrt.tendsto 0).comp hE).mul_const (Real.sqrt J)
    simp only [Function.comp_def, Real.sqrt_zero, zero_mul] at h
    refine squeeze_zero' (Eventually.of_forall fun n ↦ div_nonneg
      (integral_nonneg fun x ↦ mul_nonneg (openPathFlatLinearTiltedWeight_pos q (v n) x).le (hχ₀ n x)) (hZ n).le) ?_ h
    filter_upwards [hWeight, hMW.eventually (Iio_mem_nhds zero_lt_one)] with n hn hMn
    have hM : M n ≤ W n := by
      change M n / W n < 1 at hMn
      simpa only [one_mul] using ((div_lt_iff₀ (hWp n)).mp hMn).le
    have hh := (openPathFlatGaussian_weighted_setIntegral_le hq hq'
      (measurableSet_openPathIncrementCube (m n) (T n)).compl (hψM n) (hψ₀ n) hn.1).2
    rw [hgψ n] at hh
    have hG := measureReal_openPathFlatQuadraticIncrementLaw_map_ofLp_cube_compl_le hq hq'
      zero_lt_one (hT₀ n) (m n)
    rw [one_mul] at hG
    have hme : 2 * M n * e n ≤ 2 * W n * e n :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hM (by norm_num)) (Real.exp_pos _).le
    exact hh.trans (mul_le_mul (Real.sqrt_le_sqrt (hG.trans hme)) (Real.sqrt_le_sqrt hn.2)
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  refine ⟨hGInt, ?_⟩
  have h := (hLoc.add hTail).add hGT
  simp only [add_zero] at h
  refine squeeze_zero' (Eventually.of_forall fun n ↦ div_nonneg
    (integral_nonneg fun x ↦ mul_nonneg (abs_nonneg _) (hχ₀ n x)) (hZ n).le) ?_ h
  filter_upwards [hActual, hGInt] with n hFn hGn
  have hU : MeasurableSet (U n) := measurableSet_openPathIncrementCube _ _
  have hI : Integrable (fun x ↦ |F n x - G n x| * χ n x) :=
    (hFn.sub hGn).abs.congr (ae_of_all _ fun x ↦ by
      change |F n x * χ n x - G n x * χ n x| = _
      rw [← sub_mul, abs_mul, abs_of_nonneg (hχ₀ n x)])
  have hTail' : (∫ x in (U n)ᶜ, |F n x - G n x| * χ n x) ≤
      (∫ x in (U n)ᶜ, F n x * χ n x) + ∫ x in (U n)ᶜ, G n x * χ n x := by
    rw [← integral_add hFn.integrableOn hGn.integrableOn]
    exact setIntegral_mono_on hI.integrableOn (hFn.add hGn).integrableOn hU.compl fun x _ ↦
      (mul_le_mul_of_nonneg_right ((abs_sub _ _).trans_eq (by rw [abs_of_pos (hF₀ n x),
        abs_of_pos (openPathFlatLinearTiltedWeight_pos q (v n) x)])) (hχ₀ n x)).trans_eq (by ring)
  rw [← integral_add_compl hU hI, add_div]
  have hTail'' := div_le_div_of_nonneg_right hTail' (hZ n).le
  rw [add_div] at hTail''
  exact (add_le_add le_rfl hTail'').trans_eq (by ring)

theorem tendsto_openKernelNearTwoFifths_centered_weighted_difference_of_cutoff
    (m w : ℕ → ℕ) (hw : Tendsto w atTop atTop) (z : ℕ → ℂ)
    (T : ℕ → ℝ) (hT : ∀ n, 1 ≤ T n)
    (hTs : ∀ n, T n ≤ Real.sqrt ((w n + 2 : ℕ) : ℝ))
    (hScale : Tendsto (fun n ↦ ((m n + 1 : ℕ) : ℝ) * T n ^ 4 / ((w n + 2 : ℕ) : ℝ)) atTop (𝓝 0))
    (hFast : Tendsto (fun n ↦ ((w n + 2 : ℕ) : ℝ) * Real.exp (-((1 / 15) * T n ^ 2))) atTop (𝓝 0))
    {B : ℝ} (hB : 0 ≤ B)
    (hRadius : ∀ᶠ n in atTop, Real.sqrt ((w n + 2 : ℕ) : ℝ) * |‖z n‖ ^ 2 - 2 / 5| ≤ B)
    (χ : (n : ℕ) → (Fin (m n + 1) → ℝ) → ℝ)
    (hχ : ∀ n, Measurable (χ n)) (hχ₀ : ∀ n x, 0 ≤ χ n x) {J : ℝ}
    (hWeight : ∀ᶠ n in atTop,
      let v := openKernelBoundaryTiltVector (m n) ((w n + 2 : ℕ) : ℝ) (‖z n‖ ^ 2)
      let μ := (openPathFlatQuadraticIncrementLaw (2 / 5) 1 (m n)).map (fun x ↦ x.ofLp)
      let ψ (x : Fin (m n + 1) → ℝ) := Real.exp (v ⬝ᵥ x) * χ n x
      Integrable (fun x ↦ ψ x ^ 2) μ ∧ (∫ x, ψ x ^ 2 ∂μ) ≤ J)
    (hActual :
      let F (n : ℕ) (x : Fin (m n + 1) → ℝ) :=
        Real.exp (-openKernelClippedLogRatioCenter (m n) (w n) (z n) (T n)) * scaledOpenKernelHomogeneousDensity (w n) (z n) x
      ∀ᶠ n in atTop, Integrable (fun x ↦ F n x * χ n x))
    (hTail :
      let F (n : ℕ) (x : Fin (m n + 1) → ℝ) :=
        Real.exp (-openKernelClippedLogRatioCenter (m n) (w n) (z n) (T n)) * scaledOpenKernelHomogeneousDensity (w n) (z n) x
      let Z (n : ℕ) := ∫ x : Fin (m n + 1) → ℝ, openPathFlatGaussianWeight (2 / 5) x
      Tendsto (fun n ↦ (∫ x in (openPathIncrementCube (m n) (T n))ᶜ, F n x * χ n x) / Z n) atTop (𝓝 0)) :
    let W (n : ℕ) : ℝ := (w n + 2 : ℕ)
    let v (n : ℕ) := openKernelBoundaryTiltVector (m n) (W n) (‖z n‖ ^ 2)
    let F (n : ℕ) (x : Fin (m n + 1) → ℝ) :=
      Real.exp (-openKernelClippedLogRatioCenter (m n) (w n) (z n) (T n)) * scaledOpenKernelHomogeneousDensity (w n) (z n) x
    let G (n : ℕ) := openPathFlatLinearTiltedWeight (2 / 5) (v n)
    let Z (n : ℕ) := ∫ x : Fin (m n + 1) → ℝ, openPathFlatGaussianWeight (2 / 5) x
    (∀ᶠ n in atTop, Integrable (fun x ↦ G n x * χ n x)) ∧
      Tendsto (fun n ↦ (∫ x, |F n x - G n x| * χ n x) / Z n) atTop (𝓝 0) := by
  let W (n : ℕ) : ℝ := (w n + 2 : ℕ)
  let s (n : ℕ) := Real.sqrt (W n)
  let M (n : ℕ) : ℝ := (m n + 1 : ℕ)
  have hW (n : ℕ) : 0 < W n := by unfold W; positivity
  have hs (n : ℕ) : 0 < s n := Real.sqrt_pos.mpr (hW n)
  have hMW : Tendsto (fun n ↦ M n / W n) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun n ↦ div_nonneg (by unfold M; positivity) (hW n).le)
      (Eventually.of_forall fun n ↦ div_le_div_of_nonneg_right ?_ (hW n).le) hScale
    exact le_mul_of_one_le_right (by unfold M; positivity) (one_le_pow₀ (hT n))
  obtain ⟨C, hC, hLog⟩ := exists_openKernelClippedHomogeneousLogRatio_bounds hB
  obtain ⟨K, hK, hMoment⟩ := exists_integral_exp_centered_openPathFlat_lipschitz_le
    (q := 2 / 5) (by norm_num) (by norm_num)
  let L (n : ℕ) := C * T n ^ 2 / s n
  let A (n : ℕ) := 4 * (C * K) ^ 2 * (M n * T n ^ 4 / W n)
  have hA : Tendsto A atTop (𝓝 0) := by simpa only [mul_zero] using hScale.const_mul (4 * (C * K) ^ 2)
  refine tendsto_openKernelNearTwoFifths_centered_weighted_difference_of_centered_exp_cutoff m w hw z
    T hT hTs hMW hFast hB hRadius A hA ?_ χ hχ hχ₀ hWeight hActual hTail
  filter_upwards [eventually_openKernel_radius_le_twentyOneFiftieths w hw z hRadius, hRadius, hw.eventually_ge_atTop 100]
    with n hn hR hwn
  obtain ⟨hLip, hAbs⟩ := hLog (n := m n) hwn (z n) hn hR (hT n) (hTs n)
  have hL : 0 ≤ L n := by unfold L; positivity
  have hBound (x : Fin (m n + 1) → ℝ) :
      |openKernelClippedHomogeneousLogRatio (w n) (z n) (T n) x| ≤
        765000 * |‖z n‖ ^ 2 - 2 / 5| + L n * (M n * T n) := by
    refine (hAbs x).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ hL))
    calc
      _ ≤ ∑ _i : Fin (m n + 1), T n := Finset.sum_le_sum fun _ _ ↦ min_le_right _ _
      _ = _ := by simp [M]
  have h := hMoment (m n) hL (measurable_openKernelClippedHomogeneousLogRatio _ _ _ _) hBound hLip 2
  exact h.trans_eq (by
    congr 1
    unfold A L
    rw [← show s n ^ 2 = W n from Real.sq_sqrt (hW n).le]
    field_simp [(hs n).ne']
    unfold M
    ring)

end NHBandPoisson
