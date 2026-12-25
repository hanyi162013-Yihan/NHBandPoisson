module

public import NHBandPoisson.OpenKernelSublinearWidthConcentration
public import NHBandPoisson.OpenKernelCenteredSparseShell

/-! The sparse Gaussian bound and the wider exterior cutoff control
the actual density at sublinear path lengths. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators Matrix Topology

namespace NHBandPoisson

theorem integrable_tendsto_scaledOpenKernelHomogeneousDensity_nearTwoFifths_weighted_far_tail_of_sublinearWidth
    (m w : ℕ → ℕ) (hw : Tendsto w atTop atTop) (z : ℕ → ℂ)
    (hScale : Tendsto (fun n ↦ ((m n + 1 : ℕ) : ℝ) / ((w n + 2 : ℕ) : ℝ)) atTop (𝓝 0))
    {B : ℝ} (hB : 0 ≤ B)
    (hRadius : ∀ᶠ n in atTop, Real.sqrt ((w n + 2 : ℕ) : ℝ) * |‖z n‖ ^ 2 - 2 / 5| ≤ B)
    (t : ℝ) (ht : 0 ≤ t) :
    let W (n : ℕ) : ℝ := (w n + 2 : ℕ)
    let V (n : ℕ) := openPathSublinearOuterCutoff ((m n + 1 : ℕ) : ℝ) (W n)
    let Z (n : ℕ) := ∫ x : Fin (m n + 1) → ℝ, openPathFlatGaussianWeight (2 / 5) x
    let p (n : ℕ) := ((m n + 1 : ℕ) : ℝ) / W n
    let f (n : ℕ) (x : Fin (m n + 1) → ℝ) := scaledOpenKernelHomogeneousDensity (w n) (z n) x *
      Real.exp (t * ((Real.sqrt (W n))⁻¹ * ∑ i, |x i|))
    (∀ᶠ n in atTop, Integrable (f n)) ∧
      Tendsto (fun n ↦ (∫ x in (openPathIncrementCube (m n) (V n))ᶜ,
        openKernelLogSquaredWidthCenter (m n) (w n) (z n) * f n x) / Z n / p n) atTop (𝓝 0) := by
  intro W V Z p f
  let q : ℝ := 2 / 5
  let a := 2 * (1 - q) / 9
  let M (n : ℕ) : ℝ := (m n + 1 : ℕ)
  let s (n : ℕ) := Real.sqrt (W n)
  let T (n : ℕ) := openPathLogCubeCutoff (W n)
  let c (n : ℕ) := openKernelLogSquaredWidthCenter (m n) (w n) (z n)
  have hW (n : ℕ) : 1 ≤ W n := by unfold W; push_cast; linarith only [Nat.cast_nonneg (α := ℝ) (w n)]
  have hs₁ (n : ℕ) : 1 ≤ s n := Real.one_le_sqrt.mpr (hW n)
  have hWidth : Tendsto W atTop atTop := tendsto_natCast_atTop_atTop.comp
    (tendsto_atTop_mono (fun n ↦ Nat.le_add_right (w n) 2) hw)
  have hT (n : ℕ) : 1 ≤ T n := one_le_openPathLogCubeCutoff (hW n)
  have hTs (n : ℕ) : T n ≤ s n := openPathLogCubeCutoff_le_sqrt (W n)
  have hTV (n : ℕ) : T n ≤ V n := openPathLogCubeCutoff_le_sublinearOuterCutoff (M n) (W n)
  have hV (n : ℕ) : 1 ≤ V n := (hT n).trans (hTV n)
  have hVL : Tendsto V atTop atTop := tendsto_atTop_mono hTV (tendsto_openPathLogCubeCutoff hWidth)
  have hInv := tendsto_inv_atTop_zero.comp (tendsto_atTop_mono
    (fun n ↦ le_self_pow₀ (hV n) (by norm_num : (2 : ℕ) ≠ 0)) hVL)
  obtain ⟨hR, hPad, hGaugeScale, hFastAll⟩ := sublinearWidth_cutoff_rates M W
    (fun n ↦ by unfold M; positivity) hW hWidth hScale
  have hFast (b : ℝ) (hb : 0 < b) : Tendsto (fun n ↦ W n * Real.exp (-(b * V n ^ 2))) atTop (𝓝 0) := by
    simpa only [pow_one] using hFastAll 1 b hb
  have hNear := eventually_openKernel_radius_le_twentyOneFiftieths w hw z hRadius
  obtain ⟨K, hK, hLog⟩ := exists_openKernelClippedHomogeneousLogRatio_bounds hB
  have hGauge : ∀ᶠ n in atTop, c n ≤ Real.exp (a / 16 * V n ^ 2) := by
    have h := (hInv.const_mul (765000 * B)).add (hGaugeScale.const_mul (2 * K))
    simp only [mul_zero, add_zero] at h
    filter_upwards [hRadius, hNear, hw.eventually_ge_atTop 100,
      h.eventually (Iio_mem_nhds (by positivity : 0 < a / 16))] with n hRad hNear' hwn hn
    have hδ : |‖z n‖ ^ 2 - q| ≤ B :=
      (le_mul_of_one_le_left (abs_nonneg _) (hs₁ n)).trans hRad
    let μ := (openPathFlatQuadraticIncrementLaw q 1 (m n)).map (fun x ↦ x.ofLp)
    let F := openKernelClippedHomogeneousLogRatio (n := m n) (w n) (z n) (T n)
    have hμ : IsProbabilityMeasure μ := (Measure.isProbabilityMeasure_map_iff
      (MeasurableEquiv.toLp 2 (Fin (m n + 1) → ℝ)).symm.measurable.aemeasurable).mpr (by unfold openPathFlatQuadraticIncrementLaw; infer_instance)
    let _ : IsProbabilityMeasure μ := hμ
    have hL : 0 ≤ K * T n ^ 2 / s n := by positivity
    have hBound (x : Fin (m n + 1) → ℝ) : |F x| ≤ 765000 * B + 2 * K * (M n * T n ^ 3 / s n) := by
      have h := (hLog (n := m n) hwn (z n) hNear' hRad (hT n) (hTs n)).2 x
      have hS : (∑ i, min |x i| (T n)) ≤ M n * T n := by
        calc
          _ ≤ ∑ _ : Fin (m n + 1), T n := Finset.sum_le_sum fun _ _ ↦ min_le_right _ _
          _ = _ := by simp [M]
      refine h.trans ((add_le_add (mul_le_mul_of_nonneg_left hδ (by norm_num))
        (mul_le_mul_of_nonneg_left hS hL)).trans ?_)
      have hN : 0 ≤ K * (M n * T n ^ 3 / s n) := by
        unfold M
        positivity [zero_le_one.trans (hT n)]
      rw [show K * T n ^ 2 / s n * (M n * T n) = K * (M n * T n ^ 3 / s n) by ring]
      linarith only [hN]
    have hIm : Integrable (fun x ↦ |F x|) μ :=
      integrable_of_measurable_abs_le (continuous_abs.measurable.comp
        (measurable_openKernelClippedHomogeneousLogRatio _ _ _ _)) (fun x ↦ by
          rw [abs_abs]
          exact hBound x)
    have hMean := (abs_integral_le_integral_abs (f := F) (μ := μ)).trans
      (integral_mono hIm (integrable_const _) hBound)
    rw [integral_const] at hMean
    simp only [measureReal_def, measure_univ, ENNReal.toReal_one, one_smul] at hMean
    apply Real.exp_le_exp.mpr
    change -(∫ x, F x ∂μ) ≤ _
    refine ((neg_le_abs _).trans hMean).trans ?_
    have he : 765000 * B + 2 * K * (M n * T n ^ 3 / s n) =
        (765000 * B * (V n ^ 2)⁻¹ + 2 * K * (M n * T n ^ 3 / (s n * V n ^ 2))) * V n ^ 2 := by
      field_simp [(zero_lt_one.trans_le (hV n)).ne']
    rw [he]
    exact mul_le_mul_of_nonneg_right hn.le (sq_nonneg _)
  exact integrable_tendsto_scaledOpenKernelHomogeneousDensity_nearTwoFifths_weighted_tail_of_cutoff
    m w hw z V hV hVL hR hPad hFast hB hRadius t ht c
    (fun _ ↦ (Real.exp_pos _).le) hGauge

theorem tendsto_scaledOpenKernelHomogeneousDensity_nearTwoFifths_centered_exp_medium_tail_of_sublinearWidth
    (m w : ℕ → ℕ) (hw : Tendsto w atTop atTop) (z : ℕ → ℂ)
    (hScale : Tendsto (fun n ↦ ((m n + 1 : ℕ) : ℝ) / ((w n + 2 : ℕ) : ℝ)) atTop (𝓝 0))
    {B : ℝ} (hB : 0 ≤ B)
    (hRadius : ∀ᶠ n in atTop, Real.sqrt ((w n + 2 : ℕ) : ℝ) * |‖z n‖ ^ 2 - 2 / 5| ≤ B)
    (P : (n : ℕ) → (Fin (m n + 1) → ℝ) → ℝ) (hP : ∀ n, Measurable (P n))
    (hVI : ∀ n,
      let v := openKernelBoundaryTiltVector (m n) ((w n + 2 : ℕ) : ℝ) (‖z n‖ ^ 2)
      let μ := (openPathFlatQuadraticIncrementLaw (2 / 5) 1 (m n)).map (fun x ↦ x.ofLp)
      Integrable (fun x ↦ Real.exp (4 * (v ⬝ᵥ x + P n x))) μ)
    (J : ℝ) (hVM : ∀ᶠ n in atTop,
      let v := openKernelBoundaryTiltVector (m n) ((w n + 2 : ℕ) : ℝ) (‖z n‖ ^ 2)
      let μ := (openPathFlatQuadraticIncrementLaw (2 / 5) 1 (m n)).map (fun x ↦ x.ofLp)
      (∫ x, Real.exp (4 * (v ⬝ᵥ x + P n x)) ∂μ) ≤ Real.exp (4 * J)) :
    let W (n : ℕ) : ℝ := (w n + 2 : ℕ)
    let T (n : ℕ) := openPathLogCubeCutoff (W n)
    let V (n : ℕ) := openPathSublinearOuterCutoff ((m n + 1 : ℕ) : ℝ) (W n)
    let Z (n : ℕ) := ∫ x : Fin (m n + 1) → ℝ, openPathFlatGaussianWeight (2 / 5) x
    let p (n : ℕ) := ((m n + 1 : ℕ) : ℝ) / W n
    Tendsto (fun n ↦ (∫ x in openPathIncrementCube (m n) (V n) ∩ (openPathIncrementCube (m n) (T n))ᶜ,
      openKernelLogSquaredWidthCenter (m n) (w n) (z n) * scaledOpenKernelHomogeneousDensity (w n) (z n) x *
        Real.exp (P n x)) / Z n / p n) atTop (𝓝 0) := by
  intro W T V Z p
  let M (n : ℕ) : ℝ := (m n + 1 : ℕ)
  let s (n : ℕ) := Real.sqrt (W n)
  have hW (n : ℕ) : 1 ≤ W n := by unfold W; push_cast; linarith only [Nat.cast_nonneg (α := ℝ) (w n)]
  have hWp (n : ℕ) : 0 < W n := zero_lt_one.trans_le (hW n)
  have hp (n : ℕ) : 0 < p n := div_pos (by positivity) (hWp n)
  have hWidth : Tendsto W atTop atTop := tendsto_natCast_atTop_atTop.comp
    (tendsto_atTop_mono (fun n ↦ Nat.le_add_right (w n) 2) hw)
  have hp₀ : Tendsto p atTop (𝓝 0) := hScale
  obtain ⟨hRatio, _, _, _⟩ := sublinearWidth_cutoff_rates M W (fun n ↦ by unfold M; positivity) hW hWidth hScale
  have hMW : ∀ᶠ n in atTop, M n ≤ W n := by
    filter_upwards [hp₀.eventually (Iio_mem_nhds zero_lt_one)] with n hn
    exact ((div_le_iff₀ (hWp n)).mp hn.le).trans_eq (one_mul _)
  have hZ (n : ℕ) : 0 < Z n := integral_pos_of_measurable_pos volume
    (measurable_openPathFlatGaussianWeight _ _)
    (integrable_openPathFlatGaussianWeight (by norm_num) (by norm_num) _) (fun _ ↦ Real.exp_pos _)
  obtain ⟨C, hC, hCharge⟩ := exists_abs_openKernelClippedHomogeneousLogRatio_sub_le_of_largeCoordinates hB
  have hNear := eventually_openKernel_radius_le_twentyOneFiftieths w hw z hRadius
  have hGap : ∀ᶠ n in atTop, C * (V n / s n) ≤ 1 / 36 := by
    have h := hRatio.const_mul C
    rw [mul_zero] at h
    exact (h.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 36))).mono fun _ hn ↦ hn.le
  have hSmall := tendsto_logSquaredWidth_sparse_tail m W hW hWidth hMW
  let K := Real.sqrt (Real.sqrt 2 * Real.sqrt (Real.exp (4 * J)))
  have hBound := hSmall.const_mul K
  rw [mul_zero] at hBound
  have hCov := tendsto_integral_exp_centered_openKernelClippedHomogeneousLogRatio_of_sublinearWidth
    m w hw z hScale hB hRadius 4
  have hCov₂ := hCov.eventually (Iio_mem_nhds (by norm_num : (1 : ℝ) < 2))
  refine squeeze_zero' (Eventually.of_forall fun n ↦ div_nonneg
    (div_nonneg (integral_nonneg fun x ↦ mul_nonneg (mul_nonneg (Real.exp_pos _).le
      (scaledOpenKernelHomogeneousDensity_pos _ _ x).le) (Real.exp_pos _).le) (hZ n).le) (hp n).le)
    ?_ hBound
  filter_upwards [hNear, hGap, hRadius, hVM, hw.eventually_ge_atTop 100, hCov₂]
    with n hz hG hR hV hwn hCv
  let F := openKernelClippedHomogeneousLogRatio (n := m n) (w n) (z n) (T n)
  let d := openKernelClippedLogRatioCenter (m n) (w n) (z n) (T n)
  let v := openKernelBoundaryTiltVector (m n) (W n) (‖z n‖ ^ 2)
  let μ := (openPathFlatQuadraticIncrementLaw (2 / 5) 1 (m n)).map (fun x ↦ x.ofLp)
  let U (x : Fin (m n + 1) → ℝ) := 2 * (F x - d)
  let H (x : Fin (m n + 1) → ℝ) := 2 * (v ⬝ᵥ x + P n x)
  let ψ (x : Fin (m n + 1) → ℝ) := Real.exp (F x - d + (v ⬝ᵥ x + P n x))
  have hFM : Measurable F := measurable_openKernelClippedHomogeneousLogRatio _ _ _ _
  have hUM : Measurable U := (hFM.sub_const d).const_mul 2
  have hHM : Measurable H := ((show Measurable (fun x ↦ v ⬝ᵥ x) from by unfold dotProduct; fun_prop).add (hP n)).const_mul 2
  have hUI : Integrable (fun x ↦ Real.exp (2 * U x)) μ := by
    obtain ⟨D, hD, hb⟩ := exists_openKernelClippedHomogeneousLogRatio_bounds hB
    have hT : 1 ≤ T n := one_le_openPathLogCubeCutoff (hW n)
    obtain ⟨_, hAbs⟩ := hb (n := m n) hwn (z n) hz hR hT (openPathLogCubeCutoff_le_sqrt (W n))
    let _ : IsProbabilityMeasure μ := (Measure.isProbabilityMeasure_map_iff
      (MeasurableEquiv.toLp 2 (Fin (m n + 1) → ℝ)).symm.measurable.aemeasurable).mpr (by unfold openPathFlatQuadraticIncrementLaw; infer_instance)
    let D' := 765000 * |‖z n‖ ^ 2 - 2 / 5| + D * T n ^ 2 / s n * (M n * T n)
    refine integrable_exp_of_measurable_abs_le (hUM.const_mul 2) (M := 4 * (D' + |d|)) fun x ↦ ?_
    change |2 * (2 * (F x - d))| ≤ _
    rw [← mul_assoc, show (2 : ℝ) * 2 = 4 by norm_num, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    apply mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add ?_ le_rfl)) (by norm_num)
    refine (hAbs x).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (by positivity)))
    calc
      _ ≤ ∑ _ : Fin (m n + 1), T n := Finset.sum_le_sum fun _ _ ↦ min_le_right _ _
      _ = _ := by simp [M]
  have hHI : Integrable (fun x ↦ Real.exp (2 * H x)) μ := by
    simpa only [H, ← mul_assoc, show (2 : ℝ) * 2 = 4 by norm_num] using hVI n
  have he (x : Fin (m n + 1) → ℝ) : ψ x ^ 2 = Real.exp (U x + H x) := by
    unfold ψ U H
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  obtain ⟨hI, hψ⟩ := integrable_integral_exp_add_le hUM hHM hUI hHI
  have hψI : Integrable (fun x ↦ ψ x ^ 2) μ := by simpa only [he] using hI
  have hψM : Real.sqrt (∫ x, ψ x ^ 2 ∂μ) ≤ K := by
    simp_rw [he]
    apply Real.sqrt_le_sqrt
    refine hψ.trans (mul_le_mul (Real.sqrt_le_sqrt ?_) (Real.sqrt_le_sqrt ?_)
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    · unfold U
      have hC' : (∫ x, Real.exp (4 * (F x - d)) ∂μ) ≤ 2 := (mem_Iio.mp hCv).le
      simpa only [← mul_assoc, show (2 : ℝ) * 2 = 4 by norm_num] using hC'
    · unfold H
      simpa only [← mul_assoc, show (2 : ℝ) * 2 = 4 by norm_num] using hV
  have hPnt (x : Fin (m n + 1) → ℝ) (hx : x ∈ openPathIncrementCube (m n) (V n)) :
      openKernelClippedHomogeneousLogRatio (w n) (z n) (V n) x ≤ F x +
        (C * (V n / s n)) * openPathLargeCoordinateSquareSum (T n) x := by
    have h := hCharge (n := m n) hwn (z n) hz hR (one_le_openPathLogCubeCutoff (hW n))
      (openPathLogCubeCutoff_le_sublinearOuterCutoff (M n) (W n))
      (openPathSublinearOuterCutoff_le_sqrt (M n) (W n)) x hx
    have h' := (le_abs_self _).trans h
    linarith only [h']
  have h := scaledOpenKernelHomogeneousDensity_centered_sparse_shell_of_moment (n := m n) (k := w n)
    (z n) (zero_le_one.trans (one_le_openPathLogCubeCutoff (hW n))) hG (P n) (hP n) hPnt hψI
  have hL := h.trans (mul_le_mul_of_nonneg_right hψM (Real.sqrt_nonneg _))
  exact (div_le_div_of_nonneg_right hL (hp n).le).trans_eq (mul_div_assoc _ _ _)

end NHBandPoisson
