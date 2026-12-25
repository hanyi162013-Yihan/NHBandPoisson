module

public import NHBandPoisson.OpenKernelCenteredSparseShell
public import NHBandPoisson.OpenKernelNearTwoFifthsLogSquaredWidthRates
public import NHBandPoisson.OpenKernelNearTwoFifthsTwoThirdsFarTail

/-! Exponential weights of the endpoint sum are controlled from the
logarithmic cube to the wider cutoff and beyond. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators Matrix Topology

namespace NHBandPoisson

def openKernelLogSquaredWidthCenter (n k : ℕ) (z : ℂ) : ℝ :=
  Real.exp (-openKernelClippedLogRatioCenter n k z (openPathLogCubeCutoff ((k + 2 : ℕ) : ℝ)))

theorem integrable_tendsto_scaledOpenKernelHomogeneousDensity_nearTwoFifths_weighted_far_tail_of_logSquaredWidth
    (m w : ℕ → ℕ) (hw : Tendsto w atTop atTop) (z : ℕ → ℂ)
    (hScale : Tendsto (fun n ↦ ((m n + 1 : ℕ) : ℝ) * Real.log ((w n + 2 : ℕ) : ℝ) ^ 2 /
      ((w n + 2 : ℕ) : ℝ)) atTop (𝓝 0))
    {B : ℝ} (hB : 0 ≤ B)
    (hRadius : ∀ᶠ n in atTop, Real.sqrt ((w n + 2 : ℕ) : ℝ) * |‖z n‖ ^ 2 - 2 / 5| ≤ B)
    (t : ℝ) (ht : 0 ≤ t) :
    let W (n : ℕ) : ℝ := (w n + 2 : ℕ)
    let V (n : ℕ) := openPathLogOuterCutoff (W n)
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
  have hTV (n : ℕ) : T n ≤ V n := openPathLogCubeCutoff_le_outerCutoff (W n)
  have hV (n : ℕ) : 1 ≤ V n := (hT n).trans (hTV n)
  have hVL : Tendsto V atTop atTop := tendsto_atTop_mono hTV (tendsto_openPathLogCubeCutoff hWidth)
  have hInv := tendsto_inv_atTop_zero.comp (tendsto_atTop_mono
    (fun n ↦ le_self_pow₀ (hV n) (by norm_num : (2 : ℕ) ≠ 0)) hVL)
  have hFast (b : ℝ) (hb : 0 < b) : Tendsto (fun n ↦ W n * Real.exp (-(b * V n ^ 2))) atTop (𝓝 0) := by
    simpa only [pow_one] using tendsto_width_pow_mul_exp_neg_openPathLogOuterCutoff_sq hWidth 1 hb
  obtain ⟨_, _, hPad, hGaugeScale⟩ := logSquaredWidth_cutoff_rates m W hW hWidth hScale
  have hNear := eventually_openKernel_radius_le_twentyOneFiftieths w hw z hRadius
  obtain ⟨K, hK, hLog⟩ := exists_openKernelClippedHomogeneousLogRatio_bounds hB
  let L := 2 * Real.exp (1 / (2 * a))
  have hGauge : ∀ᶠ n in atTop, c n ≤ Real.exp (a / 16 * V n ^ 2) := by
    have h := (hInv.const_mul (765000 * B)).add (hGaugeScale.const_mul (K * L))
    simp only [mul_zero, add_zero] at h
    filter_upwards [hRadius, hNear, hw.eventually_ge_atTop 100,
      h.eventually (Iio_mem_nhds (by positivity : 0 < a / 16))] with n hRad hNear' hwn hn
    have hδ : |‖z n‖ ^ 2 - q| ≤ B :=
      (le_mul_of_one_le_left (abs_nonneg _) (hs₁ n)).trans hRad
    have h := abs_openKernelClippedLogRatioCenter_le (m n) (w n) (z n) (zero_le_one.trans (hT n))
      (by positivity : 0 ≤ K * T n ^ 2 / s n)
      (hLog (n := m n) hwn (z n) hNear' hRad (hT n) (hTs n)).2
    apply Real.exp_le_exp.mpr
    have h' := (neg_le_abs (openKernelClippedLogRatioCenter (m n) (w n) (z n) (T n))).trans h
    change -openKernelClippedLogRatioCenter (m n) (w n) (z n) (T n) ≤ _
    refine h'.trans ((add_le_add (mul_le_mul_of_nonneg_left hδ (by norm_num)) le_rfl).trans ?_)
    change 765000 * B + K * T n ^ 2 / s n * (M n * L) ≤ a / 16 * V n ^ 2
    have he : 765000 * B + K * T n ^ 2 / s n * (M n * L) =
        (765000 * B * (V n ^ 2)⁻¹ + K * L * (M n * T n ^ 2 / (s n * V n ^ 2))) * V n ^ 2 := by
      field_simp [(zero_lt_one.trans_le (hV n)).ne']
    rw [he]
    exact mul_le_mul_of_nonneg_right hn.le (sq_nonneg _)
  exact integrable_tendsto_scaledOpenKernelHomogeneousDensity_nearTwoFifths_weighted_tail_of_cutoff
    m w hw z V hV hVL (tendsto_openPathLogOuterCutoff_div_sqrt hWidth) hPad hFast hB hRadius t ht c
    (fun _ ↦ (Real.exp_pos _).le) hGauge

theorem tendsto_scaledOpenKernelHomogeneousDensity_nearTwoFifths_centered_exp_medium_tail_of_logSquaredWidth
    (m w : ℕ → ℕ) (hw : Tendsto w atTop atTop) (z : ℕ → ℂ)
    (hScale : Tendsto (fun n ↦ ((m n + 1 : ℕ) : ℝ) * Real.log ((w n + 2 : ℕ) : ℝ) ^ 2 /
      ((w n + 2 : ℕ) : ℝ)) atTop (𝓝 0))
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
    let V (n : ℕ) := openPathLogOuterCutoff (W n)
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
  obtain ⟨hScale', hp₀, _, _⟩ := logSquaredWidth_cutoff_rates m W hW hWidth hScale
  have hMW : ∀ᶠ n in atTop, M n ≤ W n := by
    filter_upwards [hp₀.eventually (Iio_mem_nhds zero_lt_one)] with n hn
    exact ((div_le_iff₀ (hWp n)).mp hn.le).trans_eq (one_mul _)
  have hZ (n : ℕ) : 0 < Z n := integral_pos_of_measurable_pos volume
    (measurable_openPathFlatGaussianWeight _ _)
    (integrable_openPathFlatGaussianWeight (by norm_num) (by norm_num) _) (fun _ ↦ Real.exp_pos _)
  obtain ⟨C, hC, K, hK, hShell⟩ := exists_scaledOpenKernelHomogeneousDensity_centered_sparse_shell_mul_exp_le hB
  have hNear := eventually_openKernel_radius_le_twentyOneFiftieths w hw z hRadius
  have hGap : ∀ᶠ n in atTop, C * (V n / s n) ≤ 1 / 36 := by
    have h := (tendsto_openPathLogOuterCutoff_div_sqrt hWidth).const_mul C
    rw [mul_zero] at h
    exact (h.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 36))).mono fun _ hn ↦ hn.le
  have hSmall := tendsto_logSquaredWidth_sparse_tail m W hW hWidth hMW
  have hFac : Tendsto (fun n ↦ Real.exp (K * (M n * T n ^ 4 / W n) + J)) atTop (𝓝 (Real.exp J)) := by
    have h := (hScale'.const_mul K).add_const J
    rw [mul_zero, zero_add] at h
    exact (Real.continuous_exp.tendsto J).comp h
  have hBound := hFac.mul hSmall
  rw [mul_zero] at hBound
  refine squeeze_zero' (Eventually.of_forall fun n ↦ div_nonneg
    (div_nonneg (integral_nonneg fun x ↦ mul_nonneg (mul_nonneg (Real.exp_pos _).le
      (scaledOpenKernelHomogeneousDensity_pos _ _ x).le) (Real.exp_pos _).le) (hZ n).le) (hp n).le)
    ?_ hBound
  filter_upwards [hNear, hGap, hRadius, hVM, hw.eventually_ge_atTop 100] with n hz hG hR hV hwn
  have h := hShell (n := m n) hwn (z n) hz hR (one_le_openPathLogCubeCutoff (hW n))
    (openPathLogCubeCutoff_le_outerCutoff (W n)) (openPathLogOuterCutoff_le_sqrt (hW n))
    hG (P n) (hP n) (hVI n) J hV
  exact (div_le_div_of_nonneg_right h (hp n).le).trans_eq (mul_div_assoc _ _ _)

end NHBandPoisson
