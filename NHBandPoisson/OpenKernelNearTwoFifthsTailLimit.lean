module

public import NHBandPoisson.OpenKernelNearTwoFifthsOuterBound
public import NHBandPoisson.OpenKernelNearTwoFifthsShellBound
public import NHBandPoisson.OpenKernelNearTwoFifthsSqrtWidthSchedule

/-! The actual kernel mass outside the logarithmic cutoff tends to zero
relative to the flat Gaussian partition. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace NHBandPoisson

theorem tendsto_scaledOpenKernelHomogeneousDensity_nearTwoFifths_tail_of_sqrtWidth
    (m w : ℕ → ℕ) (hw : Tendsto w atTop atTop) (z : ℕ → ℂ)
    (hScale : Tendsto (fun n ↦ ((m n + 1 : ℕ) : ℝ) / Real.sqrt ((w n + 2 : ℕ) : ℝ)) atTop (𝓝 0))
    {B : ℝ} (hB : 0 ≤ B)
    (hRadius : ∀ᶠ n in atTop, Real.sqrt ((w n + 2 : ℕ) : ℝ) * |‖z n‖ ^ 2 - 2 / 5| ≤ B) :
    let W (n : ℕ) : ℝ := (w n + 2 : ℕ)
    let T (n : ℕ) := Real.sqrt (W n) * openPathGaussianShellCutoff (2 / 5) (W n)
    let Z (n : ℕ) := ∫ x : Fin (m n + 1) → ℝ, openPathFlatGaussianWeight (2 / 5) x
    Tendsto (fun n ↦ (∫ x in (openPathIncrementCube (m n) (T n))ᶜ,
      scaledOpenKernelHomogeneousDensity (w n) (z n) x) / Z n) atTop (𝓝 0) := by
  intro W T Z
  let r : ℝ := 2 / 5
  let a := 2 * (1 - r) / 9
  let C := openPathCoercivityConstant r
  let M (n : ℕ) : ℝ := (m n + 1 : ℕ)
  let R (n : ℕ) := openPathGaussianShellCutoff r (W n)
  let s (n : ℕ) := Real.sqrt (W n)
  let δ (n : ℕ) := |‖z n‖ ^ 2 - r|
  let f (n : ℕ) := scaledOpenKernelHomogeneousDensity (n := m n) (w n) (z n)
  let U (n : ℕ) := openPathIncrementCube (m n) (T n)
  let e (n : ℕ) := Real.exp (-(a * W n * (R n) ^ 2 / 8))
  have ha : 0 < a := by norm_num [a, r]
  have hC : 0 < C := openPathCoercivityConstant_pos (by norm_num [r])
  have hW (n : ℕ) : 2 ≤ W n := by unfold W; push_cast; linarith only [Nat.cast_nonneg (α := ℝ) (w n)]
  have hW₁ (n : ℕ) : 1 ≤ W n := (by norm_num : (1 : ℝ) ≤ 2).trans (hW n)
  have hWp (n : ℕ) : 0 < W n := zero_lt_one.trans_le (hW₁ n)
  have hs (n : ℕ) : 0 < s n := Real.sqrt_pos.mpr (hWp n)
  have hM (n : ℕ) : 0 < M n := by unfold M; positivity
  have hδ (n : ℕ) : 0 ≤ δ n := abs_nonneg _
  have hWidth : Tendsto W atTop atTop := tendsto_natCast_atTop_atTop.comp
    (tendsto_atTop_mono (fun n ↦ Nat.le_add_right (w n) 2) hw)
  obtain ⟨hR, hT₂, hSL, hTL, hRL, hMP, hMW, _, hδL, hDM⟩ :=
    openKernelNearTwoFifths_widthCutoff_limits_of_sqrtWidth m W hW hWidth hScale δ hδ hRadius
  have hRsq (n : ℕ) : W n * (R n) ^ 2 = (16 / a) * Real.log (W n) := by
    have h := hT₂ n
    change (s n * R n) ^ 2 = _ at h
    rwa [mul_pow, Real.sq_sqrt (hWp n).le] at h
  have hP : Tendsto (fun n ↦ W n * R n ^ 2) atTop atTop :=
    ((Real.tendsto_log_atTop.comp hWidth).const_mul_atTop (by positivity : 0 < 16 / a)).congr
      fun n ↦ (hRsq n).symm
  have hT₁ : ∀ᶠ n in atTop, 1 ≤ s n * R n := hTL.eventually_ge_atTop 1
  have hZ (n : ℕ) : 0 < Z n := integral_pos_of_measurable_pos volume
    (measurable_openPathFlatGaussianWeight r (m n))
    (integrable_openPathFlatGaussianWeight (by norm_num [r]) (by norm_num [r]) (m n)) (fun _ ↦ Real.exp_pos _)
  obtain ⟨K, hK, A, hA, ρ, hρ, hρ₁, hShell⟩ := exists_scaledOpenKernelHomogeneousDensity_between_cubes_le
  obtain ⟨J, hJ, hOuter⟩ := exists_scaledOpenKernelHomogeneousDensity_outerIntegral_le
  have hPad : ∀ᶠ n in atTop, 2 * K * M n ≤ a * W n * R n / 16 := by
    have h := hMP.const_mul (2 * K)
    rw [mul_zero] at h
    filter_upwards [h.eventually (Iio_mem_nhds (by positivity : 0 < a / 16))] with n hn
    have h' : (2 * K * M n) / (W n * R n) ≤ a / 16 := by
      change (2 * K) * (M n / (W n * R n)) < a / 16 at hn
      simpa only [mul_div_assoc] using hn.le
    exact ((div_le_iff₀ (mul_pos (hWp n) (hR n))).mp h').trans_eq (by ring)
  have hPerturb : ∀ᶠ n in atTop,
      765000 * δ n / (W n * R n ^ 2) + 4 * A * δ n * M n + 2 * B / (s n * R n) ≤ a / 16 := by
    have h₁ := (hδL.const_mul (765000 : ℝ)).mul (tendsto_inv_atTop_zero.comp hP)
    have h₂ := hDM.const_mul (4 * A)
    have h₃ := (tendsto_inv_atTop_zero.comp hTL).const_mul (2 * B)
    have h : Tendsto (fun n ↦ 765000 * δ n / (W n * R n ^ 2) + 4 * A * δ n * M n +
        2 * B / (s n * R n)) atTop (𝓝 0) := by
      simpa only [mul_zero, add_zero, div_eq_mul_inv, mul_assoc, Function.comp_def, M, s, R, T, r] using (h₁.add h₂).add h₃
    exact (h.eventually (Iio_mem_nhds (by positivity : 0 < a / 16))).mono fun _ hn ↦ hn.le
  have hNear : ∀ᶠ n in atTop, ‖z n‖ ^ 2 ≤ 21 / 50 ∧ δ n ≤ 1 / 16 := by
    filter_upwards [hδL.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 50))] with n hn
    change δ n < 1 / 50 at hn
    have h := le_abs_self (‖z n‖ ^ 2 - r)
    change _ ≤ δ n at h
    constructor
    · unfold r at h
      linarith only [h, hn]
    · linarith only [hn]
  have hGap : ∀ᶠ n in atTop, 76516 ≤ (C / 2) * s n :=
    (hSL.const_mul_atTop (half_pos hC)).eventually_ge_atTop _
  have hGap' : ∀ᶠ n in atTop, 76516 ≤ (C / 4) * Real.sqrt (W n / 8) := by
    have h := (hWidth.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 8)).congr
      (fun n ↦ show (1 / 8) * W n = W n / 8 by ring)
    exact ((Real.tendsto_sqrt_atTop.comp h).const_mul_atTop (by positivity : 0 < C / 4)).eventually_ge_atTop _
  have hE (n : ℕ) : e n = (W n ^ 2)⁻¹ := by
    unfold e
    rw [show a * W n * (R n) ^ 2 / 8 = 2 * Real.log (W n) by
      rw [mul_assoc, hRsq]; field_simp [ha.ne']; ring]
    rw [Real.exp_neg, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.exp_nat_mul, Real.exp_log (hWp n)]
  have hEL : Tendsto e atTop (𝓝 0) :=
    (tendsto_inv_atTop_zero.comp (tendsto_atTop_mono
      (fun n ↦ le_self_pow₀ (hW₁ n) (by norm_num : (2 : ℕ) ≠ 0)) hWidth)).congr
      (fun n ↦ (hE n).symm)
  have hNum : Tendsto (fun n ↦ 2 * M n * e n) atTop (𝓝 0) := by
    have h := hMW.const_mul (2 : ℝ)
    rw [mul_zero] at h
    refine squeeze_zero (fun n ↦ by positivity) (fun n ↦ ?_) h
    rw [hE]
    have hn := (inv_le_inv₀ (pow_pos (hWp n) 2) (hWp n)).mpr (le_self_pow₀ (hW₁ n) (by norm_num))
    exact (mul_le_mul_of_nonneg_left hn (by positivity : 0 ≤ 2 * M n)).trans_eq (by ring)
  have hGeo : Tendsto (fun n ↦ 2 * M n * e n / (1 - e n)) atTop (𝓝 0) := by
    have hD : Tendsto (fun n ↦ 1 - e n) atTop (𝓝 1) := by
      simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub hEL
    change Tendsto ((fun n ↦ 2 * M n * e n) / (fun n ↦ 1 - e n)) atTop (𝓝 0)
    simpa only [zero_div] using hNum.div hD one_ne_zero
  let F (n : ℕ) := J * M n - (C / 16) * W n * ρ ^ 2 + 3 * W n * δ n + 8 * B ^ 2 / C
  have hFar : Tendsto (fun n ↦ Real.exp (F n)) atTop (𝓝 0) := by
    let c := C / 32 * ρ ^ 2
    have hc : 0 < c := by unfold c; positivity
    have h := ((hMW.const_mul J).add (hδL.const_mul (3 : ℝ))).add
      ((tendsto_inv_atTop_zero.comp hWidth).const_mul (8 * B ^ 2 / C))
    simp only [mul_zero, add_zero] at h
    apply Real.tendsto_exp_atBot.comp
    refine tendsto_atBot_mono' _ ?_ (tendsto_neg_atTop_atBot.comp (hWidth.const_mul_atTop hc))
    filter_upwards [h.eventually (Iio_mem_nhds hc)] with n hn
    change J * (M n / W n) + 3 * δ n + (8 * B ^ 2 / C) * (W n)⁻¹ < c at hn
    have hh := mul_le_mul_of_nonneg_right hn.le (hWp n).le
    have hEq : (J * (M n / W n) + 3 * δ n + (8 * B ^ 2 / C) * (W n)⁻¹) * W n =
        J * M n + 3 * W n * δ n + 8 * B ^ 2 / C := by field_simp [(hWp n).ne']
    rw [hEq] at hh
    change F n ≤ -(c * W n)
    unfold F c at *
    linarith only [hh, show C / 16 * W n * ρ ^ 2 = 2 * (C / 32 * ρ ^ 2 * W n) by ring]
  have hSum := hGeo.add hFar
  rw [add_zero] at hSum
  refine squeeze_zero' (Eventually.of_forall fun n ↦ div_nonneg
    (integral_nonneg fun x ↦ (scaledOpenKernelHomogeneousDensity_pos (w n) (z n) x).le) (hZ n).le) ?_ hSum
  filter_upwards [hw.eventually_ge_atTop 100, hNear, hRL.eventually (Iio_mem_nhds hρ), hT₁, hPad, hRadius, hPerturb,
    hGap, hGap', hSL.eventually_ge_atTop (16 * B / C)] with n hwn hq hRρ hRad hPad' hRad' hPert hGapn hGapn' hBig
  let V := openPathIncrementCube (m n) (s n * ρ)
  have hV : MeasurableSet V := measurableSet_openPathIncrementCube _ _
  have hSub : U n ⊆ V := fun x hx ↦ mem_openPathIncrementCube.mpr fun i ↦
    (mem_openPathIncrementCube.mp hx i).trans (mul_le_mul_of_nonneg_left hRρ.le (hs n).le)
  have hf := integrable_scaledOpenKernelHomogeneousDensity (n := m n) (w n) (z n)
  have hN := hShell (n := m n) hwn (z n) hq.1 (hR n) hRρ.le hRad hPad' hB hRad' hPert hGapn
  have hO := hOuter (n := m n) hwn (z n) hq.2 hB hRad' hBig hρ.le hρ₁ hGapn'
  have hO' : (∫ x in Vᶜ, f n x) / Z n ≤ Real.exp (F n) := hO
  have hN' : (∫ x in (U n)ᶜ ∩ V, f n x) / Z n ≤ 2 * M n * e n / (1 - e n) :=
    (div_le_iff₀ (hZ n)).mpr (by simpa only [inter_comm] using hN)
  change (∫ x in (U n)ᶜ, f n x) / Z n ≤ _
  rw [← integral_add_compl (μ := volume.restrict (U n)ᶜ) hV hf.integrableOn, Measure.restrict_restrict hV,
    Measure.restrict_restrict hV.compl, inter_comm V, inter_comm Vᶜ,
    inter_eq_right.mpr (compl_subset_compl.mpr hSub), add_div]
  exact add_le_add hN' hO'

theorem tendsto_scaledOpenKernelHomogeneousDensity_nearTwoFifths_tail
    (m w : ℕ → ℕ) (hw : Tendsto w atTop atTop) (z : ℕ → ℂ)
    (hScale : Tendsto (fun n ↦ ((m n + 1 : ℕ) : ℝ) * Real.log ((w n + 2 : ℕ) : ℝ) /
      Real.sqrt ((w n + 2 : ℕ) : ℝ)) atTop (𝓝 0))
    {B : ℝ} (hB : 0 ≤ B)
    (hRadius : ∀ᶠ n in atTop, Real.sqrt ((w n + 2 : ℕ) : ℝ) * |‖z n‖ ^ 2 - 2 / 5| ≤ B) :
    let W (n : ℕ) : ℝ := (w n + 2 : ℕ)
    let T (n : ℕ) := Real.sqrt (W n) * openPathGaussianShellCutoff (2 / 5) (W n)
    let Z (n : ℕ) := ∫ x : Fin (m n + 1) → ℝ, openPathFlatGaussianWeight (2 / 5) x
    Tendsto (fun n ↦ (∫ x in (openPathIncrementCube (m n) (T n))ᶜ,
      scaledOpenKernelHomogeneousDensity (w n) (z n) x) / Z n) atTop (𝓝 0) := by
  let W (n : ℕ) : ℝ := (w n + 2 : ℕ)
  let δ (n : ℕ) := |‖z n‖ ^ 2 - (2 / 5 : ℝ)|
  have hW (n : ℕ) : 2 ≤ W n := by unfold W; push_cast; linarith only [Nat.cast_nonneg (α := ℝ) (w n)]
  have hWidth : Tendsto W atTop atTop := tendsto_natCast_atTop_atTop.comp
    (tendsto_atTop_mono (fun n ↦ Nat.le_add_right (w n) 2) hw)
  obtain ⟨_, _, _, _, _, _, _, hMS, _, _, _, _⟩ :=
    openKernelNearTwoFifths_widthCutoff_limits m W hW hWidth hScale δ (fun _ ↦ abs_nonneg _) hRadius
  exact tendsto_scaledOpenKernelHomogeneousDensity_nearTwoFifths_tail_of_sqrtWidth m w hw z hMS hB hRadius

end NHBandPoisson
