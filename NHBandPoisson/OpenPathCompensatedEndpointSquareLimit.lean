module

public import NHBandPoisson.OpenPathCompensatedEndpointSquareLocal
public import NHBandPoisson.OpenPathFlatEndpointSquareTail

/-! Under the Gaussian shell width condition, the scaled endpoint square
inside the central cube has the limiting Gaussian second moment. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators Matrix Topology

namespace NHBandPoisson

theorem tendsto_setIntegral_openPathCompensatedDensity_mul_endpointSquare
    {q r L : ℝ} (hq : 0 ≤ q) (hq' : q < 2 / 3) (hr : 0 ≤ r) (hr' : r ≤ 2 / 3) (hL : 0 ≤ L)
    (k : ℕ → ℕ) (hk : Tendsto k atTop atTop) (W : ℕ → ℝ) (hW : ∀ n, 1 ≤ W n)
    (hWidth : Tendsto W atTop atTop)
    (hScale : Tendsto (fun n ↦ ((k n + 1 : ℕ) : ℝ) * Real.sqrt (Real.log (W n) / W n)) atTop (𝓝 0))
    (H : (n : ℕ) → (Fin (k n + 1) → ℝ) → ℝ) (hH : ∀ n, Measurable (H n))
    (hLip : ∀ n y, |H n y - H n 0| ≤ L * ∑ i, |y i|) :
    let f (n : ℕ) := scaledOpenPathCompensatedDensity q r (W n) (H n)
    let Z (n : ℕ) := ∫ x : Fin (k n + 1) → ℝ, openPathFlatGaussianWeight q x
    let U (n : ℕ) := openPathIncrementCube (k n) (Real.sqrt (W n) * openPathGaussianShellCutoff q (W n))
    (∀ᶠ n in atTop, IntegrableOn (fun x ↦ f n x * openPathScaledEndpointSquare x) (U n)) ∧
      Tendsto (fun n ↦ (∫ x in U n, f n x * openPathScaledEndpointSquare x) / Z n)
        atTop (𝓝 (3 / (2 * (1 - q)))) := by
  intro f Z U
  let a := 2 * (1 - q) / 9
  let g (n : ℕ) := openPathFlatGaussianWeight (n := k n) q
  let Φ (n : ℕ) := openPathScaledEndpointSquare (n := k n)
  let M (n : ℕ) : ℝ := (k n + 1 : ℕ)
  let R (n : ℕ) := openPathGaussianShellCutoff q (W n)
  let D (n : ℕ) := (openPathFlatEndpointVariance q 1 (k n) : ℝ) / M n
  let d := 3 / (2 * (1 - q))
  have hq₁ : q < 1 := by linarith only [hq']
  have hr₁ : r ≤ 1 := by linarith only [hr']
  have ha : 0 < a := by unfold a; positivity [sub_pos.mpr hq₁]
  obtain ⟨hRn, hRsq, hRad, hRlim, hMR, hMdiv⟩ :=
    openPathGaussianShellCutoff_limits hq hq₁ k W hW hWidth hScale
  obtain ⟨A, hA, hCubic⟩ := exists_openPathCompensatedEnergy_cubic_error_sumSquares
  let b (n : ℕ) := openPathLocalPrecisionDecrease q A L (R n)
  let C := openPathLocalGaussianLoss q A L
  let B (n : ℕ) := Real.exp (C * M n * R n) / (1 - b n) - 1
  have hD : Tendsto D atTop (𝓝 d) := tendsto_openPathFlatEndpointVariance_div_length hq hq₁ k hk
  have hb : Tendsto b atTop (𝓝 0) := by
    have h := hRlim.const_mul ((2 * A + L) / a)
    rw [mul_zero] at h
    exact h.congr fun _ ↦ rfl
  have hB : Tendsto B atTop (𝓝 0) := by
    have hExp := (Real.continuous_exp.tendsto 0).comp (show Tendsto (fun n ↦ C * M n * R n) atTop (𝓝 0) from by
      simpa only [mul_zero, mul_assoc] using hMR.const_mul C)
    have hDen := (tendsto_const_nhds (x := (1 : ℝ))).sub hb
    have h := ((show Tendsto (fun n ↦ Real.exp (C * M n * R n)) atTop (𝓝 1) from by
      simpa only [Function.comp_def, Real.exp_zero] using hExp).div
        (show Tendsto (fun n ↦ 1 - b n) atTop (𝓝 1) from by simpa only [sub_zero] using hDen)
        one_ne_zero).sub_const 1
    rw [div_one, sub_self] at h
    exact h.congr fun _ ↦ rfl
  have hZ (n : ℕ) : 0 < Z n :=
    integral_pos_of_measurable_pos volume (measurable_openPathFlatGaussianWeight q (k n))
      (integrable_openPathFlatGaussianWeight hq hq₁ (k n)) (fun _ ↦ Real.exp_pos _)
  have hG (n : ℕ) : Integrable (fun x ↦ g n x * Φ n x) ∧
      (∫ x, g n x * Φ n x) = Z n * D n := integral_openPathFlatGaussianWeight_mul_endpointSquare hq hq₁ (k n)
  have hLocal : ∀ᶠ n in atTop,
      IntegrableOn (fun x ↦ f n x * Φ n x) (U n) ∧
        (∫ x in U n, |f n x - g n x| * Φ n x) ≤ B n * (Z n * D n) := by
    filter_upwards [hRad, hRlim.eventually (Iio_mem_nhds zero_lt_one),
      hb.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with n hRadn hR₁ hbn
    have h := setIntegral_abs_scaledOpenPathCompensatedDensity_sub_gaussian_mul_endpointSquare_le
      hq hq₁ (zero_lt_one.trans_le (hW n)) hL hA.le (hRn n) hRadn (hH n) (hLip n)
      (hCubic q r (R n) ⟨hq, hq₁.le⟩ ⟨hr, hr₁⟩ (hRn n) hR₁.le) hbn.le
    change IntegrableOn (fun x ↦ f n x * Φ n x) (U n) ∧
      (∫ x in U n, |f n x - g n x| * Φ n x) ≤ B n * (∫ x, g n x * Φ n x) at h
    rwa [(hG n).2] at h
  have hOut (n : ℕ) : (∫ x in (U n)ᶜ, g n x * Φ n x) / Z n ≤
      2 * (M n / W n) + 3 * (D n) ^ 2 / W n := by
    have hWp := zero_lt_one.trans_le (hW n)
    have hT : 0 ≤ Real.sqrt (W n) * R n := mul_nonneg (Real.sqrt_nonneg _) (hRn n)
    have h := setIntegral_openPathFlatGaussianWeight_cube_compl_mul_endpointSquare_le hq hq₁ hT hWp (k n)
    have hs : a * (Real.sqrt (W n) * R n) ^ 2 / 4 = 4 * Real.log (W n) := by
      rw [mul_pow, Real.sq_sqrt hWp.le, hRsq]
      change a * (16 / a * Real.log (W n)) / 4 = _
      field_simp [ha.ne']
      ring
    have hE : Real.exp (-(4 * Real.log (W n))) ≤ ((W n) ^ 2)⁻¹ := by
      calc
        _ ≤ Real.exp (-(2 * Real.log (W n))) :=
          Real.exp_le_exp.mpr (by linarith only [Real.log_nonneg (hW n)])
        _ = _ := by
          rw [Real.exp_neg, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.exp_nat_mul, Real.exp_log hWp]
    change (∫ x in (U n)ᶜ, g n x * Φ n x) ≤
      (2 * M n * W n * Real.exp (-(a * (Real.sqrt (W n) * R n) ^ 2 / 4)) +
        3 * (D n) ^ 2 / W n) * Z n at h
    rw [hs] at h
    have hCoeff : 2 * M n * W n * ((W n) ^ 2)⁻¹ = 2 * (M n / W n) := by
      field_simp [hWp.ne']
    rw [← hCoeff]
    exact (div_le_iff₀ (hZ n)).mpr (h.trans (mul_le_mul_of_nonneg_right (add_le_add
      (mul_le_mul_of_nonneg_left hE (by positivity : 0 ≤ 2 * M n * W n)) le_rfl) (hZ n).le))
  refine ⟨hLocal.mono fun _ hn ↦ hn.1, ?_⟩
  have hT := (hB.mul hD).add ((hMdiv.const_mul (2 : ℝ)).add
    (((hD.pow 2).const_mul (3 : ℝ)).mul (tendsto_inv_atTop_zero.comp hWidth)))
  have hT₀ : Tendsto (fun n ↦ B n * D n + (2 * (M n / W n) + 3 * (D n) ^ 2 / W n)) atTop (𝓝 0) := by
    simpa only [zero_mul, mul_zero, add_zero, div_eq_mul_inv, Function.comp_apply] using hT
  have hDist : Tendsto (fun n ↦ ((∫ x in U n, f n x * Φ n x) / Z n) - D n) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simp only [Real.norm_eq_abs]
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ abs_nonneg _) ?_ hT₀
    filter_upwards [hLocal] with n hn
    have hU : MeasurableSet (U n) := measurableSet_openPathIncrementCube _ _
    have hSub : (∫ x in U n, f n x * Φ n x) - (∫ x in U n, g n x * Φ n x) =
        ∫ x in U n, (f n x - g n x) * Φ n x := by
      simp_rw [sub_mul]
      exact (integral_sub hn.1 (hG n).1.integrableOn).symm
    have hAbs := abs_integral_le_integral_abs (μ := volume.restrict (U n))
      (f := fun x ↦ (f n x - g n x) * Φ n x)
    change |∫ x in U n, (f n x - g n x) * Φ n x| ≤
      ∫ x in U n, |(f n x - g n x) * Φ n x| at hAbs
    have hAbsMul (x : Fin (k n + 1) → ℝ) :
        |(f n x - g n x) * Φ n x| = |f n x - g n x| * Φ n x := by
      rw [abs_mul, abs_of_nonneg (openPathScaledEndpointSquare_nonneg x)]
    simp_rw [hAbsMul] at hAbs
    rw [← hSub] at hAbs
    have hSplit := integral_add_compl hU (hG n).1
    change (∫ x in U n, g n x * Φ n x) + (∫ x in (U n)ᶜ, g n x * Φ n x) =
      ∫ x, g n x * Φ n x at hSplit
    rw [(hG n).2] at hSplit
    have hEq : (∫ x in U n, f n x * Φ n x) / Z n - D n =
        ((∫ x in U n, f n x * Φ n x) - (∫ x in U n, g n x * Φ n x) -
          (∫ x in (U n)ᶜ, g n x * Φ n x)) / Z n := by
      rw [sub_sub, hSplit, mul_comm (Z n), sub_div, mul_div_cancel_right₀ _ (hZ n).ne']
    rw [hEq, abs_div, abs_of_pos (hZ n)]
    have hNonneg : 0 ≤ ∫ x in (U n)ᶜ, g n x * Φ n x :=
      integral_nonneg fun _ ↦ mul_nonneg (Real.exp_pos _).le (openPathScaledEndpointSquare_nonneg _)
    have hAbs' := (abs_sub ((∫ x in U n, f n x * Φ n x) - (∫ x in U n, g n x * Φ n x))
      (∫ x in (U n)ᶜ, g n x * Φ n x)).trans (add_le_add (hAbs.trans hn.2) (abs_of_nonneg hNonneg).le)
    have h := div_le_div_of_nonneg_right hAbs' (hZ n).le
    have hCoeff : B n * (Z n * D n) / Z n = B n * D n := by
      rw [mul_comm (Z n) (D n), ← mul_assoc, mul_div_cancel_right₀ _ (hZ n).ne']
    rw [add_div, hCoeff] at h
    exact h.trans (add_le_add le_rfl (hOut n))
  simpa only [zero_add, sub_add_cancel] using hDist.add hD

end NHBandPoisson
