module

public import NHBandPoisson.OpenKernelTwoFifthsThreeFifthsNormalizer
public import NHBandPoisson.OpenKernelTwoFifthsMomentReadout
public import NHBandPoisson.NormalizedPositiveDensityTestIntegrable

/-! A weighted density comparison transfers signed endpoint deficits
from the clipped model to the actual kernel law. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators Topology

namespace NHBandPoisson

theorem tendsto_scaledOpenPinnedKernel_endpointExpDeficit_integrable_twoFifths_of_clipped
    (m w : ℕ → ℕ) (hw : Tendsto w atTop atTop)
    (z : ℕ → ℂ) (hz : ∀ n, ‖z n‖ ^ 2 = 2 / 5)
    (hScale : Tendsto (fun n ↦ ((m n + 1 : ℕ) : ℝ) / (((w n + 2 : ℕ) : ℝ) ^ (3 / 5 : ℝ)))
      atTop (𝓝 0))
    (t : ℝ)
    (hComp :
      let W (n : ℕ) : ℝ := (w n + 2 : ℕ)
      let c (n : ℕ) := openKernelThreeFifthsCenter (n := m n) (w n) (z n)
      let D (n : ℕ) (x : Fin (m n + 1) → ℝ) := c n * scaledOpenPathCompensatedDensity (2 / 5) (2 / 5) (W n)
        (openKernelWideClippedLogPrefactor (w n) (z n)) x
      let E (n : ℕ) (x : Fin (m n + 1) → ℝ) := D n x * Real.exp (-t * scaledOpenPathEndpoint (W n) x)
      let Z (n : ℕ) := ∫ x : Fin (m n + 1) → ℝ, openPathFlatGaussianWeight (2 / 5) x
      let p (n : ℕ) : ℝ := ((m n + 1 : ℕ) : ℝ) / W n
      (∀ᶠ n in atTop, Integrable (D n) ∧ Integrable (E n)) ∧
        Tendsto (fun n ↦ ((∫ x, D n x) - ∫ x, E n x) / Z n / p n) atTop (𝓝 ((5 / 4) * (t - t ^ 2)))) :
    let W (n : ℕ) : ℝ := (w n + 2 : ℕ)
    (∀ᶠ n in atTop, Integrable (fun x ↦ Real.exp (-t * scaledOpenPathEndpoint (W n) x))
      (scaledOpenPinnedKernelIncrementLaw (w n) (m n) (z n) : Measure (Fin (m n + 1) → ℝ))) ∧
    Tendsto (fun n ↦ (1 - ∫ x, Real.exp (-t * scaledOpenPathEndpoint (W n) x)
      ∂(scaledOpenPinnedKernelIncrementLaw (w n) (m n) (z n) : Measure (Fin (m n + 1) → ℝ))) /
        (((m n + 1 : ℕ) : ℝ) / W n)) atTop (𝓝 ((5 / 4) * (t - t ^ 2))) := by
  intro W
  let q : ℝ := 2 / 5
  let a := openPathCoercivityConstant q / 16
  let p (n : ℕ) : ℝ := ((m n + 1 : ℕ) : ℝ) / W n
  let c (n : ℕ) := openKernelThreeFifthsCenter (n := m n) (w n) (z n)
  let f (n : ℕ) := scaledOpenKernelTwoFifthsDensity (n := m n) (w n) (z n)
  let d (n : ℕ) := scaledOpenPathCompensatedDensity (n := m n) q q (W n) (openKernelWideClippedLogPrefactor (w n) (z n))
  let F (n : ℕ) (x : Fin (m n + 1) → ℝ) := c n * f n x
  let D (n : ℕ) (x : Fin (m n + 1) → ℝ) := c n * d n x
  let S (n : ℕ) := scaledOpenPathEndpoint (n := m n) (W n)
  let ψ (n : ℕ) (x : Fin (m n + 1) → ℝ) := Real.exp (-t * S n x)
  let χ (n : ℕ) (x : Fin (m n + 1) → ℝ) := 1 + ψ n x
  let Z (n : ℕ) := ∫ x : Fin (m n + 1) → ℝ, openPathFlatGaussianWeight q x
  have ha : 0 < a := div_pos (openPathCoercivityConstant_pos (by norm_num [q])) (by norm_num)
  have hW (n : ℕ) : 0 < W n := by unfold W; positivity
  have hp (n : ℕ) : 0 < p n := div_pos (by positivity) (hW n)
  have hWidth : Tendsto W atTop atTop := tendsto_natCast_atTop_atTop.comp
    (tendsto_atTop_mono (fun n ↦ Nat.le_add_right (w n) 2) hw)
  have hc (n : ℕ) : 0 < c n := Real.exp_pos _
  have hFp (n : ℕ) (x : Fin (m n + 1) → ℝ) : 0 < f n x := scaledOpenKernelTwoFifthsDensity_pos _ _ _
  have hFm (n : ℕ) : Measurable (f n) := measurable_scaledOpenKernelTwoFifthsDensity _ (hz n)
  have hFI (n : ℕ) : Integrable (f n) := integrable_scaledOpenKernelTwoFifthsDensity _ (hz n)
  have hZ (n : ℕ) : 0 < Z n :=
    integral_pos_of_measurable_pos volume (measurable_openPathFlatGaussianWeight q (m n))
      (integrable_openPathFlatGaussianWeight (by norm_num [q]) (by norm_num [q]) (m n)) (fun _ ↦ Real.exp_pos _)
  have hψ (n : ℕ) : Measurable (ψ n) := by unfold ψ S scaledOpenPathEndpoint; fun_prop
  have hχ (n : ℕ) : Measurable (χ n) := (hψ n).const_add _
  have hχ₀ (n : ℕ) (x : Fin (m n + 1) → ℝ) : 0 ≤ χ n x := add_nonneg zero_le_one (Real.exp_pos _).le
  have hχBound : ∀ᶠ n in atTop, ∀ x, χ n x ≤ 2 * Real.exp (a * ∑ i, |x i|) := by
    filter_upwards [((Real.tendsto_sqrt_atTop.comp hWidth).const_mul_atTop ha).eventually_ge_atTop |t|] with n h x
    have hs := Real.sqrt_pos.mpr (hW n)
    have ht : |t| * (Real.sqrt (W n))⁻¹ ≤ a := by rw [← div_eq_mul_inv]; exact (div_le_iff₀ hs).mpr h
    have hArg : |-t * S n x| ≤ a * ∑ i, |x i| := by
      unfold S scaledOpenPathEndpoint
      rw [abs_mul, abs_neg, abs_mul, abs_of_pos (inv_pos.mpr hs), ← mul_assoc]
      exact mul_le_mul ht (Finset.abs_sum_le_sum_abs _ _) (abs_nonneg _) ha.le
    have hE := Real.exp_le_exp.mpr ((le_abs_self _).trans hArg)
    have h' : 1 ≤ Real.exp (a * ∑ i, |x i|) :=
      Real.one_le_exp (mul_nonneg ha.le (Finset.sum_nonneg fun i _ ↦ abs_nonneg (x i)))
    exact (add_le_add h' hE).trans_eq (by ring)
  obtain ⟨hRatio, hCenter, hNorm⟩ := tendsto_openKernelThreeFifths_centered_normalizer m w hw z hz hScale
  obtain ⟨hWtdI, hWtd⟩ := tendsto_scaledOpenKernelTwoFifthsDensity_sub_clipped_centered_weighted
    m w hw z hz hRatio c (fun n ↦ (hc n).le) hCenter (K := 2) (by norm_num) χ hχ hχ₀ hχBound
  have hMajorI : ∀ᶠ n in atTop, Integrable (fun x ↦ |F n x - D n x| * χ n x) := by
    filter_upwards [hWtdI] with n hn
    simpa only [F, D, ← mul_sub, abs_mul, abs_of_pos (hc n), mul_assoc] using hn.const_mul (c n)
  have hMajor : Tendsto (fun n ↦ (∫ x, |F n x - D n x| * χ n x) / Z n / p n) atTop (𝓝 0) := by
    refine hWtd.congr fun n ↦ ?_
    change c n * ((∫ x, |f n x - d n x| * χ n x) / Z n) / p n =
      (∫ x, |F n x - D n x| * χ n x) / Z n / p n
    simp_rw [F, D, ← mul_sub, abs_mul, abs_of_pos (hc n), mul_assoc]
    rw [integral_const_mul]
    ring
  have hFψ : ∀ᶠ n in atTop, Integrable (fun x ↦ F n x * ψ n x) := by
    filter_upwards [hMajorI, hComp.1] with n he hd
    have hf := (hFm n).const_mul (c n)
    refine (he.add hd.2).mono' (hf.mul (hψ n)).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
    change ‖F n x * ψ n x‖ ≤ |F n x - D n x| * χ n x + D n x * ψ n x
    have hF₀ : 0 ≤ F n x := (mul_pos (hc n) (hFp n x)).le
    have hp₀ : 0 ≤ ψ n x := (Real.exp_pos _).le
    rw [Real.norm_of_nonneg (mul_nonneg hF₀ hp₀)]
    have ht := mul_le_mul_of_nonneg_right (le_abs_self (F n x - D n x)) hp₀
    rw [sub_mul] at ht
    have hLe : ψ n x ≤ χ n x := le_add_of_nonneg_left zero_le_one
    exact ((sub_le_iff_le_add).mp ht).trans
      (add_le_add (mul_le_mul_of_nonneg_left hLe (abs_nonneg _)) le_rfl)
  refine ⟨?_, ?_⟩
  · filter_upwards [hFψ] with n hn
    unfold scaledOpenPinnedKernelIncrementLaw
    rw [openPinnedKernelIncrementLaw_map_sqrtWidth_eq_twoFifths (hz n)]
    apply (integrable_normalizedPositiveDensityLaw_iff volume (hFm n) (hFI n) (hFp n) (ψ n)).mpr
    refine (hn.div_const (c n)).congr (ae_of_all _ fun x ↦ ?_)
    change ((c n * f n x) * ψ n x) / c n = f n x * ψ n x
    field_simp [(hc n).ne']
  · have hDiff : Tendsto (fun n ↦ (((∫ x, F n x) - ∫ x, F n x * ψ n x) -
        ((∫ x, D n x) - ∫ x, D n x * ψ n x)) / Z n / p n) atTop (𝓝 0) := by
      apply tendsto_zero_iff_norm_tendsto_zero.mpr
      simp only [Real.norm_eq_abs]
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ abs_nonneg _) ?_ hMajor
      filter_upwards [hComp.1, hFψ, hMajorI] with n hd hft hM
      have hf : Integrable (F n) := (hFI n).const_mul _
      have hdI : Integrable (D n) := hd.1
      have hDψ : Integrable (fun x ↦ D n x * ψ n x) := hd.2
      have hBare : Integrable (fun x ↦ F n x - D n x) := hf.sub hdI
      have hTilt : Integrable (fun x ↦ F n x * ψ n x - D n x * ψ n x) := hft.sub hDψ
      have hSplit (x : Fin (m n + 1) → ℝ) :
          (F n x - D n x) * (1 - ψ n x) = (F n x - D n x) - (F n x * ψ n x - D n x * ψ n x) := by ring
      have he : ((∫ x, F n x) - ∫ x, F n x * ψ n x) - ((∫ x, D n x) - ∫ x, D n x * ψ n x) =
          ∫ x, (F n x - D n x) * (1 - ψ n x) := by
        simp_rw [hSplit]
        rw [integral_sub hBare hTilt, integral_sub hf hdI, integral_sub hft hDψ]
        ring
      rw [abs_div, abs_div, abs_of_pos (hp n), abs_of_pos (hZ n), he]
      apply div_le_div_of_nonneg_right _ (hp n).le
      apply div_le_div_of_nonneg_right _ (hZ n).le
      have hInt : Integrable (fun x ↦ |(F n x - D n x) * (1 - ψ n x)|) := by
        simp_rw [hSplit]
        exact (hBare.sub hTilt).abs
      exact abs_integral_le_integral_abs.trans (integral_mono hInt hM fun x ↦ by
        rw [abs_mul]
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
        unfold χ
        exact (abs_sub _ _).trans_eq (by rw [abs_one, abs_of_nonneg (Real.exp_pos _).le]))
    have hComp' : Tendsto (fun n ↦ ((∫ x, D n x) - ∫ x, D n x * ψ n x) / Z n / p n)
        atTop (𝓝 ((5 / 4) * (t - t ^ 2))) := hComp.2
    have hAll : Tendsto (fun n ↦ ((∫ x, F n x) - ∫ x, F n x * ψ n x) / Z n / p n)
        atTop (𝓝 ((5 / 4) * (t - t ^ 2))) := by
      have h := hDiff.add hComp'
      rw [zero_add] at h
      refine h.congr fun n ↦ ?_
      rw [← add_div, ← add_div, sub_add_cancel]
    have h := hAll.div hNorm one_ne_zero
    rw [div_one] at h
    refine h.congr fun n ↦ ?_
    unfold scaledOpenPinnedKernelIncrementLaw
    rw [openPinnedKernelIncrementLaw_map_sqrtWidth_eq_twoFifths (hz n)]
    change (((∫ x, F n x) - ∫ x, F n x * ψ n x) / Z n / p n) / ((∫ x, F n x) / Z n) =
      (1 - ∫ x, ψ n x ∂(normalizedPositiveDensityLaw volume (f n) (hFm n) (hFI n) (hFp n) : Measure _)) / p n
    rw [integral_normalizedPositiveDensityLaw_eq_div volume (hFm n) (hFI n) (hFp n)]
    have hZf : 0 < ∫ x, f n x := integral_pos_of_measurable_pos volume (hFm n) (hFI n) (hFp n)
    simp_rw [F, mul_assoc, integral_const_mul]
    field_simp [(hc n).ne', (hZ n).ne', (hp n).ne', hZf.ne']

end NHBandPoisson
