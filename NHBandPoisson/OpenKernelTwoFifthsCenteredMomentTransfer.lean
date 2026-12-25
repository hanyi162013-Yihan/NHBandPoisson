module

public import NHBandPoisson.OpenKernelTwoFifthsCenteredAngularError
public import NHBandPoisson.OpenKernelTwoFifthsThreeFifthsWidth

/-! The centered comparison for the actual kernel transfers weighted
compensated moments to the matrix law. -/

@[expose] public noncomputable section

open Filter MeasureTheory
open scoped BigOperators Topology

namespace NHBandPoisson

theorem tendsto_centered_integral_scaledOpenKernelTwoFifthsDensity_of_compensated
    (m w : ℕ → ℕ) (hw : Tendsto w atTop atTop)
    (z : ℕ → ℂ) (hz : ∀ n, ‖z n‖ ^ 2 = 2 / 5)
    (hRatio : Tendsto (fun n ↦ ((m n + 1 : ℕ) : ℝ) / ((w n + 2 : ℕ) : ℝ)) atTop (𝓝 0))
    (c v : ℕ → ℝ) (hc₀ : ∀ n, 0 < c n) (hv : ∀ n, 0 < v n)
    (hc : ∀ᶠ n in atTop, c n ≤ Real.exp
      ((openPathCoercivityConstant (2 / 5) / 16) * ((w n + 2 : ℕ) : ℝ)))
    {γ : ℝ}
    (hRel : Tendsto (fun n ↦ (((m n + 1 : ℕ) : ℝ) / ((w n + 2 : ℕ) : ℝ)) / v n) atTop (𝓝 γ))
    {K : ℝ} (hK : 0 ≤ K) (ψ : (n : ℕ) → (Fin (m n + 1) → ℝ) → ℝ)
    (hψ : ∀ n, Measurable (ψ n)) (hψ₀ : ∀ n x, 0 ≤ ψ n x)
    (hψBound : ∀ᶠ n in atTop, ∀ x, ψ n x ≤ K * Real.exp ((openPathCoercivityConstant (2 / 5) / 16) * ∑ i, |x i|))
    {l : ℝ}
    (hD :
      let d (n : ℕ) := scaledOpenPathCompensatedDensity (n := m n) (2 / 5) (2 / 5) ((w n + 2 : ℕ) : ℝ)
        (openKernelWideClippedLogPrefactor (w n) (z n))
      let Z (n : ℕ) := ∫ x : Fin (m n + 1) → ℝ, openPathFlatGaussianWeight (2 / 5) x
      (∀ᶠ n in atTop, Integrable (fun x ↦ (c n * d n x) * ψ n x)) ∧
        Tendsto (fun n ↦ ((∫ x, (c n * d n x) * ψ n x) / Z n) / v n) atTop (𝓝 l)) :
    let f (n : ℕ) := scaledOpenKernelTwoFifthsDensity (n := m n) (w n) (z n)
    let Z (n : ℕ) := ∫ x : Fin (m n + 1) → ℝ, openPathFlatGaussianWeight (2 / 5) x
    Tendsto (fun n ↦ ((∫ x, (c n * f n x) * ψ n x) / Z n) / v n) atTop (𝓝 l) := by
  intro f Z
  let q : ℝ := 2 / 5
  let p (n : ℕ) : ℝ := ((m n + 1 : ℕ) : ℝ) / ((w n + 2 : ℕ) : ℝ)
  let d (n : ℕ) := scaledOpenPathCompensatedDensity (n := m n) q q ((w n + 2 : ℕ) : ℝ)
    (openKernelWideClippedLogPrefactor (w n) (z n))
  let F (n : ℕ) (x : Fin (m n + 1) → ℝ) := c n * f n x
  let D (n : ℕ) (x : Fin (m n + 1) → ℝ) := c n * d n x
  have hp (n : ℕ) : 0 < p n := by unfold p; positivity
  have hZ (n : ℕ) : 0 < Z n := integral_pos_of_measurable_pos volume (measurable_openPathFlatGaussianWeight q (m n))
    (integrable_openPathFlatGaussianWeight (by norm_num [q]) (by norm_num [q]) (m n)) (fun _ ↦ Real.exp_pos _)
  have hDef : (∀ᶠ n in atTop, Integrable (fun x ↦ D n x * ψ n x)) ∧
      Tendsto (fun n ↦ ((∫ x, D n x * ψ n x) / Z n) / v n) atTop (𝓝 l) := hD
  obtain ⟨hWtI, hWt⟩ := tendsto_scaledOpenKernelTwoFifthsDensity_sub_clipped_centered_weighted
    m w hw z hz hRatio c (fun n ↦ (hc₀ n).le) hc hK ψ hψ hψ₀ hψBound
  have hWI : ∀ᶠ n in atTop, Integrable (fun x ↦ |F n x - D n x| * ψ n x) := by
    filter_upwards [hWtI] with n hn
    simpa only [F, D, ← mul_sub, abs_mul, abs_of_pos (hc₀ n), mul_assoc] using hn.const_mul (c n)
  have hW : Tendsto (fun n ↦ ((∫ x, |F n x - D n x| * ψ n x) / Z n) / v n) atTop (𝓝 0) := by
    have h := hWt.mul hRel
    rw [zero_mul] at h
    refine h.congr fun n ↦ ?_
    change (c n * ((∫ x, |f n x - d n x| * ψ n x) / Z n) / p n) * (p n / v n) =
      ((∫ x, |F n x - D n x| * ψ n x) / Z n) / v n
    simp_rw [F, D, ← mul_sub, abs_mul, abs_of_pos (hc₀ n), mul_assoc]
    rw [integral_const_mul]
    field_simp [(hp n).ne', (hZ n).ne', (hv n).ne']
  have hFI : ∀ᶠ n in atTop, Integrable (fun x ↦ F n x * ψ n x) := by
    filter_upwards [hWI, hDef.1] with n he hd
    have hf := (measurable_scaledOpenKernelTwoFifthsDensity (n := m n) (w n) (hz n)).const_mul (c n)
    refine (he.add hd).mono' (hf.mul (hψ n)).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
    change ‖F n x * ψ n x‖ ≤ |F n x - D n x| * ψ n x + D n x * ψ n x
    have hF₀ : 0 ≤ F n x := (mul_pos (hc₀ n) (scaledOpenKernelTwoFifthsDensity_pos _ _ x)).le
    rw [Real.norm_of_nonneg (mul_nonneg hF₀ (hψ₀ n x))]
    have h := mul_le_mul_of_nonneg_right (le_abs_self (F n x - D n x)) (hψ₀ n x)
    rw [sub_mul] at h
    exact (sub_le_iff_le_add).mp h
  have hDiff : Tendsto (fun n ↦ (∫ x, F n x * ψ n x) / Z n / v n -
      (∫ x, D n x * ψ n x) / Z n / v n) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simp only [Real.norm_eq_abs]
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ abs_nonneg _) ?_ hW
    filter_upwards [hFI, hDef.1] with n hf hd
    rw [← sub_div, ← sub_div, abs_div, abs_div, abs_of_pos (hv n), abs_of_pos (hZ n)]
    have he : (∫ x, F n x * ψ n x) - (∫ x, D n x * ψ n x) = ∫ x, (F n x - D n x) * ψ n x := by
      simp_rw [sub_mul]
      exact (integral_sub hf hd).symm
    rw [he]
    apply div_le_div_of_nonneg_right _ (hv n).le
    apply div_le_div_of_nonneg_right _ (hZ n).le
    have hA := abs_integral_le_integral_abs (f := fun x ↦ (F n x - D n x) * ψ n x) (μ := volume)
    have hMul (x : Fin (m n + 1) → ℝ) : |(F n x - D n x) * ψ n x| = |F n x - D n x| * ψ n x := by
      rw [abs_mul, abs_of_nonneg (hψ₀ n x)]
    simpa only [hMul] using hA
  simpa only [zero_add, sub_add_cancel] using hDiff.add hDef.2

theorem tendsto_integral_scaledOpenPinnedKernel_centered_readout
    (m w : ℕ → ℕ) (hw : Tendsto w atTop atTop)
    (z : ℕ → ℂ) (hz : ∀ n, ‖z n‖ ^ 2 = 2 / 5)
    (hRatio : Tendsto (fun n ↦ ((m n + 1 : ℕ) : ℝ) / ((w n + 2 : ℕ) : ℝ)) atTop (𝓝 0))
    (c v : ℕ → ℝ) (hc₀ : ∀ n, 0 < c n) (hv : ∀ n, 0 < v n)
    (hc : ∀ᶠ n in atTop, c n ≤ Real.exp
      ((openPathCoercivityConstant (2 / 5) / 16) * ((w n + 2 : ℕ) : ℝ)))
    {γ : ℝ}
    (hRel : Tendsto (fun n ↦ (((m n + 1 : ℕ) : ℝ) / ((w n + 2 : ℕ) : ℝ)) / v n) atTop (𝓝 γ))
    {K : ℝ} (hK : 0 ≤ K) (ψ : (n : ℕ) → (Fin (m n + 1) → ℝ) → ℝ)
    (hψ : ∀ n, Measurable (ψ n)) (hψ₀ : ∀ n x, 0 ≤ ψ n x)
    (hψBound : ∀ᶠ n in atTop, ∀ x, ψ n x ≤ K * Real.exp ((openPathCoercivityConstant (2 / 5) / 16) * ∑ i, |x i|))
    {l : ℝ}
    (hD :
      let d (n : ℕ) := scaledOpenPathCompensatedDensity (n := m n) (2 / 5) (2 / 5) ((w n + 2 : ℕ) : ℝ)
        (openKernelWideClippedLogPrefactor (w n) (z n))
      let Z (n : ℕ) := ∫ x : Fin (m n + 1) → ℝ, openPathFlatGaussianWeight (2 / 5) x
      (∀ᶠ n in atTop, Integrable (fun x ↦ (c n * d n x) * ψ n x)) ∧
        Tendsto (fun n ↦ ((∫ x, (c n * d n x) * ψ n x) / Z n) / v n) atTop (𝓝 l))
    (hNorm : Tendsto (fun n ↦ (∫ x, c n * scaledOpenKernelTwoFifthsDensity (n := m n) (w n) (z n) x) /
      (∫ x : Fin (m n + 1) → ℝ, openPathFlatGaussianWeight (2 / 5) x)) atTop (𝓝 1)) :
    Tendsto (fun n ↦ (∫ x, ψ n x
      ∂(scaledOpenPinnedKernelIncrementLaw (w n) (m n) (z n) : Measure (Fin (m n + 1) → ℝ))) / v n)
      atTop (𝓝 l) := by
  have hA := tendsto_centered_integral_scaledOpenKernelTwoFifthsDensity_of_compensated
    m w hw z hz hRatio c v hc₀ hv hc hRel hK ψ hψ hψ₀ hψBound hD
  have h := hA.div hNorm one_ne_zero
  rw [div_one] at h
  refine h.congr fun n ↦ ?_
  let f := scaledOpenKernelTwoFifthsDensity (n := m n) (w n) (z n)
  let g := openPathFlatGaussianWeight (n := m n) (2 / 5)
  let Z := ∫ x, g x
  have hZ : 0 < Z := integral_pos_of_measurable_pos volume (measurable_openPathFlatGaussianWeight _ _)
    (integrable_openPathFlatGaussianWeight (by norm_num) (by norm_num) _) (fun _ ↦ Real.exp_pos _)
  have hF := integrable_scaledOpenKernelTwoFifthsDensity (n := m n) (w n) (hz n)
  have hFm := measurable_scaledOpenKernelTwoFifthsDensity (n := m n) (w n) (hz n)
  have hP (x : Fin (m n + 1) → ℝ) : 0 < f x := scaledOpenKernelTwoFifthsDensity_pos _ _ _
  have hZf : 0 < ∫ x, f x := integral_pos_of_measurable_pos volume hFm hF hP
  unfold scaledOpenPinnedKernelIncrementLaw
  rw [openPinnedKernelIncrementLaw_map_sqrtWidth_eq_twoFifths (hz n)]
  change (((∫ x, (c n * f x) * ψ n x) / Z) / v n) / ((∫ x, c n * f x) / Z) =
    (∫ x, ψ n x ∂(normalizedPositiveDensityLaw volume f hFm hF hP : Measure _)) / v n
  rw [integral_normalizedPositiveDensityLaw_eq_div volume hFm hF hP]
  change _ = ((∫ x, f x * ψ n x) / ∫ x, f x) / v n
  simp_rw [mul_assoc, integral_const_mul]
  field_simp [(hc₀ n).ne', (hv n).ne', hZ.ne', hZf.ne']

end NHBandPoisson
