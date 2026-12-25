module

public import NHBandPoisson.OpenKernelTwoFifthsThreeFifthsNormalizer
public import NHBandPoisson.OpenPathCompensatedThreeFifthsWidthWeighted

/-! A Gaussian expectation with bounded second moment transfers through
the centered comparison and normalization at the actual kernel density. -/

@[expose] public noncomputable section

open Filter MeasureTheory
open scoped BigOperators Topology

namespace NHBandPoisson

theorem tendsto_integral_scaledOpenPinnedKernel_of_threeFifthsWidth
    (m w : ℕ → ℕ) (hw : Tendsto w atTop atTop)
    (z : ℕ → ℂ) (hz : ∀ n, ‖z n‖ ^ 2 = 2 / 5)
    (hScale : Tendsto (fun n ↦ ((m n + 1 : ℕ) : ℝ) /
      (((w n + 2 : ℕ) : ℝ) ^ (3 / 5 : ℝ))) atTop (𝓝 0))
    (v : ℕ → ℝ) (hv : ∀ n, 0 < v n) {γ : ℝ}
    (hRel : Tendsto (fun n ↦ (((m n + 1 : ℕ) : ℝ) / ((w n + 2 : ℕ) : ℝ)) / v n) atTop (𝓝 γ))
    {K B t J l : ℝ} (hK : 0 ≤ K) (hB : 0 ≤ B) (hJ : 0 ≤ J)
    (ψ : (n : ℕ) → (Fin (m n + 1) → ℝ) → ℝ) (hψ : ∀ n, Measurable (ψ n)) (hψ₀ : ∀ n x, 0 ≤ ψ n x)
    (hψBound : ∀ᶠ n in atTop, ∀ x, ψ n x ≤
      K * Real.exp ((openPathCoercivityConstant (2 / 5) / 16) * ∑ i, |x i|))
    (hBd : ∀ n x, ψ n x / v n ≤ (B / (((m n + 1 : ℕ) : ℝ) / ((w n + 2 : ℕ) : ℝ))) *
      (Real.exp (t * scaledOpenPathEndpoint ((w n + 2 : ℕ) : ℝ) x) +
        Real.exp (-t * scaledOpenPathEndpoint ((w n + 2 : ℕ) : ℝ) x)))
    (hψ₂ : ∀ᶠ n in atTop, Integrable (fun x ↦ (ψ n x / v n) ^ 2)
      ((openPathFlatQuadraticIncrementLaw (2 / 5) 1 (m n)).map (fun x ↦ x.ofLp)))
    (hψInt : ∀ᶠ n in atTop, (∫ x, (ψ n x / v n) ^ 2
      ∂((openPathFlatQuadraticIncrementLaw (2 / 5) 1 (m n)).map (fun x ↦ x.ofLp))) ≤ J)
    (hG : Tendsto (fun n ↦ ∫ x, ψ n x / v n
      ∂((openPathFlatQuadraticIncrementLaw (2 / 5) 1 (m n)).map (fun x ↦ x.ofLp))) atTop (𝓝 l)) :
    Tendsto (fun n ↦ (∫ x, ψ n x
      ∂(scaledOpenPinnedKernelIncrementLaw (w n) (m n) (z n) : Measure (Fin (m n + 1) → ℝ))) / v n)
      atTop (𝓝 l) := by
  let q : ℝ := 2 / 5
  let W (n : ℕ) : ℝ := (w n + 2 : ℕ)
  let H (n : ℕ) := openKernelWideClippedLogPrefactor (n := m n) (w n) (z n)
  let c (n : ℕ) := openKernelThreeFifthsCenter (n := m n) (w n) (z n)
  let g (n : ℕ) := openPathFlatGaussianWeight (n := m n) q
  let d (n : ℕ) := scaledOpenPathCompensatedDensity (n := m n) q q (W n) (H n)
  let D (n : ℕ) (x : Fin (m n + 1) → ℝ) := c n * d n x
  let μ (n : ℕ) := (openPathFlatQuadraticIncrementLaw q 1 (m n)).map (fun x ↦ x.ofLp)
  let Z (n : ℕ) := ∫ x, g n x
  let χ (n : ℕ) (x : Fin (m n + 1) → ℝ) := ψ n x / v n
  have hW (n : ℕ) : 1 ≤ W n := by unfold W; push_cast; linarith only [Nat.cast_nonneg (α := ℝ) (w n)]
  have hWidth : Tendsto W atTop atTop := tendsto_natCast_atTop_atTop.comp
    (tendsto_atTop_mono (fun n ↦ Nat.le_add_right (w n) 2) hw)
  have hH (n : ℕ) : Measurable (H n) := measurable_openKernelWideClippedLogPrefactor _ _
  have hLip (n : ℕ) (x y : Fin (m n + 1) → ℝ) : |H n x - H n y| ≤ 76516 * ∑ i, |x i - y i| :=
    abs_openKernelWideClippedLogPrefactor_sub_le _ _ x y
  have hCmp := tendsto_integral_openPathCompensatedDensity_centered_sub_gaussian_mul_of_threeFifthsWidth
    (q := q) (r := q) (by norm_num [q]) (by norm_num [q]) (by norm_num [q]) (by norm_num [q])
    (by norm_num : (0 : ℝ) ≤ 76516) hB hJ m W hW hWidth hScale H χ hH hLip
    (fun n ↦ (hψ n).div_const _) (fun n x ↦ div_nonneg (hψ₀ n x) (hv n).le) hBd hψ₂ hψInt
  have hGI (n : ℕ) : Integrable (g n) :=
    integrable_openPathFlatGaussianWeight (by norm_num [q]) (by norm_num [q]) (m n)
  have hGM (n : ℕ) : Measurable (g n) := measurable_openPathFlatGaussianWeight q (m n)
  have hRead (n : ℕ) : (∫ x, χ n x ∂μ n) = (∫ x, g n x * χ n x) / Z n := by
    have h := openPathFlatQuadraticIncrementLaw_ofLp_eq_normalized_density
      (by norm_num : (0 : ℝ) ≤ 2 / 5) (by norm_num) (m n) (hGI n)
    change μ n = _ at h
    rw [h]
    exact integral_normalizedPositiveDensityLaw_eq_div volume (hGM n) (hGI n) (fun _ ↦ Real.exp_pos _) (χ n)
  have hDL : Tendsto (fun n ↦ (∫ x, D n x * χ n x) / Z n) atTop (𝓝 l) := by
    have h := hCmp.2.add hG
    rw [zero_add] at h
    refine h.congr fun n ↦ ?_
    change ((∫ x, D n x * χ n x) - (∫ x, g n x * χ n x)) / Z n + (∫ x, χ n x ∂μ n) = _
    rw [hRead, sub_div, sub_add_cancel]
  have hD : (∀ᶠ n in atTop, Integrable (fun x ↦ D n x * ψ n x)) ∧
      Tendsto (fun n ↦ ((∫ x, D n x * ψ n x) / Z n) / v n) atTop (𝓝 l) := by
    refine ⟨?_, hDL.congr fun n ↦ ?_⟩
    · filter_upwards [hCmp.1] with n hn
      have h : Integrable (fun x ↦ D n x * χ n x) := hn.1
      exact (h.mul_const (v n)).congr (ae_of_all _ fun x ↦ by
        change (D n x * (ψ n x / v n)) * v n = _
        rw [mul_assoc, div_mul_cancel₀ _ (hv n).ne'])
    · have he : (fun x ↦ D n x * χ n x) = fun x ↦ (D n x * ψ n x) / v n :=
        funext fun _ ↦ (mul_div_assoc _ _ _).symm
      rw [he, integral_div, div_right_comm]
  obtain ⟨hp, hc, hNorm⟩ := tendsto_openKernelThreeFifths_centered_normalizer m w hw z hz hScale
  exact tendsto_integral_scaledOpenPinnedKernel_centered_readout m w hw z hz hp c v (fun _ ↦ Real.exp_pos _) hv
    hc hRel hK ψ hψ hψ₀ hψBound hD hNorm

end NHBandPoisson
