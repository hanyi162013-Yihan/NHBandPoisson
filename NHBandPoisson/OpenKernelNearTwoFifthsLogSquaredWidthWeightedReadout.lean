module

public import NHBandPoisson.OpenKernelNearTwoFifthsLogSquaredWidth
public import NHBandPoisson.OpenKernelNearTwoFifthsLogSquaredWidthEndpointTail
public import NHBandPoisson.OpenKernelNearTwoFifthsEndpointTests

/-! Unbounded tests dominated by fixed endpoint exponentials transfer
through the centered comparison and normalization. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators Matrix Topology

namespace NHBandPoisson

theorem tendsto_integral_scaledOpenPinnedKernel_nearTwoFifths_of_logSquaredWidth
    (m w : ℕ → ℕ) (hm : Tendsto m atTop atTop) (hw : Tendsto w atTop atTop) (z : ℕ → ℂ)
    (hScale : Tendsto (fun n ↦ ((m n + 1 : ℕ) : ℝ) * Real.log ((w n + 2 : ℕ) : ℝ) ^ 2 /
      ((w n + 2 : ℕ) : ℝ)) atTop (𝓝 0))
    {B : ℝ} (hB : 0 ≤ B)
    (hRadius : ∀ᶠ n in atTop, Real.sqrt ((w n + 2 : ℕ) : ℝ) * |‖z n‖ ^ 2 - 2 / 5| ≤ B)
    (χ : (n : ℕ) → (Fin (m n + 1) → ℝ) → ℝ)
    (hχ : ∀ n, Measurable (χ n)) (hχ₀ : ∀ n x, 0 ≤ χ n x)
    {K t J : ℝ} (_hK : 0 ≤ K)
    (hBound : ∀ᶠ n in atTop, ∀ x,
      let W : ℝ := (w n + 2 : ℕ)
      let S := scaledOpenPathEndpoint W x
      let p := ((m n + 1 : ℕ) : ℝ) / W
      χ n x ≤ (K / p) * (Real.exp (t * S) + Real.exp (-t * S)))
    (hWeight : ∀ᶠ n in atTop,
      let v := openKernelBoundaryTiltVector (m n) ((w n + 2 : ℕ) : ℝ) (‖z n‖ ^ 2)
      let μ := (openPathFlatQuadraticIncrementLaw (2 / 5) 1 (m n)).map (fun x ↦ x.ofLp)
      let ψ (x : Fin (m n + 1) → ℝ) := Real.exp (v ⬝ᵥ x) * χ n x
      Integrable (fun x ↦ ψ x ^ 2) μ ∧ (∫ x, ψ x ^ 2 ∂μ) ≤ J)
    {l : ℝ}
    (hG : Tendsto (fun n ↦ ∫ x, χ n x
      ∂(openPathFlatLinearTiltedIncrementLaw (q := 2 / 5) (by norm_num) (by norm_num)
          (openKernelBoundaryTiltVector (m n) ((w n + 2 : ℕ) : ℝ) (‖z n‖ ^ 2)) :
        Measure (Fin (m n + 1) → ℝ))) atTop (𝓝 l)) :
    (∀ᶠ n in atTop, Integrable (χ n)
        (scaledOpenPinnedKernelIncrementLaw (w n) (m n) (z n) : Measure (Fin (m n + 1) → ℝ))) ∧
      Tendsto (fun n ↦ ∫ x, χ n x
        ∂(scaledOpenPinnedKernelIncrementLaw (w n) (m n) (z n) : Measure (Fin (m n + 1) → ℝ)))
        atTop (𝓝 l) := by
  let W (n : ℕ) : ℝ := (w n + 2 : ℕ)
  let c (n : ℕ) := openKernelLogSquaredWidthCenter (m n) (w n) (z n)
  let f (n : ℕ) := scaledOpenKernelHomogeneousDensity (n := m n) (w n) (z n)
  let F (n : ℕ) (x : Fin (m n + 1) → ℝ) := c n * f n x
  let P (n : ℕ) (x : Fin (m n + 1) → ℝ) := F n x * Real.exp (t * scaledOpenPathEndpoint (W n) x)
  let N (n : ℕ) (x : Fin (m n + 1) → ℝ) := F n x * Real.exp (-t * scaledOpenPathEndpoint (W n) x)
  let T (n : ℕ) := openPathLogCubeCutoff (W n)
  let U (n : ℕ) := openPathIncrementCube (m n) (T n)
  let Z (n : ℕ) := ∫ x : Fin (m n + 1) → ℝ, openPathFlatGaussianWeight (2 / 5) x
  let p (n : ℕ) : ℝ := ((m n + 1 : ℕ) : ℝ) / W n
  have hW (n : ℕ) : 0 < W n := by unfold W; positivity
  have hp (n : ℕ) : 0 < p n := div_pos (by positivity) (hW n)
  have hZ (n : ℕ) : 0 < Z n := integral_pos_of_measurable_pos volume
    (measurable_openPathFlatGaussianWeight _ _) (integrable_openPathFlatGaussianWeight
      (by norm_num : (0 : ℝ) ≤ 2 / 5) (by norm_num) _) (fun _ ↦ Real.exp_pos _)
  have hc (n : ℕ) : 0 < c n := Real.exp_pos _
  have hF₀ (n : ℕ) (x : Fin (m n + 1) → ℝ) : 0 ≤ F n x :=
    mul_nonneg (hc n).le (scaledOpenKernelHomogeneousDensity_pos _ _ _).le
  have hFM (n : ℕ) : Measurable (F n) := (measurable_scaledOpenKernelHomogeneousDensity _ _).const_mul _
  have hPlus := integrable_tendsto_scaledOpenKernelHomogeneousDensity_nearTwoFifths_endpointExp_tail_of_logSquaredWidth
    m w hm hw z hScale hB hRadius t
  have hMinus := integrable_tendsto_scaledOpenKernelHomogeneousDensity_nearTwoFifths_endpointExp_tail_of_logSquaredWidth
    m w hm hw z hScale hB hRadius (-t)
  have hPI : ∀ᶠ n in atTop, Integrable (P n) ∧ Integrable (N n) := by
    filter_upwards [hPlus.1, hMinus.1] with n hPn hNn
    constructor
    · exact (hPn.const_mul (c n)).congr (ae_of_all _ fun _ ↦ (mul_assoc _ _ _).symm)
    · exact (hNn.const_mul (c n)).congr (ae_of_all _ fun _ ↦ (mul_assoc _ _ _).symm)
  let H (n : ℕ) (x : Fin (m n + 1) → ℝ) := (K / p n) * (P n x + N n x)
  have hH (n : ℕ) (hn : Integrable (P n) ∧ Integrable (N n)) : Integrable (H n) :=
    (hn.1.add hn.2).const_mul _
  have hLe (n : ℕ) (hn : ∀ x, χ n x ≤ (K / p n) *
      (Real.exp (t * scaledOpenPathEndpoint (W n) x) + Real.exp (-t * scaledOpenPathEndpoint (W n) x)))
      (x : Fin (m n + 1) → ℝ) : F n x * χ n x ≤ H n x :=
    (mul_le_mul_of_nonneg_left (hn x) (hF₀ n x)).trans_eq (by unfold H P N; ring)
  have hFI : ∀ᶠ n in atTop, Integrable (fun x ↦ F n x * χ n x) := by
    filter_upwards [hPI, hBound] with n hIn hn
    refine (hH n hIn).mono' ((hFM n).mul (hχ n)).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (hF₀ n x) (hχ₀ n x))]
    exact hLe n hn x
  have hPT : Tendsto (fun n ↦ (∫ x in (U n)ᶜ, P n x) / Z n / p n) atTop (𝓝 0) := by
    simpa only [P, F, mul_assoc] using hPlus.2
  have hNT : Tendsto (fun n ↦ (∫ x in (U n)ᶜ, N n x) / Z n / p n) atTop (𝓝 0) := by
    simpa only [N, F, mul_assoc] using hMinus.2
  have hFT : Tendsto (fun n ↦ (∫ x in (U n)ᶜ, F n x * χ n x) / Z n) atTop (𝓝 0) := by
    have h := (hPT.add hNT).const_mul K
    simp only [add_zero, mul_zero] at h
    refine squeeze_zero' (Eventually.of_forall fun n ↦ div_nonneg
      (integral_nonneg fun x ↦ mul_nonneg (hF₀ n x) (hχ₀ n x)) (hZ n).le) ?_ h
    filter_upwards [hFI, hPI, hBound] with n hFn hIn hn
    have hU : MeasurableSet (U n)ᶜ := (measurableSet_openPathIncrementCube _ _).compl
    have hL := setIntegral_mono_on hFn.integrableOn (hH n hIn).integrableOn hU (fun x _ ↦ hLe n hn x)
    have h := div_le_div_of_nonneg_right hL (hZ n).le
    unfold H at h
    rw [integral_const_mul, integral_add hIn.1.integrableOn hIn.2.integrableOn] at h
    exact h.trans_eq (by ring)
  obtain ⟨hGI, hClose⟩ := tendsto_openKernelNearTwoFifths_centered_weighted_difference_of_logSquaredWidth
    m w hw z hScale hB hRadius χ hχ hχ₀ hWeight hFI hFT
  have hClose₀ := tendsto_openKernelNearTwoFifths_centered_difference_of_logSquaredWidth m w hm hw z hScale hB hRadius
  exact tendsto_integral_scaledOpenPinnedKernel_of_centered_weighted_difference m w z c hc χ hχ₀
    (hFI.and hGI) hClose₀ hClose hG

theorem tendsto_integral_scaledOpenPinnedKernel_sum_test_nearTwoFifths_of_logSquaredWidth
    (m w : ℕ → ℕ) (hm : Tendsto m atTop atTop) (hw : Tendsto w atTop atTop) (z : ℕ → ℂ)
    (hScale : Tendsto (fun n ↦ ((m n + 1 : ℕ) : ℝ) * Real.log ((w n + 2 : ℕ) : ℝ) ^ 2 /
      ((w n + 2 : ℕ) : ℝ)) atTop (𝓝 0))
    {B : ℝ} (hB : 0 ≤ B)
    (hRadius : ∀ᶠ n in atTop, Real.sqrt ((w n + 2 : ℕ) : ℝ) * |‖z n‖ ^ 2 - 2 / 5| ≤ B)
    (F : ℕ → ℝ → ℝ) (hF : ∀ n, Measurable (F n)) (hF₀ : ∀ n u, 0 ≤ F n u)
    {K t J : ℝ} (hK : 0 ≤ K)
    (hBound : ∀ᶠ n in atTop, ∀ x : Fin (m n + 1) → ℝ,
      let W : ℝ := (w n + 2 : ℕ)
      let S := scaledOpenPathEndpoint W x
      let p := ((m n + 1 : ℕ) : ℝ) / W
      F n (∑ i, x i) ≤ (K / p) * (Real.exp (t * S) + Real.exp (-t * S)))
    (hWeight : ∀ᶠ n in atTop,
      let μ := (openPathFlatQuadraticIncrementLaw (2 / 5) 1 (m n)).map (fun x ↦ x.ofLp)
      Integrable (fun x ↦ F n (∑ i, x i) ^ 2) μ ∧ (∫ x, F n (∑ i, x i) ^ 2 ∂μ) ≤ J)
    {l : ℝ} (hG : Tendsto (fun n ↦ ∫ x, F n (∑ i, x i)
      ∂((openPathFlatQuadraticIncrementLaw (2 / 5) 1 (m n)).map (fun x ↦ x.ofLp))) atTop (𝓝 l)) :
    (∀ᶠ n in atTop, Integrable (fun x ↦ F n (∑ i, x i))
        (scaledOpenPinnedKernelIncrementLaw (w n) (m n) (z n) : Measure (Fin (m n + 1) → ℝ))) ∧
      Tendsto (fun n ↦ ∫ x, F n (∑ i, x i)
        ∂(scaledOpenPinnedKernelIncrementLaw (w n) (m n) (z n) : Measure (Fin (m n + 1) → ℝ)))
        atTop (𝓝 l) := by
  obtain ⟨J', hW, hG'⟩ := exists_openKernelBoundaryTilt_sum_test_weight_and_limit
    m w z hB hRadius F hF hWeight hG
  let χ (n : ℕ) (x : Fin (m n + 1) → ℝ) := F n (∑ i, x i)
  have hχ (n : ℕ) : Measurable (χ n) := (hF n).comp (by fun_prop)
  exact tendsto_integral_scaledOpenPinnedKernel_nearTwoFifths_of_logSquaredWidth
    m w hm hw z hScale hB hRadius χ hχ (fun n x ↦ hF₀ n _) hK hBound hW hG'

end NHBandPoisson
