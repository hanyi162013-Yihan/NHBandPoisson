module

public import NHBandPoisson.OpenKernelNearTwoFifthsWeightedComparison
public import NHBandPoisson.NormalizedPositiveDensityTestIntegrable

/-! The weighted density comparison passes through normalization. -/

@[expose] public noncomputable section

open Filter MeasureTheory
open scoped BigOperators Matrix Topology

namespace NHBandPoisson

theorem tendsto_integral_scaledOpenPinnedKernel_of_centered_weighted_difference
    (m w : ℕ → ℕ) (z : ℕ → ℂ) (c : ℕ → ℝ) (hc : ∀ n, 0 < c n)
    (χ : (n : ℕ) → (Fin (m n + 1) → ℝ) → ℝ) (hχ₀ : ∀ n x, 0 ≤ χ n x)
    (hInt :
      let v (n : ℕ) := openKernelBoundaryTiltVector (m n) ((w n + 2 : ℕ) : ℝ) (‖z n‖ ^ 2)
      let F (n : ℕ) (x : Fin (m n + 1) → ℝ) := c n * scaledOpenKernelHomogeneousDensity (w n) (z n) x
      let G (n : ℕ) := openPathFlatLinearTiltedWeight (2 / 5) (v n)
      ∀ᶠ n in atTop, Integrable (fun x ↦ F n x * χ n x) ∧ Integrable (fun x ↦ G n x * χ n x))
    (hClose₀ :
      let v (n : ℕ) := openKernelBoundaryTiltVector (m n) ((w n + 2 : ℕ) : ℝ) (‖z n‖ ^ 2)
      let F (n : ℕ) (x : Fin (m n + 1) → ℝ) := c n * scaledOpenKernelHomogeneousDensity (w n) (z n) x
      let G (n : ℕ) := openPathFlatLinearTiltedWeight (2 / 5) (v n)
      let Z (n : ℕ) := ∫ x : Fin (m n + 1) → ℝ, openPathFlatGaussianWeight (2 / 5) x
      Tendsto (fun n ↦ (∫ x, |F n x - G n x|) / Z n) atTop (𝓝 0))
    (hClose :
      let v (n : ℕ) := openKernelBoundaryTiltVector (m n) ((w n + 2 : ℕ) : ℝ) (‖z n‖ ^ 2)
      let F (n : ℕ) (x : Fin (m n + 1) → ℝ) := c n * scaledOpenKernelHomogeneousDensity (w n) (z n) x
      let G (n : ℕ) := openPathFlatLinearTiltedWeight (2 / 5) (v n)
      let Z (n : ℕ) := ∫ x : Fin (m n + 1) → ℝ, openPathFlatGaussianWeight (2 / 5) x
      Tendsto (fun n ↦ (∫ x, |F n x - G n x| * χ n x) / Z n) atTop (𝓝 0))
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
  let q : ℝ := 2 / 5
  have hq : 0 ≤ q := by norm_num [q]
  have hq' : q < 1 := by norm_num [q]
  let W (n : ℕ) : ℝ := (w n + 2 : ℕ)
  let v (n : ℕ) := openKernelBoundaryTiltVector (m n) (W n) (‖z n‖ ^ 2)
  let f (n : ℕ) := scaledOpenKernelHomogeneousDensity (n := m n) (w n) (z n)
  let F (n : ℕ) (x : Fin (m n + 1) → ℝ) := c n * f n x
  let G (n : ℕ) := openPathFlatLinearTiltedWeight q (v n)
  let g (n : ℕ) := openPathFlatGaussianWeight (n := m n) q
  let Z (n : ℕ) := ∫ x, g n x
  let U (n : ℕ) := (∫ x, F n x) / Z n
  let V (n : ℕ) := (∫ x, G n x) / Z n
  let A (n : ℕ) := (∫ x, F n x * χ n x) / Z n
  let D (n : ℕ) := (∫ x, G n x * χ n x) / Z n
  let P (n : ℕ) := scaledOpenPinnedKernelIncrementLaw (w n) (m n) (z n)
  let Q (n : ℕ) := openPathFlatLinearTiltedIncrementLaw hq hq' (v n)
  have hfM (n : ℕ) : Measurable (f n) := measurable_scaledOpenKernelHomogeneousDensity _ _
  have hfI (n : ℕ) : Integrable (f n) := integrable_scaledOpenKernelHomogeneousDensity _ _
  have hf₀ (n : ℕ) (x : Fin (m n + 1) → ℝ) : 0 < f n x := scaledOpenKernelHomogeneousDensity_pos _ _ _
  have hF₀ (n : ℕ) (x : Fin (m n + 1) → ℝ) : 0 < F n x := mul_pos (hc n) (hf₀ n x)
  have hFM (n : ℕ) : Measurable (F n) := (hfM n).const_mul _
  have hFI (n : ℕ) : Integrable (F n) := (hfI n).const_mul _
  have hGM (n : ℕ) : Measurable (G n) := measurable_openPathFlatLinearTiltedWeight q (v n)
  have hGI (n : ℕ) : Integrable (G n) := integrable_openPathFlatLinearTiltedWeight hq hq' (v n)
  have hG₀ (n : ℕ) (x : Fin (m n + 1) → ℝ) : 0 < G n x := openPathFlatLinearTiltedWeight_pos q (v n) x
  have hZ (n : ℕ) : 0 < Z n := integral_pos_of_measurable_pos volume
    (measurable_openPathFlatGaussianWeight q (m n)) (integrable_openPathFlatGaussianWeight hq hq' _)
    (fun _ ↦ Real.exp_pos _)
  have hU (n : ℕ) : 0 < U n :=
    div_pos (integral_pos_of_measurable_pos volume (hFM n) (hFI n) (hF₀ n)) (hZ n)
  have hV (n : ℕ) : 1 ≤ V n := by
    change 1 ≤ (∫ x, G n x) / Z n
    rw [show (∫ x, G n x) = _ from (openPathFlatLinearTiltedWeight_integral_eq hq hq' (v n)).2,
      mul_comm (Z n), mul_div_cancel_right₀ _ (hZ n).ne']
    have h := (posDef_openPathFlatPrecision hq hq' (m n)).inv.posSemidef.dotProduct_mulVec_nonneg (v n)
    apply Real.one_le_exp
    exact div_nonneg (by simpa only [star_trivial] using h) (by norm_num)
  have hP (n : ℕ) : (P n : Measure (Fin (m n + 1) → ℝ)) =
      (normalizedPositiveDensityLaw volume (F n) (hFM n) (hFI n) (hF₀ n) : Measure _) := by
    unfold P scaledOpenPinnedKernelIncrementLaw
    rw [openPinnedKernelIncrementLaw_map_sqrtWidth_eq_homogeneous,
      ← normalizedPositiveDensityLaw_const_mul volume (hfM n) (hfI n) (hf₀ n) (hc n)]
  have hPL (n : ℕ) : (∫ x, χ n x ∂(P n : Measure _)) = A n / U n := by
    rw [hP n, integral_normalizedPositiveDensityLaw_eq_div volume (hFM n) (hFI n) (hF₀ n)]
    unfold A U
    exact (div_div_div_cancel_right₀ (hZ n).ne' _ _).symm
  have hQL (n : ℕ) : (∫ x, χ n x ∂(Q n : Measure _)) = D n / V n := by
    unfold Q openPathFlatLinearTiltedIncrementLaw
    rw [integral_normalizedPositiveDensityLaw_eq_div volume (hGM n) (hGI n) (hG₀ n)]
    unfold D V
    exact (div_div_div_cancel_right₀ (hZ n).ne' _ _).symm
  have hDen : Tendsto (fun n ↦ U n - V n) atTop (𝓝 0) := by
    apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
    refine squeeze_zero (fun _ ↦ abs_nonneg _) (fun n ↦ ?_) hClose₀
    change |(∫ x, F n x) / Z n - (∫ x, G n x) / Z n| ≤ _
    rw [← sub_div, abs_div, abs_of_pos (hZ n), ← integral_sub (hFI n) (hGI n)]
    exact div_le_div_of_nonneg_right abs_integral_le_integral_abs (hZ n).le
  have hNum : Tendsto (fun n ↦ A n - D n) atTop (𝓝 0) := by
    apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ abs_nonneg _) ?_ hClose
    filter_upwards [hInt] with n hn
    change |(∫ x, F n x * χ n x) / Z n - (∫ x, G n x * χ n x) / Z n| ≤ _
    rw [← sub_div, abs_div, abs_of_pos (hZ n), ← integral_sub hn.1 hn.2]
    refine div_le_div_of_nonneg_right (abs_integral_le_integral_abs.trans_eq ?_) (hZ n).le
    apply integral_congr_ae
    exact ae_of_all _ fun x ↦ by
      change |F n x * χ n x - G n x * χ n x| = |F n x - G n x| * χ n x
      rw [← sub_mul, abs_mul, abs_of_nonneg (hχ₀ n x)]
  have hQlim : Tendsto (fun n ↦ D n / V n) atTop (𝓝 l) := hG.congr hQL
  have hErr := hNum.sub (hDen.mul hQlim)
  simp only [zero_mul, sub_zero] at hErr
  have hBoundU : ∀ᶠ n in atTop, 1 / 2 ≤ U n := by
    filter_upwards [hDen.eventually (lt_mem_nhds (by norm_num : (-1 / 2 : ℝ) < 0))] with n hn
    linarith only [hn, hV n]
  have hDiff : Tendsto (fun n ↦ A n / U n - D n / V n) atTop (𝓝 0) := by
    apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ abs_nonneg _) ?_
      (by simpa only [abs_zero, mul_zero] using ((continuous_abs.tendsto 0).comp hErr).const_mul (2 : ℝ))
    filter_upwards [hBoundU] with n hn
    have hV₀ : 0 < V n := zero_lt_one.trans_le (hV n)
    have he : A n / U n - D n / V n =
        ((A n - D n) - (U n - V n) * (D n / V n)) / U n := by
      field_simp [(hU n).ne', hV₀.ne']
      ring
    change |A n / U n - D n / V n| ≤ 2 * |A n - D n - (U n - V n) * (D n / V n)|
    rw [he, abs_div, abs_of_pos (hU n)]
    exact (div_le_div_of_nonneg_left (abs_nonneg _) (by norm_num : (0 : ℝ) < 1 / 2) hn).trans_eq (by ring)
  have hResult := hDiff.add hQlim
  rw [zero_add] at hResult
  refine ⟨?_, hResult.congr fun n ↦ ?_⟩
  · filter_upwards [hInt] with n hn
    rw [hP n]
    exact (integrable_normalizedPositiveDensityLaw_iff volume (hFM n) (hFI n) (hF₀ n) (χ n)).mpr hn.1
  · rw [sub_add_cancel, hPL n]

theorem tendsto_integral_scaledOpenPinnedKernel_nearTwoFifths_of_threeFifthsWidth
    (m w : ℕ → ℕ) (hw : Tendsto w atTop atTop) (z : ℕ → ℂ)
    (hScale : Tendsto (fun n ↦ ((m n + 1 : ℕ) : ℝ) / (((w n + 2 : ℕ) : ℝ) ^ (3 / 5 : ℝ))
     ) atTop (𝓝 0))
    {B : ℝ} (hB : 0 ≤ B)
    (hRadius : ∀ᶠ n in atTop, Real.sqrt ((w n + 2 : ℕ) : ℝ) * |‖z n‖ ^ 2 - 2 / 5| ≤ B)
    (χ : (n : ℕ) → (Fin (m n + 1) → ℝ) → ℝ)
    (hχ : ∀ n, Measurable (χ n)) (hχ₀ : ∀ n x, 0 ≤ χ n x)
    {K t J : ℝ} (hK : 0 ≤ K) (ht : 0 ≤ t)
    (hBound : ∀ᶠ n in atTop, ∀ x, χ n x ≤
      K * Real.exp (t * ((Real.sqrt ((w n + 2 : ℕ) : ℝ))⁻¹ * ∑ i, |x i|)) /
        (((m n + 1 : ℕ) : ℝ) / ((w n + 2 : ℕ) : ℝ)))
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
  obtain ⟨hInt, hClose, _⟩ := tendsto_openKernelNearTwoFifths_centered_weighted_difference
    m w hw z hScale hB hRadius χ hχ hχ₀ hK ht hBound hWeight
  have hClose₀ := tendsto_openKernelNearTwoFifths_centered_difference m w hw z hScale hB hRadius
  exact tendsto_integral_scaledOpenPinnedKernel_of_centered_weighted_difference m w z
    (fun n ↦ openKernelNearTwoFifthsThreeFifthsCenter (m := m n) (w n) (z n)) (fun _ ↦ Real.exp_pos _)
    χ hχ₀ hInt hClose₀ hClose hG

end NHBandPoisson
