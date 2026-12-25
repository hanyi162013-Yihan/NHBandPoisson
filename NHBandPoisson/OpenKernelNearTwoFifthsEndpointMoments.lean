module

public import NHBandPoisson.OpenKernelNearTwoFifthsEndpointTests
public import NHBandPoisson.OpenKernelTwoFifthsThreeFifthsMomentReadout

/-! The actual endpoint second moment and even exponential expansion
persist when the squared radius varies on the inverse square-root scale. -/

@[expose] public noncomputable section

open Filter MeasureTheory
open scoped BigOperators Topology

namespace NHBandPoisson

theorem tendsto_integral_scaledOpenPinnedKernelEndpointSquare_nearTwoFifths_of_threeFifthsWidth
    (m w : ℕ → ℕ) (hm : Tendsto m atTop atTop) (hw : Tendsto w atTop atTop)
    (z : ℕ → ℂ)
    (hScale : Tendsto (fun n ↦ ((m n + 1 : ℕ) : ℝ) / (((w n + 2 : ℕ) : ℝ) ^ (3 / 5 : ℝ)))
      atTop (𝓝 0))
    {B : ℝ} (hB : 0 ≤ B)
    (hRadius : ∀ᶠ n in atTop, Real.sqrt ((w n + 2 : ℕ) : ℝ) * |‖z n‖ ^ 2 - 2 / 5| ≤ B) :
    Tendsto (fun n ↦ ∫ x, openPathScaledEndpointSquare x
      ∂(scaledOpenPinnedKernelIncrementLaw (w n) (m n) (z n) : Measure (Fin (m n + 1) → ℝ)))
      atTop (𝓝 (5 / 2)) := by
  let q : ℝ := 2 / 5
  let W (n : ℕ) : ℝ := (w n + 2 : ℕ)
  let p (n : ℕ) : ℝ := ((m n + 1 : ℕ) : ℝ) / W n
  let μ (n : ℕ) := (openPathFlatQuadraticIncrementLaw q 1 (m n)).map (fun x ↦ x.ofLp)
  let Φ (n : ℕ) := openPathScaledEndpointSquare (n := m n)
  have hq₀ : 0 ≤ q := by norm_num [q]
  have hq₁ : q < 1 := by norm_num [q]
  have hW (n : ℕ) : 1 ≤ W n := by unfold W; push_cast; linarith only [Nat.cast_nonneg (α := ℝ) (w n)]
  let F (n : ℕ) (u : ℝ) := u ^ 2 / ((m n + 1 : ℕ) : ℝ)
  have hF (n : ℕ) : Measurable (F n) := by unfold F; fun_prop
  have hF₀ (n : ℕ) (u : ℝ) : 0 ≤ F n u := div_nonneg (sq_nonneg _) (by positivity)
  have hBound (n : ℕ) (x : Fin (m n + 1) → ℝ) :
      F n (∑ i, x i) ≤ 4 * Real.exp (1 * ((Real.sqrt (W n))⁻¹ * ∑ i, |x i|)) / p n := by
    have hWp := zero_lt_one.trans_le (hW n)
    have hp : 0 < p n := div_pos (by positivity) hWp
    have h := sq_le_two_mul_exp_add_exp_neg (scaledOpenPathEndpoint (W n) x)
    have hs : |scaledOpenPathEndpoint (W n) x| ≤ (Real.sqrt (W n))⁻¹ * ∑ i, |x i| := by
      unfold scaledOpenPathEndpoint
      rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
      exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_nonneg.mpr (Real.sqrt_nonneg _))
    rw [sq_scaledOpenPathEndpoint_eq hWp] at h
    apply (le_div_iff₀ hp).mpr
    rw [one_mul, mul_comm (F n _)]
    refine h.trans ?_
    have h₁ := Real.exp_le_exp.mpr ((le_abs_self (scaledOpenPathEndpoint (W n) x)).trans hs)
    have h₂ := Real.exp_le_exp.mpr ((neg_le_abs (scaledOpenPathEndpoint (W n) x)).trans hs)
    linarith only [h₁, h₂]
  have hG₁ (n : ℕ) : (∫ x, Φ n x ∂μ n) =
      (openPathFlatEndpointVariance q 1 (m n) : ℝ) / ((m n + 1 : ℕ) : ℝ) := by
    let g := openPathFlatGaussianWeight (n := m n) q
    have hGI := integrable_openPathFlatGaussianWeight hq₀ hq₁ (m n)
    have hGM := measurable_openPathFlatGaussianWeight q (m n)
    have hGp (x : Fin (m n + 1) → ℝ) : 0 < g x := Real.exp_pos _
    have hZ : 0 < ∫ x, g x := integral_pos_of_measurable_pos volume hGM hGI hGp
    have hQ := openPathFlatQuadraticIncrementLaw_ofLp_eq_normalized_density hq₀ hq₁ (m n) hGI
    change μ n = _ at hQ
    rw [hQ, integral_normalizedPositiveDensityLaw_eq_div volume hGM hGI hGp (Φ n)]
    have h := (integral_openPathFlatGaussianWeight_mul_endpointSquare hq₀ hq₁ (m n)).2
    change (∫ x, g x * Φ n x) = _ at h
    rw [h, mul_comm (∫ x, g x), mul_div_cancel_right₀ _ hZ.ne']
  let D (n : ℕ) := (openPathFlatEndpointVariance q 1 (m n) : ℝ) / ((m n + 1 : ℕ) : ℝ)
  have hD : Tendsto D atTop (𝓝 (5 / 2)) := by
    have h := tendsto_openPathFlatEndpointVariance_div_length hq₀ hq₁ m hm
    rw [show 3 / (2 * (1 - q)) = 5 / 2 by norm_num [q]] at h
    exact h
  have hG₄ (n : ℕ) := integral_openPathFlatQuadraticIncrementLaw_mul_endpointSquare_sq hq₀ hq₁ (m n)
  have hJ : ∀ᶠ n in atTop, (∫ x, Φ n x ^ 2 ∂μ n) ≤ 20 := by
    have h := (hD.pow 2).const_mul (3 : ℝ)
    filter_upwards [h.eventually (Iio_mem_nhds (by norm_num : 3 * (5 / 2 : ℝ) ^ 2 < 20))] with n hn
    change (∫ x, openPathScaledEndpointSquare x ^ 2 ∂μ n) ≤ _
    rw [(hG₄ n).2]
    exact hn.le
  have hWgt : ∀ᶠ n in atTop, Integrable (fun x ↦ F n (∑ i, x i) ^ 2) (μ n) ∧
      (∫ x, F n (∑ i, x i) ^ 2 ∂μ n) ≤ 20 := by
    filter_upwards [hJ] with n hn
    exact ⟨(hG₄ n).1, hn⟩
  exact (tendsto_integral_scaledOpenPinnedKernel_sum_test_nearTwoFifths_of_threeFifthsWidth
    m w hw z hScale hB hRadius F hF hF₀ (by norm_num) zero_le_one (by norm_num) (Eventually.of_forall hBound) hWgt
    (hD.congr fun n ↦ (hG₁ n).symm)).2


theorem tendsto_integral_scaledOpenPinnedKernel_cosh_sub_one_nearTwoFifths_of_threeFifthsWidth
    (m w : ℕ → ℕ) (hm : Tendsto m atTop atTop) (hw : Tendsto w atTop atTop)
    (z : ℕ → ℂ)
    (hScale : Tendsto (fun n ↦ ((m n + 1 : ℕ) : ℝ) / (((w n + 2 : ℕ) : ℝ) ^ (3 / 5 : ℝ)))
      atTop (𝓝 0))
    {B : ℝ} (hB : 0 ≤ B)
    (hRadius : ∀ᶠ n in atTop, Real.sqrt ((w n + 2 : ℕ) : ℝ) * |‖z n‖ ^ 2 - 2 / 5| ≤ B)
    (t : ℝ) :
    let W (n : ℕ) : ℝ := (w n + 2 : ℕ)
    Tendsto (fun n ↦ (∫ x, Real.cosh (t * scaledOpenPathEndpoint (W n) x) - 1
      ∂(scaledOpenPinnedKernelIncrementLaw (w n) (m n) (z n) : Measure (Fin (m n + 1) → ℝ))) /
        (((m n + 1 : ℕ) : ℝ) / W n)) atTop (𝓝 (5 * t ^ 2 / 4)) := by
  intro W
  let q : ℝ := 2 / 5
  let p (n : ℕ) : ℝ := ((m n + 1 : ℕ) : ℝ) / W n
  let S (n : ℕ) := scaledOpenPathEndpoint (n := m n) (W n)
  let F (n : ℕ) (u : ℝ) := (Real.cosh (t * (Real.sqrt (W n))⁻¹ * u) - 1) / p n
  let ψ (n : ℕ) (x : Fin (m n + 1) → ℝ) := Real.cosh (t * S n x) - 1
  have hEq (n : ℕ) (x : Fin (m n + 1) → ℝ) : F n (∑ i, x i) = ψ n x / p n := by
    unfold F ψ S scaledOpenPathEndpoint
    rw [mul_assoc]
  let μ (n : ℕ) := (openPathFlatQuadraticIncrementLaw q 1 (m n)).map (fun x ↦ x.ofLp)
  let J := 3 * (5 * t ^ 2 / 4) ^ 2 + 1
  have hW (n : ℕ) : 1 ≤ W n := by unfold W; push_cast; linarith only [Nat.cast_nonneg (α := ℝ) (w n)]
  have hWp (n : ℕ) : 0 < W n := zero_lt_one.trans_le (hW n)
  have hp (n : ℕ) : 0 < p n := div_pos (by positivity) (hWp n)
  have hP := tendsto_length_div_width_of_threeFifthsWidth m W hW hScale
  have hF (n : ℕ) : Measurable (F n) := by unfold F; fun_prop
  have hF₀ (n : ℕ) (u : ℝ) : 0 ≤ F n u :=
    div_nonneg (sub_nonneg.mpr (Real.one_le_cosh _)) (hp n).le
  have hBound (n : ℕ) (x : Fin (m n + 1) → ℝ) :
      F n (∑ i, x i) ≤ 1 * Real.exp (|t| * ((Real.sqrt (W n))⁻¹ * ∑ i, |x i|)) / p n := by
    rw [hEq, one_mul]
    apply div_le_div_of_nonneg_right _ (hp n).le
    apply cosh_sub_one_le_exp_of_abs_le
    unfold S scaledOpenPathEndpoint
    rw [abs_mul, abs_mul, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (Finset.abs_sum_le_sum_abs _ _) (inv_nonneg.mpr (Real.sqrt_nonneg _))) (abs_nonneg _)
  have hG := openPathFlatGaussian_endpointCoshDiv_limits (q := q) (by norm_num [q]) (by norm_num [q]) m hm W hWp hP t
  rw [show (t ^ 2 / 2) * (3 / (2 * (1 - q))) = 5 * t ^ 2 / 4 by norm_num [q]; ring] at hG
  have hJPos : 0 ≤ J := by unfold J; positivity
  have hJInt : ∀ᶠ n in atTop, (∫ x, (ψ n x / p n) ^ 2 ∂μ n) ≤ J :=
    (hG.2.eventually (Iio_mem_nhds (lt_add_one _))).mono (fun _ h ↦ h.le)
  have hWgt : ∀ᶠ n in atTop, Integrable (fun x ↦ F n (∑ i, x i) ^ 2) (μ n) ∧
      (∫ x, F n (∑ i, x i) ^ 2 ∂μ n) ≤ J := by
    filter_upwards [hJInt] with n hn
    simp_rw [hEq]
    exact ⟨(openPathFlatGaussian_endpointCoshDiv_moments (q := q)
      (by norm_num [q]) (by norm_num [q]) (hWp n) (m n) t).2.1, hn⟩
  have hLimit := (tendsto_integral_scaledOpenPinnedKernel_sum_test_nearTwoFifths_of_threeFifthsWidth
    m w hw z hScale hB hRadius F hF hF₀ zero_le_one (abs_nonneg t) hJPos
    (Eventually.of_forall hBound) hWgt (by simpa only [hEq] using hG.1)).2
  simpa only [hEq, integral_div] using hLimit

theorem tendsto_integral_actualOpenKernelEndpointLogRatio_sq_nearTwoFifths_of_threeFifthsWidth
    (m w : ℕ → ℕ) (hm : Tendsto m atTop atTop) (hw : Tendsto w atTop atTop)
    (z : ℕ → ℂ)
    (hScale : Tendsto (fun n ↦ ((m n + 1 : ℕ) : ℝ) / (((w n + 2 : ℕ) : ℝ) ^ (3 / 5 : ℝ)))
      atTop (𝓝 0))
    {B : ℝ} (hB : 0 ≤ B)
    (hRadius : ∀ᶠ n in atTop, Real.sqrt ((w n + 2 : ℕ) : ℝ) * |‖z n‖ ^ 2 - 2 / 5| ≤ B) :
    Tendsto (fun n ↦ ∫ A, (scaledOpenPinnedKernelEndpoint (w n) (m n) (z n) A) ^ 2
      ∂openMatrixLaw (w n + 2) (m n + 2)) atTop (𝓝 (5 / 2)) :=
  (tendsto_integral_scaledOpenPinnedKernelEndpointSquare_nearTwoFifths_of_threeFifthsWidth m w hm hw z hScale hB hRadius).congr
    (fun n ↦ (integral_scaledOpenPinnedKernelEndpoint_sq_eq (w n) (m n) (z n)).symm)

theorem tendsto_integral_actualOpenKernelEndpoint_cosh_sub_one_nearTwoFifths_of_threeFifthsWidth
    (m w : ℕ → ℕ) (hm : Tendsto m atTop atTop) (hw : Tendsto w atTop atTop)
    (z : ℕ → ℂ)
    (hScale : Tendsto (fun n ↦ ((m n + 1 : ℕ) : ℝ) / (((w n + 2 : ℕ) : ℝ) ^ (3 / 5 : ℝ)))
      atTop (𝓝 0))
    {B : ℝ} (hB : 0 ≤ B)
    (hRadius : ∀ᶠ n in atTop, Real.sqrt ((w n + 2 : ℕ) : ℝ) * |‖z n‖ ^ 2 - 2 / 5| ≤ B)
    (t : ℝ) :
    Tendsto (fun n ↦ (∫ A, Real.cosh (t * openPinnedKernelEndpointLogRatio (w n) (m n) (z n) A) - 1
        ∂openMatrixLaw (w n + 2) (m n + 2)) / (((m n + 1 : ℕ) : ℝ) / ((w n + 2 : ℕ) : ℝ)))
      atTop (𝓝 (5 * t ^ 2 / 4)) := by
  refine (tendsto_integral_scaledOpenPinnedKernel_cosh_sub_one_nearTwoFifths_of_threeFifthsWidth m w hm hw z hScale hB hRadius t).congr
    (fun n ↦ ?_)
  rw [integral_openPinnedKernelEndpointLogRatio_cosh_eq]

end NHBandPoisson
