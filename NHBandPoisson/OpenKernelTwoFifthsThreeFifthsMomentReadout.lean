module

public import NHBandPoisson.OpenKernelTwoFifthsThreeFifthsMomentComparison
public import NHBandPoisson.OpenKernelTwoFifthsEvenMomentReadout
public import NHBandPoisson.OpenPathFlatEndpointCoshMoment

/-! The second moment and the even exponential expansion of the
actual endpoint log-mass ratio in the three-fifths width window. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators Topology

namespace NHBandPoisson

theorem tendsto_integral_scaledOpenPinnedKernelEndpointSquare_twoFifths_of_threeFifthsWidth
    (m w : ℕ → ℕ) (hm : Tendsto m atTop atTop) (hw : Tendsto w atTop atTop)
    (z : ℕ → ℂ) (hz : ∀ n, ‖z n‖ ^ 2 = 2 / 5)
    (hScale : Tendsto (fun n ↦ ((m n + 1 : ℕ) : ℝ) / (((w n + 2 : ℕ) : ℝ) ^ (3 / 5 : ℝ)))
      atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∫ x, openPathScaledEndpointSquare x
      ∂(scaledOpenPinnedKernelIncrementLaw (w n) (m n) (z n) : Measure (Fin (m n + 1) → ℝ)))
      atTop (𝓝 (5 / 2)) := by
  let q : ℝ := 2 / 5
  let C := openPathCoercivityConstant q
  let W (n : ℕ) : ℝ := (w n + 2 : ℕ)
  let p (n : ℕ) : ℝ := ((m n + 1 : ℕ) : ℝ) / W n
  let μ (n : ℕ) := (openPathFlatQuadraticIncrementLaw q 1 (m n)).map (fun x ↦ x.ofLp)
  let Φ (n : ℕ) := openPathScaledEndpointSquare (n := m n)
  have hq₀ : 0 ≤ q := by norm_num [q]
  have hq₁ : q < 1 := by norm_num [q]
  have hC : 0 < C := openPathCoercivityConstant_pos (by norm_num [q])
  have hW (n : ℕ) : 1 ≤ W n := by unfold W; push_cast; linarith only [Nat.cast_nonneg (α := ℝ) (w n)]
  have hP := tendsto_length_div_width_of_threeFifthsWidth m W hW hScale
  have hΦ (n : ℕ) : Measurable (Φ n) := by unfold Φ openPathScaledEndpointSquare; fun_prop
  have hBd (n : ℕ) (x : Fin (m n + 1) → ℝ) :
      Φ n x / 1 ≤ (2 / p n) * (Real.exp (1 * scaledOpenPathEndpoint (W n) x) +
        Real.exp (-1 * scaledOpenPathEndpoint (W n) x)) := by
    have hWp := zero_lt_one.trans_le (hW n)
    have hp : 0 < p n := div_pos (by positivity) hWp
    have h := sq_le_two_mul_exp_add_exp_neg (scaledOpenPathEndpoint (W n) x)
    rw [sq_scaledOpenPathEndpoint_eq hWp] at h
    rw [div_one, one_mul, neg_mul, one_mul, div_mul_eq_mul_div]
    apply (le_div_iff₀ hp).mpr
    rw [mul_comm (Φ n x) (p n)]
    exact h
  have hG₁ (n : ℕ) : (∫ x, Φ n x / 1 ∂μ n) =
      (openPathFlatEndpointVariance q 1 (m n) : ℝ) / ((m n + 1 : ℕ) : ℝ) := by
    let g := openPathFlatGaussianWeight (n := m n) q
    have hGI := integrable_openPathFlatGaussianWeight hq₀ hq₁ (m n)
    have hGM := measurable_openPathFlatGaussianWeight q (m n)
    have hGp (x : Fin (m n + 1) → ℝ) : 0 < g x := Real.exp_pos _
    have hZ : 0 < ∫ x, g x := integral_pos_of_measurable_pos volume hGM hGI hGp
    have hQ := openPathFlatQuadraticIncrementLaw_ofLp_eq_normalized_density hq₀ hq₁ (m n) hGI
    change μ n = _ at hQ
    simp only [div_one]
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
  have hJ : ∀ᶠ n in atTop, (∫ x, (Φ n x / 1) ^ 2 ∂μ n) ≤ 20 := by
    have h := (hD.pow 2).const_mul (3 : ℝ)
    filter_upwards [h.eventually (Iio_mem_nhds (by norm_num : 3 * (5 / 2 : ℝ) ^ 2 < 20))] with n hn
    simp only [div_one]
    change (∫ x, openPathScaledEndpointSquare x ^ 2 ∂μ n) ≤ _
    rw [(hG₄ n).2]
    exact hn.le
  have h := tendsto_integral_scaledOpenPinnedKernel_of_threeFifthsWidth m w hw z hz hScale
    (fun _ ↦ 1) (fun _ ↦ zero_lt_one) (by simpa only [div_one] using hP)
    (K := 2 / (C / 16) ^ 2) (by positivity) (by norm_num : (0 : ℝ) ≤ 2) (by norm_num : (0 : ℝ) ≤ 20)
    Φ hΦ (fun _ ↦ openPathScaledEndpointSquare_nonneg)
    (Eventually.of_forall fun _ ↦ openPathScaledEndpointSquare_le_exp_abs_sum (by positivity : 0 < C / 16))
    hBd (Eventually.of_forall fun n ↦ by simpa only [div_one] using (hG₄ n).1) hJ
    (hD.congr fun n ↦ (hG₁ n).symm)
  simpa only [div_one] using h

theorem tendsto_integral_scaledOpenPinnedKernel_cosh_sub_one_twoFifths_of_threeFifthsWidth
    (m w : ℕ → ℕ) (hm : Tendsto m atTop atTop) (hw : Tendsto w atTop atTop)
    (z : ℕ → ℂ) (hz : ∀ n, ‖z n‖ ^ 2 = 2 / 5)
    (hScale : Tendsto (fun n ↦ ((m n + 1 : ℕ) : ℝ) / (((w n + 2 : ℕ) : ℝ) ^ (3 / 5 : ℝ)))
      atTop (𝓝 0)) (t : ℝ) :
    let W (n : ℕ) : ℝ := (w n + 2 : ℕ)
    Tendsto (fun n ↦ (∫ x, Real.cosh (t * scaledOpenPathEndpoint (W n) x) - 1
      ∂(scaledOpenPinnedKernelIncrementLaw (w n) (m n) (z n) : Measure (Fin (m n + 1) → ℝ))) /
        (((m n + 1 : ℕ) : ℝ) / W n)) atTop (𝓝 (5 * t ^ 2 / 4)) := by
  intro W
  let q : ℝ := 2 / 5
  let a := openPathCoercivityConstant q / 16
  let p (n : ℕ) : ℝ := ((m n + 1 : ℕ) : ℝ) / W n
  let S (n : ℕ) := scaledOpenPathEndpoint (n := m n) (W n)
  let ψ (n : ℕ) (x : Fin (m n + 1) → ℝ) := Real.cosh (t * S n x) - 1
  let μ (n : ℕ) := (openPathFlatQuadraticIncrementLaw q 1 (m n)).map (fun x ↦ x.ofLp)
  let J := 3 * (5 * t ^ 2 / 4) ^ 2 + 1
  have ha : 0 < a := div_pos (openPathCoercivityConstant_pos (by norm_num [q])) (by norm_num)
  have hW (n : ℕ) : 1 ≤ W n := by unfold W; push_cast; linarith only [Nat.cast_nonneg (α := ℝ) (w n)]
  have hWp (n : ℕ) : 0 < W n := zero_lt_one.trans_le (hW n)
  have hp (n : ℕ) : 0 < p n := div_pos (by positivity) (hWp n)
  have hWidth : Tendsto W atTop atTop := tendsto_natCast_atTop_atTop.comp
    (tendsto_atTop_mono (fun n ↦ Nat.le_add_right (w n) 2) hw)
  have hP := tendsto_length_div_width_of_threeFifthsWidth m W hW hScale
  have hRel : Tendsto (fun n ↦ p n / p n) atTop (𝓝 1) :=
    tendsto_const_nhds.congr (fun n ↦ (div_self (hp n).ne').symm)
  have hψ (n : ℕ) : Measurable (ψ n) := by unfold ψ S scaledOpenPathEndpoint; fun_prop
  have hψ₀ (n : ℕ) (x : Fin (m n + 1) → ℝ) : 0 ≤ ψ n x := sub_nonneg.mpr (Real.one_le_cosh _)
  have hBound : ∀ᶠ n in atTop, ∀ x : Fin (m n + 1) → ℝ, ψ n x ≤
      1 * Real.exp (a * ∑ i, |x i|) := by
    filter_upwards [((Real.tendsto_sqrt_atTop.comp hWidth).const_mul_atTop ha).eventually_ge_atTop |t|] with n hn x
    rw [one_mul]
    apply cosh_sub_one_le_exp_of_abs_le
    have hs := Real.sqrt_pos.mpr (hWp n)
    have ht : |t| * (Real.sqrt (W n))⁻¹ ≤ a := by
      rw [← div_eq_mul_inv]
      exact (div_le_iff₀ hs).mpr hn
    unfold S scaledOpenPathEndpoint
    rw [abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hs), ← mul_assoc]
    exact mul_le_mul ht (Finset.abs_sum_le_sum_abs _ _) (abs_nonneg _) ha.le
  have hBd (n : ℕ) (x : Fin (m n + 1) → ℝ) :
      ψ n x / p n ≤ ((1 / 2) / p n) * (Real.exp (t * S n x) + Real.exp (-t * S n x)) := by
    unfold ψ
    rw [Real.cosh_eq, ← neg_mul]
    exact (div_le_div_of_nonneg_right (sub_le_self _ zero_le_one) (hp n).le).trans_eq (by ring)
  have hG := openPathFlatGaussian_endpointCoshDiv_limits (q := q) (by norm_num [q]) (by norm_num [q]) m hm W hWp hP t
  rw [show (t ^ 2 / 2) * (3 / (2 * (1 - q))) = 5 * t ^ 2 / 4 by norm_num [q]; ring] at hG
  have hJPos : 0 ≤ J := by unfold J; positivity
  have hJInt : ∀ᶠ n in atTop, (∫ x, (ψ n x / p n) ^ 2 ∂μ n) ≤ J :=
    (hG.2.eventually (Iio_mem_nhds (lt_add_one _))).mono (fun _ h ↦ h.le)
  exact tendsto_integral_scaledOpenPinnedKernel_of_threeFifthsWidth m w hw z hz hScale p hp hRel zero_le_one
    (by norm_num : (0 : ℝ) ≤ 1 / 2) hJPos ψ hψ hψ₀ hBound hBd
    (Eventually.of_forall fun n ↦ (openPathFlatGaussian_endpointCoshDiv_moments (q := q)
      (by norm_num [q]) (by norm_num [q]) (hWp n) (m n) t).2.1) hJInt hG.1

theorem tendsto_integral_actualOpenKernelEndpointLogRatio_sq_twoFifths_of_threeFifthsWidth
    (m w : ℕ → ℕ) (hm : Tendsto m atTop atTop) (hw : Tendsto w atTop atTop)
    (z : ℕ → ℂ) (hz : ∀ n, ‖z n‖ ^ 2 = 2 / 5)
    (hScale : Tendsto (fun n ↦ ((m n + 1 : ℕ) : ℝ) / (((w n + 2 : ℕ) : ℝ) ^ (3 / 5 : ℝ)))
      atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∫ A, (scaledOpenPinnedKernelEndpoint (w n) (m n) (z n) A) ^ 2
      ∂openMatrixLaw (w n + 2) (m n + 2)) atTop (𝓝 (5 / 2)) :=
  (tendsto_integral_scaledOpenPinnedKernelEndpointSquare_twoFifths_of_threeFifthsWidth m w hm hw z hz hScale).congr
    (fun n ↦ (integral_scaledOpenPinnedKernelEndpoint_sq_eq (w n) (m n) (z n)).symm)

theorem tendsto_integral_actualOpenKernelEndpoint_cosh_sub_one_twoFifths_of_threeFifthsWidth
    (m w : ℕ → ℕ) (hm : Tendsto m atTop atTop) (hw : Tendsto w atTop atTop)
    (z : ℕ → ℂ) (hz : ∀ n, ‖z n‖ ^ 2 = 2 / 5)
    (hScale : Tendsto (fun n ↦ ((m n + 1 : ℕ) : ℝ) / (((w n + 2 : ℕ) : ℝ) ^ (3 / 5 : ℝ)))
      atTop (𝓝 0)) (t : ℝ) :
    Tendsto (fun n ↦ (∫ A, Real.cosh (t * openPinnedKernelEndpointLogRatio (w n) (m n) (z n) A) - 1
        ∂openMatrixLaw (w n + 2) (m n + 2)) / (((m n + 1 : ℕ) : ℝ) / ((w n + 2 : ℕ) : ℝ)))
      atTop (𝓝 (5 * t ^ 2 / 4)) := by
  refine (tendsto_integral_scaledOpenPinnedKernel_cosh_sub_one_twoFifths_of_threeFifthsWidth m w hm hw z hz hScale t).congr
    (fun n ↦ ?_)
  rw [integral_openPinnedKernelEndpointLogRatio_cosh_eq]

end NHBandPoisson
