module

public import NHBandPoisson.OpenPathCenteredSignedComparison

/-! The centered Gaussian comparison on a growing cube, with explicit
conditions on its radius and a bounded normalization factor. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators Topology

namespace NHBandPoisson

theorem tendsto_openPathCompensatedDensity_centered_weighted_cube
    {q r L J : ℝ} (hq : 1 / 4 ≤ q) (hq' : q ≤ 1 / 2) (hr : r ∈ Icc 0 1)
    (hL : 0 ≤ L) (k : ℕ → ℕ) (W T : ℕ → ℝ)
    (hW : ∀ n, 0 < W n) (hT : ∀ᶠ n in atTop, 1 ≤ T n ∧ T n / Real.sqrt (W n) ≤ 1)
    (hM : Tendsto (fun n ↦ ((k n + 1 : ℕ) : ℝ) / Real.sqrt (W n)) atTop (𝓝 0))
    (hMT : Tendsto (fun n ↦ ((k n + 1 : ℕ) : ℝ) * (T n) ^ 4 / W n) atTop (𝓝 0))
    (H ψ : (n : ℕ) → (Fin (k n + 1) → ℝ) → ℝ)
    (hH : ∀ n, Measurable (H n)) (hLip : ∀ n x y, |H n x - H n y| ≤ L * ∑ i, |x i - y i|)
    (hψ : ∀ n, Measurable (ψ n)) (hψ₀ : ∀ n x, 0 ≤ ψ n x)
    (hψ₂ : ∀ᶠ n in atTop, Integrable (fun x ↦ ψ n x ^ 2)
        ((openPathFlatQuadraticIncrementLaw q 1 (k n)).map (fun x ↦ x.ofLp)) ∧
      (∫ x, ψ n x ^ 2 ∂((openPathFlatQuadraticIncrementLaw q 1 (k n)).map (fun x ↦ x.ofLp))) ≤ J) :
    let c (n : ℕ) := Real.exp (-openPathSignedErrorCenter q r (W n) (T n) (H n))
    let g (n : ℕ) := openPathFlatGaussianWeight (n := k n) q
    let d (n : ℕ) := scaledOpenPathCompensatedDensity q r (W n) (H n)
    let U (n : ℕ) := openPathIncrementCube (k n) (T n)
    let Z (n : ℕ) := ∫ x, g n x
    Tendsto (fun n ↦ (∫ x in U n, |c n * d n x - g n x| * ψ n x) / Z n) atTop (𝓝 0) ∧
      (∀ᶠ n in atTop, c n ≤ 2) := by
  intro c g d U Z
  let M (n : ℕ) : ℝ := (k n + 1 : ℕ)
  let s (n : ℕ) := Real.sqrt (W n)
  let a := 2 * (1 - q) / 9
  let D := 2 * Real.exp (1 / (2 * a))
  have hq₀ : 0 ≤ q := by linarith only [hq]
  have hq₁ : q < 1 := by linarith only [hq']
  have hZ (n : ℕ) : 0 < Z n :=
    integral_pos_of_measurable_pos volume (measurable_openPathFlatGaussianWeight q (k n))
      (integrable_openPathFlatGaussianWeight hq₀ hq₁ (k n)) (fun _ ↦ Real.exp_pos _)
  have hs (n : ℕ) : 0 < s n := Real.sqrt_pos.mpr (hW n)
  obtain ⟨A, C, K, hK, hA, hC, hCmp⟩ := exists_openPathCenteredSignedComparison_mul hq hq'
  have hCoef (F : ℝ) (hF : 0 ≤ F) :
      ∀ᶠ n in atTop, M n * (((F * T n ^ 2 + L) / s n) * K) ^ 2 ≤
        ((F + L) * K) ^ 2 * (M n * T n ^ 4 / W n) := by
    filter_upwards [hT] with n hn
    have hTpow : 1 ≤ T n ^ 2 := one_le_pow₀ hn.1
    have h := mul_le_mul_of_nonneg_left hTpow hL
    have hFL : F * T n ^ 2 + L ≤ (F + L) * T n ^ 2 := by linarith only [h]
    have hM₀ : 0 ≤ M n := by unfold M; positivity
    have ha' : 0 ≤ ((F * T n ^ 2 + L) / s n) * K := by positivity
    calc
      _ ≤ M n * ((((F + L) * T n ^ 2) / s n) * K) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha'
          (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hFL (hs n).le) hK.le) _) hM₀
      _ = _ := by
        rw [mul_pow, div_pow, Real.sq_sqrt (hW n).le]
        ring
  let F (n : ℕ) := ((C + L) * K) ^ 2 * (M n * T n ^ 4 / W n)
  have hF : Tendsto F atTop (𝓝 0) := by simpa only [mul_zero] using hMT.const_mul (((C + L) * K) ^ 2)
  have hExp : Tendsto (fun n ↦ Real.exp (4 * F n) - 1) atTop (𝓝 0) := by
    have h := (Real.continuous_exp.tendsto 0).comp (by simpa only [mul_zero] using hF.const_mul (4 : ℝ))
    simpa only [Function.comp_def, Real.exp_zero, sub_self] using h.sub_const 1
  have hCentral := ((Real.continuous_sqrt.tendsto 0).comp hExp).mul_const (Real.sqrt J)
  simp only [Real.sqrt_zero, zero_mul, Function.comp_def] at hCentral
  refine ⟨?_, ?_⟩
  · refine squeeze_zero' (Eventually.of_forall fun n ↦ div_nonneg
      (integral_nonneg fun x ↦ mul_nonneg (abs_nonneg _) (hψ₀ n x)) (hZ n).le) ?_ hCentral
    filter_upwards [hT, hψ₂, hCoef C hC.le] with n hn hψn hFn
    have hT₀ : 0 ≤ T n := zero_le_one.trans hn.1
    have h := (hCmp (k n) hr (hW n) hT₀ hn.2 hL (hH n) (hLip n)).1 (ψ n) (hψ n) (hψ₀ n) hψn.1
    exact h.trans (mul_le_mul
      (Real.sqrt_le_sqrt (sub_le_sub_right (Real.exp_le_exp.mpr (by linarith only [hFn])) 1))
      (Real.sqrt_le_sqrt hψn.2) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  · let G (n : ℕ) := ((3 * A + L) * K) ^ 2 * (M n * T n ^ 4 / W n)
    have hG : Tendsto G atTop (𝓝 0) := by
      simpa only [mul_zero] using hMT.const_mul (((3 * A + L) * K) ^ 2)
    have hBound := (hM.mul_const (D * (6 * A + L))).add hG
    simp only [zero_mul, add_zero] at hBound
    have hLog : 0 < Real.log 2 := Real.log_pos (by norm_num)
    filter_upwards [hT, hCoef (3 * A) (by positivity), hBound.eventually (Iio_mem_nhds hLog)] with n hn hGn hBoundn
    have hT₀ : 0 ≤ T n := zero_le_one.trans hn.1
    have h := (hCmp (k n) hr (hW n) hT₀ hn.2 hL (hH n) (hLip n)).2
    refine h.trans ((Real.exp_le_exp.mpr ?_).trans_eq (Real.exp_log (by norm_num : (0 : ℝ) < 2)))
    change (M n / s n) * D * (6 * A + L) + M n * (((3 * A * T n ^ 2 + L) / s n) * K) ^ 2 ≤ Real.log 2
    change (M n / s n) * (D * (6 * A + L)) + G n < Real.log 2 at hBoundn
    change _ ≤ G n at hGn
    linarith only [hGn, hBoundn, show (M n / s n) * D * (6 * A + L) =
      (M n / s n) * (D * (6 * A + L)) by ring]

end NHBandPoisson
