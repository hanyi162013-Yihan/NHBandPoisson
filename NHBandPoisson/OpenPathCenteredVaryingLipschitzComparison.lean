module

public import NHBandPoisson.OpenPathCenteredWidthCutoff

/-! The centered comparison on the tenth-root cube tolerates a
prefactor Lipschitz constant growing linearly with its scaled radius. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators Topology

namespace NHBandPoisson

theorem tendsto_openPathCompensatedDensity_centered_varyingLipschitz_weighted_cube
    {q r L₀ L₁ J : ℝ} (hq : 1 / 4 ≤ q) (hq' : q ≤ 1 / 2) (hr : r ∈ Icc 0 1)
    (hL₀ : 0 ≤ L₀) (hL₁ : 0 ≤ L₁) (k : ℕ → ℕ) (W : ℕ → ℝ)
    (hW : ∀ n, 1 ≤ W n)
    (hScale : Tendsto (fun n ↦ ((k n + 1 : ℕ) : ℝ) / W n ^ (3 / 5 : ℝ)) atTop (𝓝 0))
    (H ψ : (n : ℕ) → (Fin (k n + 1) → ℝ) → ℝ)
    (hH : ∀ n, Measurable (H n))
    (hLip : ∀ᶠ n in atTop, ∀ x y, |H n x - H n y| ≤
      (L₀ + L₁ * openPathTenthRootCutoff (W n)) * ∑ i, |x i - y i|)
    (hψ : ∀ n, Measurable (ψ n)) (hψ₀ : ∀ n x, 0 ≤ ψ n x)
    (hψ₂ : ∀ᶠ n in atTop, Integrable (fun x ↦ ψ n x ^ 2)
        ((openPathFlatQuadraticIncrementLaw q 1 (k n)).map (fun x ↦ x.ofLp)) ∧
      (∫ x, ψ n x ^ 2 ∂((openPathFlatQuadraticIncrementLaw q 1 (k n)).map (fun x ↦ x.ofLp))) ≤ J) :
    let T (n : ℕ) := openPathTenthRootCutoff (W n)
    let c (n : ℕ) := Real.exp (-openPathSignedErrorCenter q r (W n) (T n) (H n))
    let g (n : ℕ) := openPathFlatGaussianWeight (n := k n) q
    let d (n : ℕ) := scaledOpenPathCompensatedDensity q r (W n) (H n)
    let U (n : ℕ) := openPathIncrementCube (k n) (T n)
    let Z (n : ℕ) := ∫ x, g n x
    Tendsto (fun n ↦ (∫ x in U n, |c n * d n x - g n x| * ψ n x) / Z n) atTop (𝓝 0) ∧
      (∀ᶠ n in atTop, c n ≤ Real.exp ((2 * (1 - q) / 9) / 16 * (T n) ^ 2)) := by
  intro T c g d U Z
  let M (n : ℕ) : ℝ := (k n + 1 : ℕ)
  let s (n : ℕ) := Real.sqrt (W n)
  let L (n : ℕ) := L₀ + L₁ * T n
  let a := 2 * (1 - q) / 9
  let D := 2 * Real.exp (1 / (2 * a))
  have hq₀ : 0 ≤ q := by linarith only [hq]
  have hq₁ : q < 1 := by linarith only [hq']
  have ha : 0 < a := by unfold a; positivity [sub_pos.mpr hq₁]
  have hZ (n : ℕ) : 0 < Z n :=
    integral_pos_of_measurable_pos volume (measurable_openPathFlatGaussianWeight q (k n))
      (integrable_openPathFlatGaussianWeight hq₀ hq₁ (k n)) (fun _ ↦ Real.exp_pos _)
  have hWp (n : ℕ) : 0 < W n := zero_lt_one.trans_le (hW n)
  have hs (n : ℕ) : 0 < s n := Real.sqrt_pos.mpr (hWp n)
  have hT₁ (n : ℕ) : 1 ≤ T n := one_le_openPathTenthRootCutoff (hW n)
  have hT (n : ℕ) : 0 < T n := zero_lt_one.trans_le (hT₁ n)
  have hu (n : ℕ) : 1 ≤ T n ^ 2 := one_le_pow₀ (hT₁ n)
  have hT₅ (n : ℕ) : T n ^ 5 = s n := openPathTenthRootCutoff_pow_five (hWp n).le
  have hR (n : ℕ) : T n / s n ≤ 1 := by
    rw [← hT₅]
    exact (div_le_one (pow_pos (hT n) _)).mpr (le_self_pow₀ (hT₁ n) (by norm_num))
  have hL (n : ℕ) : 0 ≤ L n := by unfold L; positivity [(hT n).le]
  have hScale' : Tendsto (fun n ↦ M n / T n ^ 6) atTop (𝓝 0) := hScale.congr fun n ↦ by
    change M n / W n ^ (3 / 5 : ℝ) = M n / T n ^ 6
    rw [openPathTenthRootCutoff_pow_six (hWp n).le]
  obtain ⟨A, C, K, hK, hA, hC, hCmp⟩ := exists_openPathCenteredSignedComparison_mul hq hq'
  have hCoef (P : ℝ) (hP : 0 ≤ P) (n : ℕ) :
      M n * (((P * T n ^ 2 + L n) / s n) * K) ^ 2 ≤
        ((P + L₀ + L₁) * K) ^ 2 * (M n / T n ^ 6) := by
    have hF : P * T n ^ 2 + L n ≤ (P + L₀ + L₁) * T n ^ 2 := by
      have h₀ := mul_le_mul_of_nonneg_left (hu n) hL₀
      have h₁ := mul_le_mul_of_nonneg_left
        (le_self_pow₀ (hT₁ n) (by norm_num : (2 : ℕ) ≠ 0)) hL₁
      unfold L
      linarith only [h₀, h₁]
    have hM₀ : 0 ≤ M n := by unfold M; positivity
    calc
      _ ≤ M n * ((((P + L₀ + L₁) * T n ^ 2) / s n) * K) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity [hL n, (hT n).le])
          (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hF (hs n).le) hK.le) _) hM₀
      _ = _ := by
        rw [← hT₅]
        field_simp [(hT n).ne']
  let E (n : ℕ) := ((C + L₀ + L₁) * K) ^ 2 * (M n / T n ^ 6)
  have hE : Tendsto E atTop (𝓝 0) := by simpa only [mul_zero] using hScale'.const_mul (((C + L₀ + L₁) * K) ^ 2)
  have hExp : Tendsto (fun n ↦ Real.exp (4 * E n) - 1) atTop (𝓝 0) := by
    have h := (Real.continuous_exp.tendsto 0).comp (by simpa only [mul_zero] using hE.const_mul (4 : ℝ))
    simpa only [Function.comp_def, Real.exp_zero, sub_self] using h.sub_const 1
  have hCL := ((Real.continuous_sqrt.tendsto 0).comp hExp).mul_const (Real.sqrt J)
  simp only [Real.sqrt_zero, zero_mul, Function.comp_def] at hCL
  refine ⟨?_, ?_⟩
  · refine squeeze_zero' (Eventually.of_forall fun n ↦ div_nonneg
      (integral_nonneg fun x ↦ mul_nonneg (abs_nonneg _) (hψ₀ n x)) (hZ n).le) ?_ hCL
    filter_upwards [hLip, hψ₂] with n hn hψn
    have h := (hCmp (k n) hr (hWp n) (hT n).le (hR n) (hL n) (hH n) hn).1 (ψ n) (hψ n) (hψ₀ n) hψn.1
    have hEn : M n * (((C * T n ^ 2 + L n) / s n) * K) ^ 2 ≤ E n := hCoef C hC.le n
    exact h.trans (mul_le_mul
      (Real.sqrt_le_sqrt (sub_le_sub_right (Real.exp_le_exp.mpr (by linarith only [hEn])) 1))
      (Real.sqrt_le_sqrt hψn.2) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  · let J' := D * (6 * A + L₀ + L₁) + ((3 * A + L₀ + L₁) * K) ^ 2
    have hBound := hScale'.const_mul J'
    rw [mul_zero] at hBound
    filter_upwards [hLip, hBound.eventually (Iio_mem_nhds (by positivity : 0 < a / 16))]
      with n hn hJ'n
    refine (hCmp (k n) hr (hWp n) (hT n).le (hR n) (hL n) (hH n) hn).2.trans (Real.exp_le_exp.mpr ?_)
    have hBound₀ : 6 * A + L n ≤ (6 * A + L₀ + L₁) * T n := by
      have h := mul_le_mul_of_nonneg_left (hT₁ n) (show 0 ≤ 6 * A + L₀ by positivity)
      unfold L
      linarith only [h]
    have hScaleEq : M n / s n * T n = M n / T n ^ 6 * T n ^ 2 := by
      rw [← hT₅]
      field_simp [(hT n).ne']
    have hLin : M n / s n * D * (6 * A + L n) ≤
        (D * (6 * A + L₀ + L₁)) * (M n / T n ^ 6) * T n ^ 2 := by
      refine (mul_le_mul_of_nonneg_left hBound₀ (by unfold M D; positivity)).trans_eq ?_
      calc
        _ = (D * (6 * A + L₀ + L₁)) * (M n / s n * T n) := by ring
        _ = _ := by rw [hScaleEq]; ring
    have hQuad := (hCoef (3 * A) (by positivity) n).trans
      (le_mul_of_one_le_right (by unfold M; positivity) (hu n))
    have hSum := add_le_add hLin hQuad
    change J' * (M n / T n ^ 6) < a / 16 at hJ'n
    have hJ' := mul_le_mul_of_nonneg_right hJ'n.le (sq_nonneg (T n))
    change (M n / s n) * D * (6 * A + L n) + M n * (((3 * A * T n ^ 2 + L n) / s n) * K) ^ 2 ≤ a / 16 * T n ^ 2
    exact hSum.trans (by convert hJ' using 1; unfold J'; ring)

end NHBandPoisson
