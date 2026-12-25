module

public import NHBandPoisson.OpenPathCompensatedCenteredTail

/-! Centering the signed log error extends the open Gaussian comparison to
chain lengths (o(W^{3/5})). -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators Topology

namespace NHBandPoisson

theorem tendsto_openPathCompensatedDensity_centered_of_threeFifthsWidth
    {q r L : ℝ} (hq : 1 / 4 ≤ q) (hq' : q ≤ 1 / 2)
    (hr : 0 ≤ r) (hr' : r ≤ 2 / 3) (hL : 0 ≤ L)
    (k : ℕ → ℕ) (W : ℕ → ℝ) (hW : ∀ n, 1 ≤ W n) (hWidth : Tendsto W atTop atTop)
    (hScale : Tendsto (fun n ↦ ((k n + 1 : ℕ) : ℝ) / (W n) ^ (3 / 5 : ℝ)) atTop (𝓝 0))
    (H : (n : ℕ) → (Fin (k n + 1) → ℝ) → ℝ) (hH : ∀ n, Measurable (H n))
    (hLip : ∀ n x y, |H n x - H n y| ≤ L * ∑ i, |x i - y i|) :
    let f (n : ℕ) := scaledOpenPathCompensatedDensity q r (W n) (H n)
    let T (n : ℕ) := openPathTenthRootCutoff (W n)
    let d (n : ℕ) := Real.exp (-openPathSignedErrorCenter q r (W n) (T n) (H n))
    let g (n : ℕ) := openPathFlatGaussianWeight (n := k n) q
    let Z (n : ℕ) := ∫ x, g n x
    Tendsto (fun n ↦ (∫ x, |d n * f n x - g n x|) / Z n) atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, d n ≤ Real.exp ((2 * (1 - q) / 9) / 16 * (T n) ^ 2) := by
  intro f T d g Z
  let a := 2 * (1 - q) / 9
  let C := openPathCoercivityConstant q
  let D := 2 * Real.exp (1 / (2 * a))
  let M (n : ℕ) : ℝ := (k n + 1 : ℕ)
  let s (n : ℕ) := Real.sqrt (W n)
  let u (n : ℕ) := T n ^ 2
  let R (n : ℕ) := T n / s n
  let U (n : ℕ) := openPathIncrementCube (k n) (T n)
  let e' (n : ℕ) := Real.exp (-(a / 16 * u n))
  have hq₀ : 0 ≤ q := by linarith only [hq]
  have hq₁ : q < 1 := by linarith only [hq']
  have hq₂ : q < 2 / 3 := by linarith only [hq']
  have hr₁ : r ≤ 1 := by linarith only [hr']
  have ha : 0 < a := by unfold a; positivity [sub_pos.mpr hq₁]
  have hC : 0 < C := openPathCoercivityConstant_pos hq₂
  have hWp (n : ℕ) : 0 < W n := zero_lt_one.trans_le (hW n)
  have hT₁ (n : ℕ) : 1 ≤ T n := one_le_openPathTenthRootCutoff (hW n)
  have hT (n : ℕ) : 0 < T n := zero_lt_one.trans_le (hT₁ n)
  have hs (n : ℕ) : 0 < s n := Real.sqrt_pos.mpr (hWp n)
  have hT₅ (n : ℕ) : T n ^ 5 = s n := openPathTenthRootCutoff_pow_five (hWp n).le
  have hu (n : ℕ) : 1 ≤ u n := one_le_pow₀ (hT₁ n)
  have hSL : Tendsto s atTop atTop := Real.tendsto_sqrt_atTop.comp hWidth
  have hR₁ (n : ℕ) : R n ≤ 1 := by
    unfold R
    rw [← hT₅]
    exact (div_le_one (pow_pos (hT n) _)).2 (le_self_pow₀ (hT₁ n) (by norm_num))
  have hScale' : Tendsto (fun n ↦ M n / T n ^ 6) atTop (𝓝 0) := by
    refine hScale.congr fun n ↦ ?_
    change M n / W n ^ (3 / 5 : ℝ) = M n / T n ^ 6
    rw [openPathTenthRootCutoff_pow_six (hWp n).le]
  have hMW := tendsto_length_div_width_of_threeFifthsWidth k W hW hScale
  have hLip₀ (n : ℕ) (y : Fin (k n + 1) → ℝ) : |H n y - H n 0| ≤ L * ∑ i, |y i| := by
    simpa only [Pi.zero_apply, sub_zero] using hLip n y 0
  have hgI (n : ℕ) : Integrable (g n) := integrable_openPathFlatGaussianWeight hq₀ hq₁ (k n)
  have hZ (n : ℕ) : 0 < Z n :=
    integral_pos_of_measurable_pos volume (measurable_openPathFlatGaussianWeight q (k n)) (hgI n)
      (fun _ ↦ Real.exp_pos _)
  obtain ⟨A, B, K, hK, hA, hB, hCenter⟩ := exists_openPathCenteredSignedComparison hq hq'
  have hCoeff {P : ℝ} (hP : 0 ≤ P) (n : ℕ) :
      M n * (((P * T n ^ 2 + L) / s n) * K) ^ 2 ≤ ((P + L) * K) ^ 2 * (M n / T n ^ 6) := by
    have hL' := le_mul_of_one_le_right hL (hu n)
    have hPL : ((P * T n ^ 2 + L) / s n) * K ≤ (((P + L) * T n ^ 2) / s n) * K :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by change L ≤ L * T n ^ 2 at hL'; linarith only [hL'])
        (hs n).le) hK.le
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hPL 2) (Nat.cast_nonneg _)).trans_eq ?_
    rw [← hT₅]
    field_simp [(hT n).ne']
    ring
  have hCen (n : ℕ) := hCenter (k n) ⟨hr, hr₁⟩ (hWp n) (hT n).le (hR₁ n) hL (hH n) (hLip n)
  have hIn : Tendsto (fun n ↦ (∫ x in U n, |d n * f n x - g n x|) / Z n) atTop (𝓝 0) := by
    let J := 4 * ((B + L) * K) ^ 2
    have h := hScale'.const_mul J
    rw [mul_zero] at h
    have h' : Tendsto (fun n ↦ Real.exp (J * (M n / T n ^ 6)) - 1) atTop (𝓝 0) := by
      simpa only [Function.comp_def, Real.exp_zero, sub_self] using ((Real.continuous_exp.tendsto 0).comp h).sub_const 1
    have hS := (Real.continuous_sqrt.tendsto 0).comp h'
    rw [Real.sqrt_zero] at hS
    refine squeeze_zero (fun n ↦ div_nonneg (integral_nonneg fun _ ↦ abs_nonneg _) (hZ n).le) (fun n ↦ ?_) hS
    refine (hCen n).1.trans (Real.sqrt_le_sqrt (sub_le_sub_right (Real.exp_le_exp.mpr ?_) _))
    change 4 * M n * (((B * T n ^ 2 + L) / s n) * K) ^ 2 ≤ J * (M n / T n ^ 6)
    calc
      _ = 4 * (M n * (((B * T n ^ 2 + L) / s n) * K) ^ 2) := by ring
      _ ≤ 4 * (((B + L) * K) ^ 2 * (M n / T n ^ 6)) :=
        mul_le_mul_of_nonneg_left (hCoeff hB.le n) (by norm_num)
      _ = _ := by unfold J; ring
  have hGauge : ∀ᶠ n in atTop, d n ≤ Real.exp (a / 16 * u n) := by
    let J := D * (6 * A + L) + ((3 * A + L) * K) ^ 2
    have h := hScale'.const_mul J
    rw [mul_zero] at h
    filter_upwards [h.eventually (Iio_mem_nhds (by positivity : 0 < a / 16))] with n hn
    refine (hCen n).2.trans (Real.exp_le_exp.mpr ?_)
    have hMn : 0 ≤ M n := Nat.cast_nonneg _
    have hST : s n * u n ≥ T n ^ 6 := by
      rw [← hT₅, show u n = T n ^ 2 from rfl, ← pow_add]
      exact pow_le_pow_right₀ (hT₁ n) (by norm_num)
    have hQ₁ : (M n / s n) * D * (6 * A + L) ≤ D * (6 * A + L) * (M n / T n ^ 6) * u n := by
      have h' := div_le_div_of_nonneg_left hMn (pow_pos (hT n) _) hST
      have hU := (div_le_iff₀ (zero_lt_one.trans_le (hu n))).mp
        (show (M n / s n) / u n ≤ M n / T n ^ 6 by rwa [div_div])
      calc
        _ = (D * (6 * A + L)) * (M n / s n) := by ring
        _ ≤ (D * (6 * A + L)) * ((M n / T n ^ 6) * u n) :=
          mul_le_mul_of_nonneg_left hU (by positivity)
        _ = _ := by ring
    have hQ₂ := (hCoeff (show 0 ≤ 3 * A by positivity) n).trans
      (le_mul_of_one_le_right (by positivity : 0 ≤ ((3 * A + L) * K) ^ 2 * (M n / T n ^ 6)) (hu n))
    have hSum := add_le_add hQ₁ hQ₂
    refine hSum.trans ?_
    change J * (M n / T n ^ 6) < a / 16 at hn
    unfold J at hn
    linarith only [mul_le_mul_of_nonneg_right hn.le (zero_le_one.trans (hu n))]
  refine ⟨?_, hGauge⟩
  have hfI : ∀ᶠ n in atTop, Integrable (f n) := by
    filter_upwards [(hSL.const_mul_atTop (half_pos hC)).eventually_ge_atTop L] with n hn
    exact integrable_scaledOpenPathCompensatedDensity hq₀ hq₂ hr hr' (hW n) hn (hH n) (hLip₀ n)
  have hFOut : Tendsto (fun n ↦ (∫ x in (U n)ᶜ, d n * f n x) / Z n) atTop (𝓝 0) := by
    have hRel := tendsto_openPathCompensatedDensity_centered_tail_of_threeFifthsWidth hq hq' hr hr' hL
      k W hW hWidth hScale H hH hLip₀ d (fun _ ↦ (Real.exp_pos _).le) hGauge
    have h := hRel.mul hMW
    rw [mul_zero] at h
    exact h.congr fun n ↦ by
      change ((∫ x in (U n)ᶜ, d n * f n x) / Z n / (M n / W n)) * (M n / W n) = _
      rw [div_mul_cancel₀ _ (ne_of_gt (div_pos (by positivity) (hWp n)))]
  have hENum : Tendsto (fun n ↦ 2 * M n * e' n) atTop (𝓝 0) := by
    have h := (tendsto_width_pow_mul_exp_neg_openPathTenthRootCutoff_sq W hW hWidth 1
      (by positivity : 0 < a / 16)).const_mul (2 : ℝ)
    rw [mul_zero] at h
    have h' : Tendsto (fun n ↦ 2 * W n * e' n) atTop (𝓝 0) := h.congr fun n ↦ by
      change 2 * (W n ^ 1 * e' n) = _
      rw [pow_one, mul_assoc]
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ by positivity) ?_ h'
    filter_upwards [hMW.eventually (Iio_mem_nhds zero_lt_one)] with n hn
    have hm : M n ≤ W n := by simpa only [one_mul] using ((div_lt_iff₀ (hWp n)).mp hn).le
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm (by norm_num)) (Real.exp_pos _).le
  have hGOut : Tendsto (fun n ↦ (∫ x in (U n)ᶜ, g n x) / Z n) atTop (𝓝 0) := by
    refine squeeze_zero (fun n ↦ div_nonneg (integral_nonneg fun _ ↦ (Real.exp_pos _).le) (hZ n).le) (fun n ↦ ?_) hENum
    have h := setIntegral_openPathWidenedGaussianWeight_cube_compl_le hq₀ hq₁ (b := 0) le_rfl
      (by norm_num) (hT n).le (k n)
    simp only [openPathWidenedGaussianWeight, sub_zero, Real.sqrt_one, one_smul, zero_mul, zero_sub] at h
    apply (div_le_iff₀ (hZ n)).mpr
    exact h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by
      change -(a * u n / 4) ≤ -(a / 16 * u n)
      linarith only [mul_nonneg ha.le (zero_le_one.trans (hu n))])) (by positivity : 0 ≤ 2 * M n)) (hZ n).le)
  have h := (hIn.add hFOut).add hGOut
  simp only [add_zero] at h
  refine squeeze_zero' (Eventually.of_forall fun n ↦ div_nonneg (integral_nonneg fun _ ↦ abs_nonneg _) (hZ n).le) ?_ h
  filter_upwards [hfI] with n hn
  have hU : MeasurableSet (U n) := measurableSet_openPathIncrementCube _ _
  have hf : Integrable (fun x ↦ d n * f n x) := hn.const_mul _
  have hG := hgI n
  have hAbs : Integrable (fun x ↦ |d n * f n x - g n x|) := (hf.sub hG).abs
  have hOut : (∫ x in (U n)ᶜ, |d n * f n x - g n x|) ≤
      (∫ x in (U n)ᶜ, d n * f n x) + (∫ x in (U n)ᶜ, g n x) := by
    rw [← integral_add hf.integrableOn hG.integrableOn]
    exact integral_mono hAbs.integrableOn (hf.add hG).integrableOn fun x ↦
      (abs_sub _ _).trans_eq (by
        rw [abs_of_nonneg (show 0 ≤ d n * f n x from mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le),
          abs_of_nonneg (show 0 ≤ g n x from (Real.exp_pos _).le)])
  rw [← integral_add_compl hU hAbs, add_div]
  apply (add_le_add le_rfl ((div_le_div_of_nonneg_right hOut (hZ n).le).trans_eq (add_div _ _ _))).trans_eq
  ring

end NHBandPoisson
