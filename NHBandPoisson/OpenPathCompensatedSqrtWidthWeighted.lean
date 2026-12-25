module

public import NHBandPoisson.OpenPathClippedCubicWeightedComparison
public import NHBandPoisson.OpenPathCompensatedSqrtWidth
public import NHBandPoisson.OpenPathCompensatedEndpointTilt

/-! Transfer moments from the flat Gaussian to the compensated open law
using an (L^2) bound in the central cube and tilted shell tails. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators Topology

namespace NHBandPoisson

theorem tendsto_integral_openPathCompensatedDensity_sub_gaussian_mul_of_sqrtWidth
    {q r L B t J : ℝ} (hq : 1 / 4 ≤ q) (hq' : q ≤ 1 / 2)
    (hr : 0 ≤ r) (hr' : r ≤ 2 / 3) (hL : 0 ≤ L) (_hB : 0 ≤ B) (_hJ : 0 ≤ J)
    (k : ℕ → ℕ) (W : ℕ → ℝ) (hW : ∀ n, 1 ≤ W n) (hWidth : Tendsto W atTop atTop)
    (hScale : Tendsto (fun n ↦ ((k n + 1 : ℕ) : ℝ) / Real.sqrt (W n)) atTop (𝓝 0))
    (H ψ : (n : ℕ) → (Fin (k n + 1) → ℝ) → ℝ) (hH : ∀ n, Measurable (H n))
    (hLip : ∀ n y, |H n y - H n 0| ≤ L * ∑ i, |y i|)
    (hψ : ∀ n, Measurable (ψ n)) (hψ₀ : ∀ n x, 0 ≤ ψ n x)
    (hψBd : ∀ n x, ψ n x ≤ (B / (((k n + 1 : ℕ) : ℝ) / W n)) *
        (Real.exp (t * scaledOpenPathEndpoint (W n) x) + Real.exp (-t * scaledOpenPathEndpoint (W n) x)))
    (hψ₂ : ∀ᶠ n in atTop, Integrable (fun x ↦ ψ n x ^ 2)
        ((openPathFlatQuadraticIncrementLaw q 1 (k n)).map (fun x ↦ x.ofLp)))
    (hψInt : ∀ᶠ n in atTop, (∫ x, ψ n x ^ 2
        ∂((openPathFlatQuadraticIncrementLaw q 1 (k n)).map (fun x ↦ x.ofLp))) ≤ J) :
    let f (n : ℕ) := scaledOpenPathCompensatedDensity q r (W n) (H n)
    let g (n : ℕ) := openPathFlatGaussianWeight (n := k n) q
    let Z (n : ℕ) := ∫ x, g n x
    (∀ᶠ n in atTop, Integrable (fun x ↦ f n x * ψ n x) ∧ Integrable (fun x ↦ g n x * ψ n x)) ∧
      Tendsto (fun n ↦ ((∫ x, f n x * ψ n x) - (∫ x, g n x * ψ n x)) / Z n) atTop (𝓝 0) := by
  intro f g Z
  let a := 2 * (1 - q) / 9
  let C := openPathCoercivityConstant q
  let s (n : ℕ) := Real.sqrt (W n)
  let u (n : ℕ) := Real.sqrt (s n)
  let T (n : ℕ) := openPathEighthRootCutoff (W n)
  let R (n : ℕ) := T n / s n
  let U (n : ℕ) := openPathIncrementCube (k n) (T n)
  let M (n : ℕ) : ℝ := (k n + 1 : ℕ)
  let p (n : ℕ) := M n / W n
  let μ (n : ℕ) := (openPathFlatQuadraticIncrementLaw q 1 (k n)).map (fun x ↦ x.ofLp)
  let H' (v : ℝ) (n : ℕ) (y : Fin (k n + 1) → ℝ) := H n y + openPathEndpointLogTilt v y
  let F (v : ℝ) (n : ℕ) := scaledOpenPathCompensatedDensity q r (W n) (H' v n)
  have hq₀ : 0 ≤ q := by linarith only [hq]
  have hq₁ : q < 1 := by linarith only [hq']
  have hq₂ : q < 2 / 3 := by linarith only [hq']
  have ha : 0 < a := by unfold a; positivity [sub_pos.mpr hq₁]
  have hC : 0 < C := openPathCoercivityConstant_pos hq₂
  have hWp (n : ℕ) : 0 < W n := zero_lt_one.trans_le (hW n)
  have hp (n : ℕ) : 0 < p n := div_pos (by positivity) (hWp n)
  have hs (n : ℕ) : 0 < s n := Real.sqrt_pos.mpr (hWp n)
  have hs₁ (n : ℕ) : 1 ≤ s n := by unfold s; simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt (hW n)
  have hu₁ (n : ℕ) : 1 ≤ u n := by unfold u; simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt (hs₁ n)
  have hT (n : ℕ) : 0 ≤ T n := Real.sqrt_nonneg _
  have hS₂ (n : ℕ) : s n ^ 2 = W n := Real.sq_sqrt (hWp n).le
  have hU₂ (n : ℕ) : u n ^ 2 = s n := Real.sq_sqrt (hs n).le
  have hT₂ (n : ℕ) : T n ^ 2 = u n := Real.sq_sqrt (Real.sqrt_nonneg _)
  have hR₁ (n : ℕ) : R n ≤ 1 := by
    have hUs : u n ≤ s n := by
      rw [← hU₂]
      exact le_self_pow₀ (hu₁ n) (by norm_num)
    have hT' : 1 ≤ T n := by
      change 1 ≤ Real.sqrt (u n)
      simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt (hu₁ n)
    have hTu : T n ≤ u n := by
      rw [← hT₂]
      exact le_self_pow₀ hT' (by norm_num)
    exact (div_le_iff₀ (hs n)).mpr (by simpa only [one_mul] using hTu.trans hUs)
  have hSL : Tendsto s atTop atTop := Real.tendsto_sqrt_atTop.comp hWidth
  have hUL : Tendsto u atTop atTop := Real.tendsto_sqrt_atTop.comp hSL
  have hgI (n : ℕ) : Integrable (g n) := integrable_openPathFlatGaussianWeight hq₀ hq₁ (k n)
  have hgM (n : ℕ) : Measurable (g n) := measurable_openPathFlatGaussianWeight q (k n)
  have hg₀ (n : ℕ) (x : Fin (k n + 1) → ℝ) : 0 < g n x := Real.exp_pos _
  have hZ (n : ℕ) : 0 < Z n := integral_pos_of_measurable_pos volume (hgM n) (hgI n) (hg₀ n)
  have hQ (n : ℕ) : μ n = (normalizedPositiveDensityLaw volume (g n) (hgM n) (hgI n) (hg₀ n) : Measure _) :=
    openPathFlatQuadraticIncrementLaw_ofLp_eq_normalized_density hq₀ hq₁ (k n) (hgI n)
  have hGs : ∀ᶠ n in atTop, Integrable (fun x ↦ g n x * ψ n x ^ 2) ∧
      (∫ x, g n x * ψ n x ^ 2) ≤ Z n * J := by
    filter_upwards [hψ₂, hψInt] with n hn hj
    change Integrable (fun x ↦ ψ n x ^ 2) (μ n) at hn
    have h := integrable_mul_normalizedPositiveDensityLaw volume (hgM n) (hgI n) (hg₀ n) (hQ n ▸ hn)
    rw [← hQ n] at h
    exact ⟨h.1, h.2.le.trans (mul_le_mul_of_nonneg_left hj (hZ n).le)⟩
  have hGm : ∀ᶠ n in atTop, Integrable (fun x ↦ g n x * ψ n x) := by
    filter_upwards [hGs] with n hn
    refine ((hgI n).add hn.1).mono' ((hgM n).mul (hψ n)).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (hg₀ n x).le (hψ₀ n x)), Pi.add_apply]
    exact (mul_le_mul_of_nonneg_left (show ψ n x ≤ 1 + ψ n x ^ 2 from
      by nlinarith only [sq_nonneg (ψ n x - 1)]) (hg₀ n x).le).trans_eq (by ring)
  have hH' (v : ℝ) (n : ℕ) : Measurable (H' v n) :=
    (hH n).add (measurable_openPathEndpointLogTilt (k n) v)
  have hLip' (v : ℝ) (n : ℕ) (y : Fin (k n + 1) → ℝ) :
      |H' v n y - H' v n 0| ≤ (L + |v|) * ∑ i, |y i| := by
    rw [show H' v n y - H' v n 0 = (H n y - H n 0) +
      (openPathEndpointLogTilt v y - openPathEndpointLogTilt (n := k n) v 0) by unfold H'; ring, add_mul]
    exact (abs_add_le _ _).trans (add_le_add (hLip n y) (abs_openPathEndpointLogTilt_sub_zero_le v y))
  have hTail (v : ℝ) : Tendsto (fun n ↦ (∫ x in (U n)ᶜ, F v n x) / Z n / p n) atTop (𝓝 0) :=
    (tendsto_openPathCompensatedDensity_integrals_of_sqrtWidth hq hq' hr hr'
      (add_nonneg hL (abs_nonneg v)) k W hW hWidth hScale (H' v) (hH' v) (hLip' v)).2
  have hI (v : ℝ) : ∀ᶠ n in atTop, Integrable (F v n) := by
    filter_upwards [(hSL.const_mul_atTop (half_pos hC)).eventually_ge_atTop (L + |v|)] with n hn
    exact integrable_scaledOpenPathCompensatedDensity hq₀ hq₂ hr hr' (hW n) hn (hH' v n) (hLip' v n)
  have hfDom (n : ℕ) (x : Fin (k n + 1) → ℝ) :
      f n x * ψ n x ≤ (B / p n) * (F t n x + F (-t) n x) := by
    unfold F H'
    rw [scaledOpenPathCompensatedDensity_add_endpointTilt, scaledOpenPathCompensatedDensity_add_endpointTilt]
    exact (mul_le_mul_of_nonneg_left (hψBd n x) (Real.exp_pos _).le).trans_eq (by
      change f n x * ((B / p n) * _) = (B / p n) * (f n x * _ + f n x * _)
      ring)
  have hFm : ∀ᶠ n in atTop, Integrable (fun x ↦ f n x * ψ n x) := by
    filter_upwards [hI t, hI (-t)] with n hP hN
    refine ((hP.add hN).const_mul (B / p n)).mono'
      ((measurable_scaledOpenPathCompensatedDensity q r (W n) (hH n)).mul (hψ n)).aestronglyMeasurable ?_
    refine ae_of_all _ fun x ↦ ?_
    change ‖f n x * ψ n x‖ ≤ (B / p n) * (F t n x + F (-t) n x)
    rw [Real.norm_of_nonneg (mul_nonneg (show 0 ≤ f n x from (Real.exp_pos _).le) (hψ₀ n x))]
    exact hfDom n x
  have hfOut : Tendsto (fun n ↦ (∫ x in (U n)ᶜ, f n x * ψ n x) / Z n) atTop (𝓝 0) := by
    have h := ((hTail t).add (hTail (-t))).const_mul B
    simp only [add_zero, mul_zero] at h
    refine squeeze_zero' (Eventually.of_forall fun n ↦ div_nonneg (integral_nonneg fun x ↦
      mul_nonneg (Real.exp_pos _).le (hψ₀ n x)) (hZ n).le) ?_ h
    filter_upwards [hFm, hI t, hI (-t)] with n hx hP hN
    have hPS : IntegrableOn (F t n) (U n)ᶜ := hP.integrableOn
    have hNS : IntegrableOn (F (-t) n) (U n)ᶜ := hN.integrableOn
    have hJ := integral_mono hx.integrableOn ((hPS.add hNS).const_mul (B / p n)) (hfDom n)
    change _ ≤ ∫ x in (U n)ᶜ, (B / p n) * (F t n x + F (-t) n x) at hJ
    rw [integral_const_mul, integral_add hPS hNS] at hJ
    exact (div_le_div_of_nonneg_right hJ (hZ n).le).trans_eq (by ring)
  have hRawOut (n : ℕ) : (∫ x in (U n)ᶜ, g n x) ≤ 2 * M n * Real.exp (-(a * u n / 4)) * Z n := by
    have h := setIntegral_openPathWidenedGaussianWeight_cube_compl_le hq₀ hq₁ (b := 0) le_rfl
      (by norm_num) (hT n) (k n)
    simpa only [openPathWidenedGaussianWeight, sub_zero, Real.sqrt_one, one_smul, zero_mul, zero_sub, hT₂] using h
  have hgOut : Tendsto (fun n ↦ (∫ x in (U n)ᶜ, g n x * ψ n x) / Z n) atTop (𝓝 0) := by
    have hTail' : Tendsto (fun n ↦ 2 * (W n) ^ 2 * Real.exp (-(a * u n / 4))) atTop (𝓝 0) := by
      have h := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 8 (a / 4)
        (by positivity)).comp hUL).const_mul (2 : ℝ)
      rw [mul_zero] at h
      refine h.congr fun n ↦ ?_
      change 2 * (u n ^ (8 : ℝ) * Real.exp (-(a / 4) * u n)) = _
      rw [show (8 : ℝ) = ((8 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
        show u n ^ 8 = (((u n ^ 2) ^ 2) ^ 2) by ring, hU₂, hS₂, ← mul_assoc]
      congr 1
      ring_nf
    have h := hTail'.add ((tendsto_inv_atTop_zero.comp hWidth).const_mul J)
    simp only [mul_zero, add_zero] at h
    refine squeeze_zero' (Eventually.of_forall fun n ↦ div_nonneg (integral_nonneg fun x ↦
      mul_nonneg (hg₀ n x).le (hψ₀ n x)) (hZ n).le) ?_ h
    filter_upwards [hGs, hGm, hScale.eventually (Iio_mem_nhds zero_lt_one)] with n h₂ h₁ hm
    have hm₁ : M n ≤ W n := by
      have hm' : M n / s n < 1 := hm
      have h := (div_lt_iff₀ (hs n)).mp hm'
      rw [one_mul] at h
      exact h.le.trans (by rw [← hS₂]; exact le_self_pow₀ (hs₁ n) (by norm_num))
    have hgDom (x : Fin (k n + 1) → ℝ) :
        g n x * ψ n x ≤ W n * g n x + (g n x * ψ n x ^ 2) / W n := by
      have h : ψ n x * W n ≤ W n * W n + ψ n x ^ 2 :=
        by nlinarith only [sq_nonneg (ψ n x - W n), sq_nonneg (W n), sq_nonneg (ψ n x)]
      exact (mul_le_mul_of_nonneg_left ((le_div_iff₀ (hWp n)).mpr h) (hg₀ n x).le).trans_eq (by
        field_simp [(hWp n).ne'])
    have hDom : (∫ x in (U n)ᶜ, g n x * ψ n x) ≤
        ∫ x in (U n)ᶜ, W n * g n x + (g n x * ψ n x ^ 2) / W n :=
      integral_mono h₁.integrableOn (((hgI n).const_mul (W n)).add (h₂.1.div_const (W n))).integrableOn hgDom
    rw [integral_add ((hgI n).const_mul _).integrableOn (h₂.1.div_const _).integrableOn,
      integral_const_mul, integral_div] at hDom
    have hG₂ : (∫ x in (U n)ᶜ, g n x * ψ n x ^ 2) ≤ Z n * J :=
      (setIntegral_le_integral h₂.1 (ae_of_all _ fun x ↦ mul_nonneg (hg₀ n x).le (sq_nonneg _))).trans h₂.2
    have hRaw : (∫ x in (U n)ᶜ, g n x) ≤ 2 * W n * Real.exp (-(a * u n / 4)) * Z n :=
      (hRawOut n).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hm₁ (by norm_num)) (Real.exp_pos _).le) (hZ n).le)
    exact (div_le_div_of_nonneg_right (hDom.trans (add_le_add
      (mul_le_mul_of_nonneg_left hRaw (hWp n).le) (div_le_div_of_nonneg_right hG₂ (hWp n).le))) (hZ n).le).trans_eq (by
        simp only [Function.comp_apply]
        field_simp [(hZ n).ne', (hWp n).ne'])
  obtain ⟨K, hK, hCenter⟩ := exists_setIntegral_abs_scaledOpenPathCompensatedDensity_sub_gaussian_cube_mul_le hq hq'
  obtain ⟨A, hA, hCubic⟩ := exists_openPathCompensatedEnergy_cubic_error_sumCubes
  let D := 2 * Real.exp (1 / (2 * a))
  let b := D * (6 * (2 * A) + 2 * L) + ((3 * (2 * A) + 2 * L) * K) ^ 2
  have hCoeff (n : ℕ) : (M n / s n) * D * (6 * (2 * A) + 2 * L) +
      M n * (((3 * (2 * A) * T n ^ 2 + 2 * L) / s n) * K) ^ 2 ≤ b * (M n / s n) := by
    rw [hT₂]
    have hL' : 2 * L ≤ 2 * L * u n := le_mul_of_one_le_right (by positivity) (hu₁ n)
    have hBound : ((3 * (2 * A) * u n + 2 * L) / s n) * K ≤
        (((3 * (2 * A) + 2 * L) * u n) / s n) * K :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by linarith only [hL']) (hs n).le) hK.le
    refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) hBound 2) (Nat.cast_nonneg _))).trans_eq ?_
    unfold b
    rw [mul_pow, div_pow, mul_pow, hU₂]
    field_simp [(hs n).ne']
    ring
  have hCentral : Tendsto (fun n ↦ (∫ x in U n, |f n x - g n x| * ψ n x) / Z n) atTop (𝓝 0) := by
    have h := hScale.const_mul b
    rw [mul_zero] at h
    have hE : Tendsto (fun n ↦ Real.exp (b * (M n / s n)) - 1) atTop (𝓝 0) := by
      simpa only [Function.comp_def, Real.exp_zero, sub_self] using ((Real.continuous_exp.tendsto 0).comp h).sub_const 1
    have h := ((Real.continuous_sqrt.tendsto 0).comp hE).mul_const (Real.sqrt J)
    simp only [Real.sqrt_zero, zero_mul] at h
    refine squeeze_zero' (Eventually.of_forall fun n ↦ div_nonneg (integral_nonneg fun x ↦
      mul_nonneg (abs_nonneg _) (hψ₀ n x)) (hZ n).le) ?_ h
    filter_upwards [hFm, hGm, hψ₂, hψInt] with n hf hg h₂ hj
    have h := hCenter (k n) (hWp n) hL hA.le (hT n) (hLip n)
      (hCubic q r (R n) ⟨hq₀, hq₁.le⟩ ⟨hr, by linarith only [hr']⟩
        (div_nonneg (hT n) (hs n).le) (hR₁ n)) (hψ n) (hψ₀ n) hf hg h₂
    exact h.trans (mul_le_mul
      (Real.sqrt_le_sqrt (sub_le_sub_right (Real.exp_le_exp.mpr (hCoeff n)) 1))
      (Real.sqrt_le_sqrt hj) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  refine ⟨hFm.and hGm, ?_⟩
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simp only [Real.norm_eq_abs]
  have h := (hCentral.add hfOut).add hgOut
  simp only [add_zero] at h
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ abs_nonneg _) ?_ h
  filter_upwards [hFm, hGm] with n hf hg
  have hU : MeasurableSet (U n) := measurableSet_openPathIncrementCube _ _
  have hLocal : |(∫ x in U n, f n x * ψ n x) - (∫ x in U n, g n x * ψ n x)| ≤
      ∫ x in U n, |f n x - g n x| * ψ n x := by
    rw [← integral_sub hf.integrableOn hg.integrableOn]
    convert abs_integral_le_integral_abs (μ := volume.restrict (U n))
      (f := fun x ↦ f n x * ψ n x - g n x * ψ n x) using 1
    congr with x
    rw [← sub_mul, abs_mul, abs_of_nonneg (hψ₀ n x)]
  rw [abs_div, abs_of_pos (hZ n), ← integral_add_compl hU hf, ← integral_add_compl hU hg,
    show (∫ x in U n, f n x * ψ n x) + (∫ x in (U n)ᶜ, f n x * ψ n x) -
      ((∫ x in U n, g n x * ψ n x) + (∫ x in (U n)ᶜ, g n x * ψ n x)) =
      ((∫ x in U n, f n x * ψ n x) - (∫ x in U n, g n x * ψ n x)) +
      (∫ x in (U n)ᶜ, f n x * ψ n x) - (∫ x in (U n)ᶜ, g n x * ψ n x) by ring, ← add_div, ← add_div]
  apply div_le_div_of_nonneg_right _ (hZ n).le
  exact (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add hLocal
    (abs_of_nonneg (integral_nonneg fun x ↦ mul_nonneg (Real.exp_pos _).le (hψ₀ n x))).le))
    (abs_of_nonneg (integral_nonneg fun x ↦ mul_nonneg (hg₀ n x).le (hψ₀ n x))).le)

end NHBandPoisson
