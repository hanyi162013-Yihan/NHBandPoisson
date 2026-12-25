module

public import NHBandPoisson.OpenPathCompensatedEndpointSquareLimit
public import NHBandPoisson.OpenPathCompensatedEndpointTilt

/-! The tilted shell tails control the full endpoint second moment
of the compensated Gibbs density. -/

@[expose] public noncomputable section

open Filter MeasureTheory
open scoped BigOperators Topology

namespace NHBandPoisson

theorem tendsto_integral_openPathCompensatedDensity_mul_endpointSquare
    {q r L : ℝ} (hq : 0 ≤ q) (hq' : q < 2 / 3) (hr : 0 ≤ r) (hr' : r ≤ 2 / 3) (hL : 0 ≤ L)
    (k : ℕ → ℕ) (hk : Tendsto k atTop atTop) (W : ℕ → ℝ) (hW : ∀ n, 1 ≤ W n)
    (hWidth : Tendsto W atTop atTop)
    (hScale : Tendsto (fun n ↦ ((k n + 1 : ℕ) : ℝ) * Real.sqrt (Real.log (W n) / W n)) atTop (𝓝 0))
    (H : (n : ℕ) → (Fin (k n + 1) → ℝ) → ℝ) (hH : ∀ n, Measurable (H n))
    (hLip : ∀ n y, |H n y - H n 0| ≤ L * ∑ i, |y i|) :
    let f (n : ℕ) := scaledOpenPathCompensatedDensity q r (W n) (H n)
    let Z (n : ℕ) := ∫ x : Fin (k n + 1) → ℝ, openPathFlatGaussianWeight q x
    (∀ᶠ n in atTop, Integrable (fun x ↦ f n x * openPathScaledEndpointSquare x)) ∧
      Tendsto (fun n ↦ (∫ x, f n x * openPathScaledEndpointSquare x) / Z n)
        atTop (𝓝 (3 / (2 * (1 - q)))) := by
  intro f Z
  let U (n : ℕ) := openPathIncrementCube (k n) (Real.sqrt (W n) * openPathGaussianShellCutoff q (W n))
  let p (n : ℕ) : ℝ := ((k n + 1 : ℕ) : ℝ) / W n
  let Φ (n : ℕ) := openPathScaledEndpointSquare (n := k n)
  let H' (t : ℝ) (n : ℕ) (y : Fin (k n + 1) → ℝ) := H n y + openPathEndpointLogTilt t y
  let F (t : ℝ) (n : ℕ) := scaledOpenPathCompensatedDensity q r (W n) (H' t n)
  have hq₁ : q < 1 := by linarith only [hq']
  have hC := openPathCoercivityConstant_pos hq'
  have hWp (n : ℕ) : 0 < W n := zero_lt_one.trans_le (hW n)
  have hp (n : ℕ) : 0 < p n := div_pos (by positivity) (hWp n)
  have hZ (n : ℕ) : 0 < Z n := integral_pos_of_measurable_pos volume
    (measurable_openPathFlatGaussianWeight q (k n)) (integrable_openPathFlatGaussianWeight hq hq₁ (k n))
    (fun _ ↦ Real.exp_pos _)
  have hH' (t : ℝ) (n : ℕ) : Measurable (H' t n) :=
    (hH n).add (measurable_openPathEndpointLogTilt (k n) t)
  have hLip' (t : ℝ) (n : ℕ) (y : Fin (k n + 1) → ℝ) :
      |H' t n y - H' t n 0| ≤ (L + |t|) * ∑ i, |y i| := by
    have he : H' t n y - H' t n 0 =
        (H n y - H n 0) + (openPathEndpointLogTilt t y - openPathEndpointLogTilt (n := k n) t 0) := by
      unfold H'
      ring
    rw [he, add_mul]
    exact (abs_add_le _ _).trans (add_le_add (hLip n y) (abs_openPathEndpointLogTilt_sub_zero_le t y))
  have hTail (t : ℝ) : Tendsto (fun n ↦ (∫ x in (U n)ᶜ, F t n x) / Z n / p n) atTop (𝓝 0) :=
    (tendsto_openPathCompensatedDensity_integrals_of_sqrtLogWidth hq hq' hr hr'
      (add_nonneg hL (abs_nonneg t)) k W hW hWidth hScale (H' t) (hH' t) (hLip' t)).2
  have hI (t : ℝ) : ∀ᶠ n in atTop, Integrable (F t n) := by
    filter_upwards [((Real.tendsto_sqrt_atTop.comp hWidth).const_mul_atTop (half_pos hC)).eventually_ge_atTop
      (L + |t|)] with n hn
    exact integrable_scaledOpenPathCompensatedDensity hq hq' hr hr' (hW n) hn (hH' t n) (hLip' t n)
  have hDom (n : ℕ) (x : Fin (k n + 1) → ℝ) : f n x * Φ n x ≤ (2 / p n) * (F 1 n x + F (-1) n x) := by
    let v := scaledOpenPathEndpoint (W n) x
    have he : v ^ 2 = p n * Φ n x := sq_scaledOpenPathEndpoint_eq (hWp n) x
    have h := sq_le_two_mul_exp_add_exp_neg v
    rw [he] at h
    have hΦ : Φ n x ≤ 2 * (Real.exp v + Real.exp (-v)) / p n :=
      (le_div_iff₀ (hp n)).mpr ((mul_comm _ _).le.trans h)
    unfold F H'
    rw [scaledOpenPathCompensatedDensity_add_endpointTilt, scaledOpenPathCompensatedDensity_add_endpointTilt]
    change f n x * Φ n x ≤ (2 / p n) * (f n x * Real.exp (1 * v) + f n x * Real.exp (-1 * v))
    rw [one_mul, neg_mul, one_mul]
    have hf : 0 ≤ f n x := (Real.exp_pos _).le
    exact (mul_le_mul_of_nonneg_left hΦ hf).trans_eq (by ring)
  have hInt : ∀ᶠ n in atTop, Integrable (fun x ↦ f n x * Φ n x) := by
    filter_upwards [hI 1, hI (-1)] with n hP hN
    have hΦ : Measurable (Φ n) := by unfold Φ openPathScaledEndpointSquare; fun_prop
    refine ((hP.add hN).const_mul (2 / p n)).mono'
      ((measurable_scaledOpenPathCompensatedDensity q r (W n) (hH n)).mul hΦ).aestronglyMeasurable ?_
    refine ae_of_all _ fun x ↦ ?_
    rw [Real.norm_of_nonneg (mul_nonneg (show 0 ≤ f n x from (Real.exp_pos _).le)
      (openPathScaledEndpointSquare_nonneg x))]
    exact hDom n x
  refine ⟨hInt, ?_⟩
  have hSmall := (tendsto_setIntegral_openPathCompensatedDensity_mul_endpointSquare
    hq hq' hr hr' hL k hk W hW hWidth hScale H hH hLip).2
  have hFar : Tendsto (fun n ↦ (∫ x in (U n)ᶜ, f n x * Φ n x) / Z n) atTop (𝓝 0) := by
    have h := ((hTail 1).add (hTail (-1))).const_mul (2 : ℝ)
    simp only [add_zero, mul_zero] at h
    refine squeeze_zero' (Eventually.of_forall fun n ↦ div_nonneg (integral_nonneg fun _ ↦
      mul_nonneg (Real.exp_pos _).le (openPathScaledEndpointSquare_nonneg _)) (hZ n).le) ?_ h
    filter_upwards [hInt, hI 1, hI (-1)] with n hx hP hN
    have hPS : IntegrableOn (F 1 n) (U n)ᶜ := hP.integrableOn
    have hNS : IntegrableOn (F (-1) n) (U n)ᶜ := hN.integrableOn
    have hJ := integral_mono hx.integrableOn ((hPS.add hNS).const_mul (2 / p n)) (hDom n)
    change (∫ x in (U n)ᶜ, f n x * Φ n x) ≤
        ∫ x in (U n)ᶜ, (2 / p n) * (F 1 n x + F (-1) n x) at hJ
    rw [integral_const_mul, integral_add hPS hNS] at hJ
    exact (div_le_div_of_nonneg_right hJ (hZ n).le).trans_eq (by ring)
  have h := hSmall.add hFar
  rw [add_zero] at h
  refine h.congr' ?_
  filter_upwards [hInt] with n hn
  change (∫ x in U n, f n x * Φ n x) / Z n + (∫ x in (U n)ᶜ, f n x * Φ n x) / Z n =
    (∫ x, f n x * Φ n x) / Z n
  rw [← add_div, integral_add_compl (measurableSet_openPathIncrementCube _ _) hn]

end NHBandPoisson
