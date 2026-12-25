module

public import NHBandPoisson.OpenPathCompensatedEndpointTilt
public import NHBandPoisson.OpenPathCompensatedEndpointSquareLimit
public import NHBandPoisson.OpenPathEndpointCoshRemainder

/-! The even endpoint exponential moment has a second-order expansion
at the variance scale of the nonlinear compensated Gibbs law. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators Topology

namespace NHBandPoisson

theorem tendsto_integral_openPathCompensatedDensity_mul_cosh_sub_one_of_logTilt
    {q r L : ℝ} (hq : 0 ≤ q) (hq' : q < 2 / 3) (hr : 0 ≤ r) (hr' : r ≤ 2 / 3) (hL : 0 ≤ L)
    (k : ℕ → ℕ) (hk : Tendsto k atTop atTop) (W : ℕ → ℝ) (hW : ∀ n, 1 ≤ W n)
    (hWidth : Tendsto W atTop atTop)
    (hScale : Tendsto (fun n ↦ ((k n + 1 : ℕ) : ℝ) * Real.sqrt (Real.log (W n) / W n)) atTop (𝓝 0))
    (H : (n : ℕ) → (Fin (k n + 1) → ℝ) → ℝ) (hH : ∀ n, Measurable (H n))
    (hLip : ∀ n y, |H n y - H n 0| ≤ L * ∑ i, |y i|) (t : ℝ) :
    let f (n : ℕ) := scaledOpenPathCompensatedDensity q r (W n) (H n)
    let p (n : ℕ) := ((k n + 1 : ℕ) : ℝ) / W n
    (∀ᶠ n in atTop, Integrable (fun x ↦ f n x * (Real.cosh (t * scaledOpenPathEndpoint (W n) x) - 1))) ∧
    Tendsto (fun n ↦ (∫ x, f n x * (Real.cosh (t * scaledOpenPathEndpoint (W n) x) - 1)) /
        (∫ x, f n x) / p n) atTop (𝓝 ((t ^ 2 / 2) * (3 / (2 * (1 - q))))) := by
  intro f p
  let Z (n : ℕ) := ∫ x : Fin (k n + 1) → ℝ, openPathFlatGaussianWeight q x
  let R (n : ℕ) := openPathGaussianShellCutoff q (W n)
  let M (n : ℕ) : ℝ := (k n + 1 : ℕ)
  let U (n : ℕ) := openPathIncrementCube (k n) (Real.sqrt (W n) * R n)
  let S (n : ℕ) := scaledOpenPathEndpoint (n := k n) (W n)
  let Φ (n : ℕ) := openPathScaledEndpointSquare (n := k n)
  let E (n : ℕ) (x : Fin (k n + 1) → ℝ) := f n x * (Real.cosh (t * S n x) - 1)
  let H' (s : ℝ) (n : ℕ) (y : Fin (k n + 1) → ℝ) := H n y + openPathEndpointLogTilt s y
  let F (s : ℝ) (n : ℕ) := scaledOpenPathCompensatedDensity q r (W n) (H' s n)
  let d := 3 / (2 * (1 - q))
  let c := t ^ 2 / 2
  let J (n : ℕ) := (∫ x in U n, f n x * Φ n x) / Z n
  have hq₁ : q < 1 := by linarith only [hq']
  have hd : 0 < d := by unfold d; positivity [sub_pos.mpr hq₁]
  have hWp (n : ℕ) : 0 < W n := zero_lt_one.trans_le (hW n)
  have hp (n : ℕ) : 0 < p n := div_pos (by positivity) (hWp n)
  have hU (n : ℕ) : MeasurableSet (U n) := measurableSet_openPathIncrementCube _ _
  have hZ (n : ℕ) : 0 < Z n :=
    integral_pos_of_measurable_pos volume (measurable_openPathFlatGaussianWeight q (k n))
      (integrable_openPathFlatGaussianWeight hq hq₁ (k n)) (fun _ ↦ Real.exp_pos _)
  have hC := openPathCoercivityConstant_pos hq'
  have hGain := (Real.tendsto_sqrt_atTop.comp hWidth).const_mul_atTop (half_pos hC)
  have hf₀ : ∀ᶠ n in atTop, Integrable (f n) := by
    filter_upwards [hGain.eventually_ge_atTop L] with n hn
    exact integrable_scaledOpenPathCompensatedDensity hq hq' hr hr' (hW n) hn (hH n) (hLip n)
  have hH' (s : ℝ) (n : ℕ) : Measurable (H' s n) :=
    (hH n).add (measurable_openPathEndpointLogTilt (k n) s)
  have hLip' (s : ℝ) (n : ℕ) (y : Fin (k n + 1) → ℝ) :
      |H' s n y - H' s n 0| ≤ (L + |s|) * ∑ i, |y i| := by
    have he : H' s n y - H' s n 0 =
        (H n y - H n 0) + (openPathEndpointLogTilt s y - openPathEndpointLogTilt (n := k n) s 0) := by
      unfold H'
      ring
    rw [he, add_mul]
    exact (abs_add_le _ _).trans (add_le_add (hLip n y) (abs_openPathEndpointLogTilt_sub_zero_le s y))
  have hF (s : ℝ) : ∀ᶠ n in atTop, Integrable (F s n) := by
    filter_upwards [hGain.eventually_ge_atTop (L + |s|)] with n hn
    exact integrable_scaledOpenPathCompensatedDensity hq hq' hr hr' (hW n) hn (hH' s n) (hLip' s n)
  have hE (n : ℕ) (x : Fin (k n + 1) → ℝ) : E n x = (F t n x + F (-t) n x) / 2 - f n x := by
    unfold E F H' S
    rw [scaledOpenPathCompensatedDensity_add_endpointTilt, scaledOpenPathCompensatedDensity_add_endpointTilt,
      Real.cosh_eq, neg_mul]
    change f n x * _ = (f n x * _ + f n x * _) / 2 - f n x
    ring
  have hIntE : ∀ᶠ n in atTop, Integrable (E n) := by
    filter_upwards [hF t, hF (-t), hf₀] with n hP hN hI
    exact (((hP.add hN).div_const _).sub hI).congr (ae_of_all _ fun x ↦ (hE n x).symm)
  refine ⟨hIntE, ?_⟩
  have hRaw : Tendsto (fun n ↦ (∫ x, |f n x - openPathFlatGaussianWeight q x|) / Z n) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ (∫ x in (U n)ᶜ, f n x) / Z n / p n) atTop (𝓝 0) :=
    tendsto_openPathCompensatedDensity_integrals_of_sqrtLogWidth hq hq' hr hr' hL k W hW hWidth hScale H hH hLip
  have hNorm : Tendsto (fun n ↦ (∫ x, f n x) / Z n) atTop (𝓝 1) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ dist_nonneg) ?_ hRaw.1
    filter_upwards [hf₀] with n hFI
    rw [Real.dist_eq, show (∫ x, f n x) / Z n - 1 = ((∫ x, f n x) - Z n) / Z n by
      simp only [sub_div, div_self (hZ n).ne'], abs_div, abs_of_pos (hZ n)]
    have hg := integrable_openPathFlatGaussianWeight hq hq₁ (k n)
    have he : (∫ x, f n x) - Z n = ∫ x, f n x - openPathFlatGaussianWeight q x :=
      (integral_sub hFI hg).symm
    rw [he]
    exact div_le_div_of_nonneg_right abs_integral_le_integral_abs (hZ n).le
  have hTail (s : ℝ) : Tendsto (fun n ↦ (∫ x in (U n)ᶜ, F s n x) / Z n / p n) atTop (𝓝 0) :=
    (tendsto_openPathCompensatedDensity_integrals_of_sqrtLogWidth hq hq' hr hr' (add_nonneg hL (abs_nonneg s))
      k W hW hWidth hScale (H' s) (hH' s) (hLip' s)).2
  have hOut : Tendsto (fun n ↦ (∫ x in (U n)ᶜ, E n x) / Z n / p n) atTop (𝓝 0) := by
    have h := (((hTail t).add (hTail (-t))).div_const 2).sub hRaw.2
    simp only [add_zero, zero_div, sub_zero] at h
    refine h.congr' ?_
    filter_upwards [hF t, hF (-t), hf₀] with n ht hneg hFI
    simp_rw [hE]
    have hAdd : IntegrableOn (fun x ↦ F t n x + F (-t) n x) (U n)ᶜ := (ht.add hneg).integrableOn
    have hDiv : IntegrableOn (fun x ↦ (F t n x + F (-t) n x) / 2) (U n)ᶜ := hAdd.div_const _
    rw [integral_sub hDiv hFI.integrableOn, integral_div,
      integral_add (f := F t n) (g := F (-t) n) ht.integrableOn hneg.integrableOn]
    ring
  obtain ⟨hLocal, hJ⟩ := tendsto_setIntegral_openPathCompensatedDensity_mul_endpointSquare
    hq hq' hr hr' hL k hk W hW hWidth hScale H hH hLip
  have hJ' : Tendsto J atTop (𝓝 d) := hJ
  obtain ⟨_, _, _, _, hMR, _⟩ := openPathGaussianShellCutoff_limits hq hq₁ k W hW hWidth hScale
  have hSmall : Tendsto (fun n ↦ (∫ x in U n, E n x) / Z n / p n - c * J n) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    let η := ε / (2 * (d + 1))
    have hη : 0 < η := by unfold η; positivity
    obtain ⟨δ, hδ, hδSub⟩ := Metric.mem_nhds_iff.mp (eventually_abs_cosh_mul_sub_one_sub_quadratic_le t hη)
    filter_upwards [hLocal, hIntE, hMR.eventually (Iio_mem_nhds hδ),
      hJ'.eventually (Iio_mem_nhds (by linarith : d < d + 1))] with n hFI he hRn hJn
    have hP (x : Fin (k n + 1) → ℝ) (hx : x ∈ U n) :
        |E n x - (c * p n) * (f n x * Φ n x)| ≤ (η * p n) * (f n x * Φ n x) := by
      have hS : S n x ∈ Metric.ball (0 : ℝ) δ := by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero]
        exact (abs_scaledOpenPathEndpoint_le_of_mem_cube (hWp n) hx).trans_lt hRn
      have hTaylor := hδSub hS
      change |Real.cosh (t * S n x) - 1 - c * (S n x) ^ 2| ≤ η * (S n x) ^ 2 at hTaylor
      rw [sq_scaledOpenPathEndpoint_eq (hWp n)] at hTaylor
      have hf : 0 ≤ f n x := (Real.exp_pos _).le
      have e : E n x - c * p n * (f n x * Φ n x) =
          f n x * (Real.cosh (t * S n x) - 1 - c * (p n * Φ n x)) := by unfold E; ring
      rw [e, abs_mul, abs_of_nonneg hf]
      exact (mul_le_mul_of_nonneg_left hTaylor hf).trans_eq (by ring)
    have hDiff := he.integrableOn.sub (hFI.const_mul (c * p n))
    have hAbs := abs_integral_le_integral_abs (μ := volume.restrict (U n))
      (f := fun x ↦ E n x - (c * p n) * (f n x * Φ n x))
    have hB := setIntegral_mono_on hDiff.abs (hFI.const_mul (η * p n)) (hU n) hP
    have hB' := hAbs.trans hB
    change |∫ x in U n, E n x - (c * p n) * (f n x * Φ n x)| ≤
      ∫ x in U n, (η * p n) * (f n x * Φ n x) at hB'
    rw [integral_sub he.integrableOn (hFI.const_mul _), integral_const_mul, integral_const_mul] at hB'
    rw [Real.dist_eq, sub_zero]
    have hId : (∫ x in U n, E n x) / Z n / p n - c * J n =
        ((∫ x in U n, E n x) - (c * p n) * (∫ x in U n, f n x * Φ n x)) / Z n / p n := by
      unfold J
      field_simp [(hZ n).ne', (hp n).ne']
    rw [hId, abs_div, abs_div, abs_of_pos (hZ n), abs_of_pos (hp n)]
    calc
      _ ≤ ((η * p n) * (∫ x in U n, f n x * Φ n x)) / Z n / p n :=
        div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hB' (hZ n).le) (hp n).le
      _ = η * J n := by unfold J; field_simp [(hZ n).ne', (hp n).ne']
      _ < ε := by
        have hJN : J n < d + 1 := hJn
        have hBound : η * (d + 1) = ε / 2 := by unfold η; field_simp [show d + 1 ≠ 0 by positivity]
        exact (mul_lt_mul_of_pos_left hJN hη).trans_le (hBound.le.trans (half_le_self hε.le))
  have hIn : Tendsto (fun n ↦ (∫ x in U n, E n x) / Z n / p n) atTop (𝓝 (c * d)) := by
    simpa only [zero_add, sub_add_cancel] using hSmall.add (hJ'.const_mul c)
  have hAll : Tendsto (fun n ↦ (∫ x, E n x) / Z n / p n) atTop (𝓝 (c * d)) := by
    have h := hIn.add hOut
    rw [add_zero] at h
    refine h.congr' ?_
    filter_upwards [hIntE] with n hn
    have he := integral_add_compl (hU n) hn
    change (∫ x in U n, E n x) / Z n / p n + (∫ x in (U n)ᶜ, E n x) / Z n / p n =
      (∫ x, E n x) / Z n / p n
    rw [← add_div, ← add_div, he]
  have h := hAll.div hNorm one_ne_zero
  rw [div_one] at h
  refine h.congr' ?_
  filter_upwards [hf₀] with n hFI
  change ((∫ x, E n x) / Z n / p n) / ((∫ x, f n x) / Z n) = (∫ x, E n x) / (∫ x, f n x) / p n
  have hFn := integral_pos_of_measurable_pos volume
    (measurable_scaledOpenPathCompensatedDensity q r (W n) (hH n)) hFI (fun _ ↦ Real.exp_pos _)
  field_simp [(hZ n).ne', (hp n).ne', hFn.ne']

theorem tendsto_integral_openPathCompensatedDensity_mul_cosh_sub_one
    {q r : ℝ} (hq : 0 ≤ q) (hq' : q < 2 / 3) (hr : 0 ≤ r) (hr' : r ≤ 2 / 3)
    (k : ℕ → ℕ) (hk : Tendsto k atTop atTop) (W : ℕ → ℝ) (hW : ∀ n, 1 ≤ W n)
    (hWidth : Tendsto W atTop atTop)
    (hScale : Tendsto (fun n ↦ ((k n + 1 : ℕ) : ℝ) * Real.sqrt (Real.log (W n) / W n)) atTop (𝓝 0)) (t : ℝ) :
    let f (n : ℕ) := scaledOpenPathCompensatedDensity (n := k n) q r (W n) (fun _ ↦ 0)
    let p (n : ℕ) := ((k n + 1 : ℕ) : ℝ) / W n
    Tendsto (fun n ↦ (∫ x, f n x * (Real.cosh (t * scaledOpenPathEndpoint (W n) x) - 1)) /
        (∫ x, f n x) / p n) atTop (𝓝 ((t ^ 2 / 2) * (3 / (2 * (1 - q))))) :=
  (tendsto_integral_openPathCompensatedDensity_mul_cosh_sub_one_of_logTilt hq hq' hr hr' (L := 0) le_rfl
    k hk W hW hWidth hScale (fun _ _ ↦ 0) (fun _ ↦ measurable_const) (fun _ _ ↦ by simp) t).2

end NHBandPoisson
