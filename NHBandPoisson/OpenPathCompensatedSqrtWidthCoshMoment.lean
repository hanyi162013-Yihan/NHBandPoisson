module

public import NHBandPoisson.OpenPathCompensatedSqrtWidthWeighted
public import NHBandPoisson.OpenPathFlatEndpointCoshMoment

/-! The even exponential endpoint moment of the compensated path
at the variance scale. -/

@[expose] public noncomputable section

open Filter MeasureTheory
open scoped BigOperators Topology

namespace NHBandPoisson

theorem tendsto_integral_openPathCompensatedDensity_mul_cosh_sub_one_of_sqrtWidth
    {q r L : ℝ} (hq : 1 / 4 ≤ q) (hq' : q ≤ 1 / 2)
    (hr : 0 ≤ r) (hr' : r ≤ 2 / 3) (hL : 0 ≤ L)
    (k : ℕ → ℕ) (hk : Tendsto k atTop atTop) (W : ℕ → ℝ) (hW : ∀ n, 1 ≤ W n)
    (hWidth : Tendsto W atTop atTop)
    (hScale : Tendsto (fun n ↦ ((k n + 1 : ℕ) : ℝ) / Real.sqrt (W n)) atTop (𝓝 0))
    (hp₀ : Tendsto (fun n ↦ ((k n + 1 : ℕ) : ℝ) / W n) atTop (𝓝 0))
    (H : (n : ℕ) → (Fin (k n + 1) → ℝ) → ℝ) (hH : ∀ n, Measurable (H n))
    (hLip : ∀ n y, |H n y - H n 0| ≤ L * ∑ i, |y i|) (t : ℝ) :
    let f (n : ℕ) := scaledOpenPathCompensatedDensity q r (W n) (H n)
    let Z (n : ℕ) := ∫ x : Fin (k n + 1) → ℝ, openPathFlatGaussianWeight q x
    let p (n : ℕ) : ℝ := ((k n + 1 : ℕ) : ℝ) / W n
    let ψ (n : ℕ) (x : Fin (k n + 1) → ℝ) := Real.cosh (t * scaledOpenPathEndpoint (W n) x) - 1
    (∀ᶠ n in atTop, Integrable (fun x ↦ f n x * ψ n x)) ∧
      Tendsto (fun n ↦ (∫ x, f n x * ψ n x) / Z n / p n)
        atTop (𝓝 ((t ^ 2 / 2) * (3 / (2 * (1 - q))))) := by
  intro f Z p ψ
  let χ (n : ℕ) (x : Fin (k n + 1) → ℝ) := ψ n x / p n
  let g (n : ℕ) := openPathFlatGaussianWeight (n := k n) q
  let c := (t ^ 2 / 2) * (3 / (2 * (1 - q)))
  let μ (n : ℕ) := (openPathFlatQuadraticIncrementLaw q 1 (k n)).map (fun x ↦ x.ofLp)
  have hq₀ : 0 ≤ q := by linarith only [hq]
  have hq₁ : q < 1 := by linarith only [hq']
  have hWp (n : ℕ) : 0 < W n := zero_lt_one.trans_le (hW n)
  have hp (n : ℕ) : 0 < p n := div_pos (by positivity) (hWp n)
  have hgI (n : ℕ) : Integrable (g n) := integrable_openPathFlatGaussianWeight hq₀ hq₁ (k n)
  have hgM (n : ℕ) : Measurable (g n) := measurable_openPathFlatGaussianWeight q (k n)
  have hZ (n : ℕ) : 0 < Z n :=
    integral_pos_of_measurable_pos volume (hgM n) (hgI n) (fun _ ↦ Real.exp_pos _)
  have hχ (n : ℕ) : Measurable (χ n) := by unfold χ ψ scaledOpenPathEndpoint; fun_prop
  have hχ₀ (n : ℕ) (x : Fin (k n + 1) → ℝ) : 0 ≤ χ n x :=
    div_nonneg (sub_nonneg.mpr (Real.one_le_cosh _)) (hp n).le
  have hBd (n : ℕ) (x : Fin (k n + 1) → ℝ) :
      χ n x ≤ ((1 / 2) / p n) * (Real.exp (t * scaledOpenPathEndpoint (W n) x) +
        Real.exp (-t * scaledOpenPathEndpoint (W n) x)) := by
    unfold χ ψ
    rw [Real.cosh_eq, ← neg_mul]
    exact (div_le_div_of_nonneg_right (sub_le_self _ zero_le_one) (hp n).le).trans_eq (by ring)
  have hG (n : ℕ) := openPathFlatGaussian_endpointCoshDiv_moments hq₀ hq₁ (hWp n) (k n) t
  have hGL := openPathFlatGaussian_endpointCoshDiv_limits hq₀ hq₁ k hk W hWp hp₀ t
  have hJ : 0 ≤ 3 * c ^ 2 + 1 := by positivity
  have hJInt : ∀ᶠ n in atTop, (∫ x, χ n x ^ 2 ∂μ n) ≤ 3 * c ^ 2 + 1 :=
    (hGL.2.eventually (Iio_mem_nhds (lt_add_one _))).mono (fun _ h ↦ h.le)
  have hCmp := tendsto_integral_openPathCompensatedDensity_sub_gaussian_mul_of_sqrtWidth hq hq'
    hr hr' hL (by norm_num : (0 : ℝ) ≤ 1 / 2) hJ k W hW hWidth hScale H χ hH hLip hχ hχ₀
    hBd (Eventually.of_forall fun n ↦ (hG n).2.1) hJInt
  refine ⟨?_, ?_⟩
  · filter_upwards [hCmp.1] with n hn
    exact (hn.1.mul_const (p n)).congr (ae_of_all _ fun x ↦ by
      change f n x * (ψ n x / p n) * p n = _
      rw [mul_assoc, div_mul_cancel₀ _ (hp n).ne'])
  · have hVal (n : ℕ) : (∫ x, χ n x ∂μ n) = (∫ x, g n x * χ n x) / Z n := by
      have hQ := openPathFlatQuadraticIncrementLaw_ofLp_eq_normalized_density hq₀ hq₁ (k n) (hgI n)
      change μ n = _ at hQ
      rw [hQ]
      exact integral_normalizedPositiveDensityLaw_eq_div volume (hgM n) (hgI n)
        (fun _ ↦ Real.exp_pos _) (χ n)
    have h := hCmp.2.add hGL.1
    rw [zero_add] at h
    refine h.congr fun n ↦ ?_
    change ((∫ x, f n x * χ n x) - (∫ x, g n x * χ n x)) / Z n + (∫ x, χ n x ∂μ n) = _
    rw [hVal, sub_div, sub_add_cancel]
    have hEq : (fun x ↦ f n x * χ n x) = fun x ↦ (f n x * ψ n x) / p n := by
      funext x
      exact (mul_div_assoc _ _ _).symm
    rw [hEq, integral_div, div_right_comm]

end NHBandPoisson
