module

public import NHBandPoisson.OpenPathCompensatedSqrtWidthWeighted
public import NHBandPoisson.OpenPathFlatEndpointSquareTail

/-! The Gaussian endpoint variance persists in the wider open window. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators Topology

namespace NHBandPoisson

theorem tendsto_integral_openPathCompensatedDensity_mul_endpointSquare_of_sqrtWidth
    {q r L : ℝ} (hq : 1 / 4 ≤ q) (hq' : q ≤ 1 / 2)
    (hr : 0 ≤ r) (hr' : r ≤ 2 / 3) (hL : 0 ≤ L)
    (k : ℕ → ℕ) (hk : Tendsto k atTop atTop) (W : ℕ → ℝ) (hW : ∀ n, 1 ≤ W n)
    (hWidth : Tendsto W atTop atTop)
    (hScale : Tendsto (fun n ↦ ((k n + 1 : ℕ) : ℝ) / Real.sqrt (W n)) atTop (𝓝 0))
    (H : (n : ℕ) → (Fin (k n + 1) → ℝ) → ℝ) (hH : ∀ n, Measurable (H n))
    (hLip : ∀ n y, |H n y - H n 0| ≤ L * ∑ i, |y i|) :
    let f (n : ℕ) := scaledOpenPathCompensatedDensity q r (W n) (H n)
    let Z (n : ℕ) := ∫ x : Fin (k n + 1) → ℝ, openPathFlatGaussianWeight q x
    (∀ᶠ n in atTop, Integrable (fun x ↦ f n x * openPathScaledEndpointSquare x)) ∧
      Tendsto (fun n ↦ (∫ x, f n x * openPathScaledEndpointSquare x) / Z n)
        atTop (𝓝 (3 / (2 * (1 - q)))) := by
  intro f Z
  let Φ (n : ℕ) := openPathScaledEndpointSquare (n := k n)
  let g (n : ℕ) := openPathFlatGaussianWeight (n := k n) q
  let D (n : ℕ) := (openPathFlatEndpointVariance q 1 (k n) : ℝ) / ((k n + 1 : ℕ) : ℝ)
  let d := 3 / (2 * (1 - q))
  let p (n : ℕ) : ℝ := ((k n + 1 : ℕ) : ℝ) / W n
  have hq₀ : 0 ≤ q := by linarith only [hq]
  have hq₁ : q < 1 := by linarith only [hq']
  have hZ (n : ℕ) : 0 < Z n := integral_pos_of_measurable_pos volume
    (measurable_openPathFlatGaussianWeight q (k n)) (integrable_openPathFlatGaussianWeight hq₀ hq₁ (k n))
    (fun _ ↦ Real.exp_pos _)
  have hΦ (n : ℕ) : Measurable (Φ n) := by unfold Φ openPathScaledEndpointSquare; fun_prop
  have hBd (n : ℕ) (x : Fin (k n + 1) → ℝ) :
      Φ n x ≤ (2 / p n) * (Real.exp (1 * scaledOpenPathEndpoint (W n) x) +
        Real.exp (-1 * scaledOpenPathEndpoint (W n) x)) := by
    have hWp := zero_lt_one.trans_le (hW n)
    have hp : 0 < p n := div_pos (by positivity) hWp
    have h := sq_le_two_mul_exp_add_exp_neg (scaledOpenPathEndpoint (W n) x)
    rw [one_mul, neg_mul, one_mul]
    rw [sq_scaledOpenPathEndpoint_eq hWp] at h
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ hp).mpr
    rw [mul_comm (Φ n x) (p n)]
    exact h
  have hD : Tendsto D atTop (𝓝 d) := tendsto_openPathFlatEndpointVariance_div_length hq₀ hq₁ k hk
  have hL2 (n : ℕ) := integral_openPathFlatQuadraticIncrementLaw_mul_endpointSquare_sq hq₀ hq₁ (k n)
  have hJ : 0 ≤ 3 * d ^ 2 + 1 := by positivity
  have hJInt : ∀ᶠ n in atTop, (∫ x, Φ n x ^ 2
      ∂((openPathFlatQuadraticIncrementLaw q 1 (k n)).map (fun x ↦ x.ofLp))) ≤ 3 * d ^ 2 + 1 := by
    filter_upwards [((hD.pow 2).const_mul (3 : ℝ)).eventually (Iio_mem_nhds (lt_add_one _))] with n hn
    change (∫ x, openPathScaledEndpointSquare x ^ 2
      ∂((openPathFlatQuadraticIncrementLaw q 1 (k n)).map (fun x ↦ x.ofLp))) ≤ _
    rw [(hL2 n).2]
    exact hn.le
  have hCmp := tendsto_integral_openPathCompensatedDensity_sub_gaussian_mul_of_sqrtWidth hq hq'
    hr hr' hL (by norm_num : (0 : ℝ) ≤ 2) hJ k W hW hWidth hScale H Φ hH hLip hΦ
    (fun _ ↦ openPathScaledEndpointSquare_nonneg) hBd (Eventually.of_forall fun n ↦ (hL2 n).1) hJInt
  refine ⟨hCmp.1.mono fun _ h ↦ h.1, ?_⟩
  have h := hCmp.2.add hD
  rw [zero_add] at h
  refine h.congr fun n ↦ ?_
  have hG := (integral_openPathFlatGaussianWeight_mul_endpointSquare hq₀ hq₁ (k n)).2
  change (∫ x, g n x * Φ n x) = Z n * D n at hG
  change ((∫ x, f n x * Φ n x) - (∫ x, g n x * Φ n x)) / Z n + D n = _
  rw [hG, sub_div, mul_comm (Z n), mul_div_cancel_right₀ _ (hZ n).ne', sub_add_cancel]

end NHBandPoisson
