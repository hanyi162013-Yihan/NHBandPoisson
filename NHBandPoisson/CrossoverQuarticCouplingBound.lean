module

public import Mathlib.Analysis.Normed.Module.Multilinear.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! A summable squared coupling error controls the quartic action
average using sixth moments of the paired fields. -/

@[expose] public noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace NHBandPoisson

variable {Ω E I : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Fintype I]

private theorem two_mul_le_weighted_squares {a d r : ℝ} (ha : 0 < a) :
    2 * d * r ≤ a * d ^ 2 + a⁻¹ * r ^ 2 := by
  apply le_of_mul_le_mul_right _ ha
  calc
    (2 * d * r) * a ≤ (a * d) ^ 2 + r ^ 2 := by nlinarith only [sq_nonneg (a * d - r)]
    _ = (a * d ^ 2 + a⁻¹ * r ^ 2) * a := by field_simp

theorem integral_abs_quartic_sum_sub_le
    (F : E [×4]→L[ℝ] ℝ) (μ : Measure Ω) (x y : I → Ω → E) {a : ℝ} (ha : 0 < a)
    (hD : ∀ i, Integrable (fun u ↦ ‖x i u - y i u‖ ^ 2) μ)
    (hX : ∀ i, Integrable (fun u ↦ ‖x i u‖ ^ 6) μ)
    (hY : ∀ i, Integrable (fun u ↦ ‖y i u‖ ^ 6) μ) :
    (∫ u, |∑ i, (F (fun _ ↦ x i u) - F (fun _ ↦ y i u))| ∂μ) ≤
      2 * ‖F‖ * (a * (∑ i, ∫ u, ‖x i u - y i u‖ ^ 2 ∂μ) +
        a⁻¹ * ((∑ i, ∫ u, ‖x i u‖ ^ 6 ∂μ) + ∑ i, ∫ u, ‖y i u‖ ^ 6 ∂μ)) := by
  let d (i : I) (u : Ω) := ‖x i u - y i u‖
  let s (i : I) (u : Ω) := ‖x i u‖ ^ 6 + ‖y i u‖ ^ 6
  let H (i : I) (u : Ω) := a * d i u ^ 2 + a⁻¹ * s i u
  have hH (i : I) : Integrable (H i) μ :=
    ((hD i).const_mul a).add (((hX i).add (hY i)).const_mul a⁻¹)
  have hPoint (i : I) (u : Ω) : |F (fun _ ↦ x i u) - F (fun _ ↦ y i u)| ≤ 2 * ‖F‖ * H i u := by
    let r := max ‖x i u‖ ‖y i u‖
    have hMax : r ^ 6 ≤ s i u := by
      unfold r s
      rcases le_total ‖x i u‖ ‖y i u‖ with h | h
      · rw [max_eq_right h]
        exact le_add_of_nonneg_left (by positivity)
      · rw [max_eq_left h]
        exact le_add_of_nonneg_right (by positivity)
    have hConst (v : E) : ‖(fun _ : Fin 4 ↦ v)‖ = ‖v‖ := pi_norm_const _
    have hBound := F.norm_image_sub_le (fun _ ↦ x i u) (fun _ ↦ y i u)
    rw [show (fun _ : Fin 4 ↦ x i u) - (fun _ ↦ y i u) = (fun _ ↦ x i u - y i u) from rfl,
      hConst, hConst, hConst, Fintype.card_fin] at hBound
    change ‖F (fun _ ↦ x i u) - F (fun _ ↦ y i u)‖ ≤ ‖F‖ * 4 * r ^ 3 * d i u at hBound
    rw [← Real.norm_eq_abs]
    refine hBound.trans ?_
    calc
      _ = (2 * ‖F‖) * (2 * d i u * r ^ 3) := by ring
      _ ≤ (2 * ‖F‖) * (a * d i u ^ 2 + a⁻¹ * (r ^ 3) ^ 2) :=
        mul_le_mul_of_nonneg_left (two_mul_le_weighted_squares ha) (by positivity)
      _ ≤ _ := by
        unfold H
        rw [← pow_mul]
        gcongr
  have hBound (u : Ω) : |∑ i, (F (fun _ ↦ x i u) - F (fun _ ↦ y i u))| ≤
      (2 * ‖F‖) * ∑ i, H i u := by
    rw [Finset.mul_sum]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ hPoint i u)
  calc
    _ ≤ ∫ u, (2 * ‖F‖) * ∑ i, H i u ∂μ :=
      integral_mono_of_nonneg (ae_of_all _ fun _ ↦ abs_nonneg _)
        ((integrable_finsetSum _ (fun i _ ↦ hH i)).const_mul _) (ae_of_all _ hBound)
    _ = _ := by
      rw [integral_const_mul, integral_finsetSum _ (fun i _ ↦ hH i)]
      have hE (i : I) : (∫ u, H i u ∂μ) =
          a * (∫ u, d i u ^ 2 ∂μ) +
            a⁻¹ * ((∫ u, ‖x i u‖ ^ 6 ∂μ) + ∫ u, ‖y i u‖ ^ 6 ∂μ) := by
        have hS : Integrable (s i) μ := (hX i).add (hY i)
        change (∫ u, a * d i u ^ 2 + a⁻¹ * s i u ∂μ) = _
        rw [integral_add ((hD i).const_mul a) (hS.const_mul a⁻¹),
          integral_const_mul, integral_const_mul]
        exact congrArg (fun v ↦ a * (∫ u, d i u ^ 2 ∂μ) + a⁻¹ * v)
          (integral_add (hX i) (hY i))
      simp only [hE, d, mul_add, Finset.sum_add_distrib, Finset.mul_sum]


theorem tendsto_integral_abs_scaled_quartic_sum_sub_zero
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (L : ℕ → ℕ) (W : ℕ → ℝ) (hW : Tendsto W atTop atTop)
    (F : ℕ → E [×4]→L[ℝ] ℝ) (μ : ∀ n, Measure (Ω n))
    (x y : ∀ n, Fin (L n) → Ω n → E) {A B C H : ℝ} (hB : 0 ≤ B)
    (hL : ∀ᶠ n in atTop, (L n : ℝ) ≤ H * W n)
    (hF : ∀ᶠ n in atTop, ‖F n‖ ≤ C)
    (hD : ∀ᶠ n in atTop,
      (∀ i, Integrable (fun u ↦ ‖x n i u - y n i u‖ ^ 2) (μ n)) ∧
        (∑ i, ∫ u, ‖x n i u - y n i u‖ ^ 2 ∂μ n) ≤ A)
    (hM : ∀ᶠ n in atTop, ∀ i,
      Integrable (fun u ↦ ‖x n i u‖ ^ 6) (μ n) ∧
      Integrable (fun u ↦ ‖y n i u‖ ^ 6) (μ n) ∧
        (∫ u, ‖x n i u‖ ^ 6 ∂μ n) + (∫ u, ‖y n i u‖ ^ 6 ∂μ n) ≤ B) :
    Tendsto (fun n ↦ (∫ u, |∑ i, (F n (fun _ ↦ x n i u) - F n (fun _ ↦ y n i u))| ∂μ n) /
      W n) atTop (𝓝 0) := by
  have hLimit : Tendsto (fun n ↦ (2 * C * (A + H * B)) * (Real.sqrt (W n))⁻¹) atTop (𝓝 0) := by
    simpa only [Function.comp_apply, mul_zero] using
      (tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp hW)).const_mul (2 * C * (A + H * B))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hLimit
  · filter_upwards [hW.eventually_ge_atTop 1] with n hn
    exact div_nonneg (integral_nonneg fun _ ↦ abs_nonneg _) (zero_le_one.trans hn)
  · filter_upwards [hW.eventually_ge_atTop 1, hL, hF, hD, hM] with n hWn hLn hFn hDn hMn
    have hWp : 0 < W n := zero_lt_one.trans_le hWn
    let a := Real.sqrt (W n)
    have ha : 0 < a := Real.sqrt_pos.mpr hWp
    have hMsum : (∑ i, ∫ u, ‖x n i u‖ ^ 6 ∂μ n) + (∑ i, ∫ u, ‖y n i u‖ ^ 6 ∂μ n) ≤
        (L n : ℝ) * B := by
      rw [← Finset.sum_add_distrib]
      calc
        _ ≤ ∑ _ : Fin (L n), B := Finset.sum_le_sum fun i _ ↦ (hMn i).2.2
        _ = _ := by simp [Finset.sum_const, nsmul_eq_mul]
    have hBound := integral_abs_quartic_sum_sub_le (F n) (μ n) (x n) (y n) ha hDn.1
      (fun i ↦ (hMn i).1) (fun i ↦ (hMn i).2.1)
    have hNonneg : 0 ≤ a * (∑ i, ∫ u, ‖x n i u - y n i u‖ ^ 2 ∂μ n) +
        a⁻¹ * ((∑ i, ∫ u, ‖x n i u‖ ^ 6 ∂μ n) + ∑ i, ∫ u, ‖y n i u‖ ^ 6 ∂μ n) := by
      exact add_nonneg
        (mul_nonneg ha.le (Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ by positivity))
        (mul_nonneg (inv_nonneg.mpr ha.le) (add_nonneg
          (Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ by positivity)
          (Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ by positivity)))
    have hCoeff : 0 ≤ 2 * C := mul_nonneg (by norm_num) ((norm_nonneg _).trans hFn)
    have hSq : a ^ 2 = W n := Real.sq_sqrt hWp.le
    calc
      _ ≤ (2 * C * (a * A + a⁻¹ * ((H * W n) * B))) / W n := by
        apply div_le_div_of_nonneg_right _ hWp.le
        have hOpNorm : 2 * ‖F n‖ ≤ 2 * C := mul_le_mul_of_nonneg_left hFn (by norm_num)
        have hTerms := add_le_add (mul_le_mul_of_nonneg_left hDn.2 ha.le)
          (mul_le_mul_of_nonneg_left (hMsum.trans (mul_le_mul_of_nonneg_right hLn hB))
            (inv_nonneg.mpr ha.le))
        exact hBound.trans ((mul_le_mul_of_nonneg_right hOpNorm hNonneg).trans
          (mul_le_mul_of_nonneg_left hTerms hCoeff))
      _ = _ := by
        change (2 * C * (a * A + a⁻¹ * ((H * W n) * B))) / W n =
          (2 * C * (A + H * B)) * a⁻¹
        rw [← hSq]
        field_simp

end NHBandPoisson
