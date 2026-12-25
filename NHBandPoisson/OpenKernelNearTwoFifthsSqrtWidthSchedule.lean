module

public import NHBandPoisson.OpenKernelNearTwoFifthsWidthSchedule

/-! The logarithmic cutoff remains valid when the length is little-o
of the square root of the width. -/

@[expose] public noncomputable section

open Filter
open scoped Topology

namespace NHBandPoisson

theorem openKernelNearTwoFifths_widthCutoff_limits_of_sqrtWidth
    (k : ℕ → ℕ) (W : ℕ → ℝ) (hW : ∀ n, 2 ≤ W n) (hWidth : Tendsto W atTop atTop)
    (hScale : Tendsto (fun n ↦ ((k n + 1 : ℕ) : ℝ) / Real.sqrt (W n)) atTop (𝓝 0))
    (δ : ℕ → ℝ) (hδ : ∀ n, 0 ≤ δ n) {B : ℝ}
    (hBδ : ∀ᶠ n in atTop, Real.sqrt (W n) * δ n ≤ B) :
    let r : ℝ := 2 / 5
    let a := 2 * (1 - r) / 9
    let M (n : ℕ) : ℝ := (k n + 1 : ℕ)
    let s (n : ℕ) := Real.sqrt (W n)
    let R (n : ℕ) := openPathGaussianShellCutoff r (W n)
    let T (n : ℕ) := s n * R n
    (∀ n, 0 < R n) ∧ (∀ n, (T n) ^ 2 = (16 / a) * Real.log (W n)) ∧
      Tendsto s atTop atTop ∧ Tendsto T atTop atTop ∧ Tendsto R atTop (𝓝 0) ∧
      Tendsto (fun n ↦ M n / (W n * R n)) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ M n / W n) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ M n * (T n) ^ 4 / W n) atTop (𝓝 0) ∧
      Tendsto δ atTop (𝓝 0) ∧ Tendsto (fun n ↦ δ n * M n) atTop (𝓝 0) := by
  intro r a M s R T
  let D := 16 / a
  let L (n : ℕ) := Real.log (W n)
  have ha : 0 < a := by norm_num [a, r]
  have hD : 0 < D := by unfold D; positivity
  have hW₁ (n : ℕ) : 1 ≤ W n := (by norm_num : (1 : ℝ) ≤ 2).trans (hW n)
  have hWp (n : ℕ) : 0 < W n := zero_lt_one.trans_le (hW₁ n)
  have hs (n : ℕ) : 0 < s n := Real.sqrt_pos.mpr (hWp n)
  have hsSq (n : ℕ) : (s n) ^ 2 = W n := Real.sq_sqrt (hWp n).le
  have hL (n : ℕ) : 0 < L n := Real.log_pos (lt_of_lt_of_le (by norm_num) (hW n))
  have hSL : Tendsto s atTop atTop := Real.tendsto_sqrt_atTop.comp hWidth
  have hLL : Tendsto L atTop atTop := Real.tendsto_log_atTop.comp hWidth
  have hR (n : ℕ) : 0 < R n := by
    unfold R openPathGaussianShellCutoff
    exact Real.sqrt_pos.mpr (mul_pos hD (div_pos (hL n) (hWp n)))
  have hTSq (n : ℕ) : T n ^ 2 = D * L n := by
    unfold T R openPathGaussianShellCutoff
    rw [mul_pow, hsSq, Real.sq_sqrt (by positivity [(hL n).le, (hWp n).le])]
    change W n * (D * (L n / W n)) = _
    field_simp [(hWp n).ne']
  have hTL : Tendsto T atTop atTop := by
    have h := Real.tendsto_sqrt_atTop.comp (hLL.const_mul_atTop hD)
    refine h.congr fun n ↦ ?_
    change Real.sqrt (D * L n) = T n
    rw [← hTSq, Real.sqrt_sq (mul_nonneg (hs n).le (hR n).le)]
  have hRL : Tendsto R atTop (𝓝 0) := by
    have h := (isLittleO_log_rpow_atTop (by norm_num : 0 < (1 : ℝ))).tendsto_div_nhds_zero.comp hWidth
    have h' : Tendsto (fun n ↦ D * (L n / W n)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, Real.rpow_one, mul_zero, L] using h.const_mul D
    simpa only [Function.comp_def, Real.sqrt_zero, R, openPathGaussianShellCutoff, D, a, L] using
      (Real.continuous_sqrt.tendsto 0).comp h'
  have hMP : Tendsto (fun n ↦ M n / (W n * R n)) atTop (𝓝 0) := by
    have h := hScale.mul (tendsto_inv_atTop_zero.comp hTL)
    simp only [mul_zero] at h
    refine h.congr fun n ↦ ?_
    change M n / s n * (T n)⁻¹ = _
    unfold T
    rw [mul_inv, ← hsSq]
    field_simp [(hs n).ne', (hR n).ne']
  have hMW : Tendsto (fun n ↦ M n / W n) atTop (𝓝 0) := by
    have h := hScale.mul (tendsto_inv_atTop_zero.comp hSL)
    simp only [mul_zero] at h
    refine h.congr fun n ↦ ?_
    change M n / s n * (s n)⁻¹ = _
    rw [← hsSq]
    field_simp [(hs n).ne']
  have hL₂ : Tendsto (fun n ↦ (L n) ^ 2 / s n) atTop (𝓝 0) := by
    have h := (isLittleO_log_rpow_rpow_atTop 2 (by norm_num : 0 < (1 / 2 : ℝ))).tendsto_div_nhds_zero.comp hWidth
    simpa only [Function.comp_def, L, s, Real.rpow_two, Real.sqrt_eq_rpow] using h
  have hMT : Tendsto (fun n ↦ M n * (T n) ^ 4 / W n) atTop (𝓝 0) := by
    have h := (hScale.mul hL₂).const_mul (D ^ 2)
    simp only [mul_zero] at h
    refine h.congr fun n ↦ ?_
    change D ^ 2 * ((M n / s n) * ((L n) ^ 2 / s n)) = M n * T n ^ 4 / W n
    rw [show T n ^ 4 = (T n ^ 2) ^ 2 by ring, hTSq, ← hsSq]
    ring
  have hδ' : ∀ᶠ n in atTop, δ n ≤ B / s n := by
    filter_upwards [hBδ] with n hn
    exact (le_div_iff₀ (hs n)).mpr ((mul_comm (δ n) (s n)).le.trans hn)
  have hDS : Tendsto (fun n ↦ B / s n) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero, Function.comp_def] using
      (tendsto_inv_atTop_zero.comp hSL).const_mul B
  have hδL : Tendsto δ atTop (𝓝 0) := squeeze_zero' (Eventually.of_forall hδ) hδ' hDS
  have hDM : Tendsto (fun n ↦ δ n * M n) atTop (𝓝 0) := by
    have h := hScale.const_mul B
    rw [mul_zero] at h
    refine squeeze_zero' (Eventually.of_forall fun n ↦ mul_nonneg (hδ n) (by unfold M; positivity)) ?_ h
    filter_upwards [hδ'] with n hn
    exact (mul_le_mul_of_nonneg_right hn (by unfold M; positivity)).trans_eq (by ring)
  exact ⟨hR, hTSq, hSL, hTL, hRL, hMP, hMW, hMT, hδL, hDM⟩

end NHBandPoisson
