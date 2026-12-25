module

public import NHBandPoisson.OpenPathLogSquaredWidthCutoffs

/-! The width condition controls concentration at the central cutoff,
the distance to the exterior cutoff, and the normalized Gaussian tail. -/

@[expose] public noncomputable section

open Filter Set
open scoped Topology

namespace NHBandPoisson

theorem logSquaredWidth_cutoff_rates (m : ℕ → ℕ) (W : ℕ → ℝ) (hW : ∀ n, 1 ≤ W n)
    (hWidth : Tendsto W atTop atTop)
    (hScale : Tendsto (fun n ↦ ((m n + 1 : ℕ) : ℝ) * Real.log (W n) ^ 2 / W n) atTop (𝓝 0)) :
    let M (n : ℕ) : ℝ := (m n + 1 : ℕ)
    let T (n : ℕ) := openPathLogCubeCutoff (W n)
    let V (n : ℕ) := openPathLogOuterCutoff (W n)
    let s (n : ℕ) := Real.sqrt (W n)
    Tendsto (fun n ↦ M n * T n ^ 4 / W n) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ M n / W n) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ M n / (s n * V n)) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ M n * T n ^ 2 / (s n * V n ^ 2)) atTop (𝓝 0) := by
  intro M T V s
  have hWp (n : ℕ) : 0 < W n := zero_lt_one.trans_le (hW n)
  have hs (n : ℕ) : 0 < s n := Real.sqrt_pos.mpr (hWp n)
  have hT₁ (n : ℕ) : 1 ≤ T n := one_le_openPathLogCubeCutoff (hW n)
  have hT (n : ℕ) : 0 < T n := zero_lt_one.trans_le (hT₁ n)
  have hV (n : ℕ) : 0 < V n := (hT n).trans_le (openPathLogCubeCutoff_le_outerCutoff (W n))
  have hM (n : ℕ) : 0 ≤ M n := by unfold M; positivity
  have hVeq := eventually_openPathLogOuterCutoff_eq hWidth
  have hMT : Tendsto (fun n ↦ M n * T n ^ 4 / W n) atTop (𝓝 0) := by
    have h := hScale.const_mul ((144 : ℝ) ^ 2)
    rw [mul_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_openPathLogCubeCutoff_eq hWidth] with n hn
    change 144 ^ 2 * (M n * Real.log (W n) ^ 2 / W n) = _
    have he : T n ^ 2 = 144 * Real.log (W n) := by
      unfold T
      rw [hn, Real.sq_sqrt (mul_nonneg (by norm_num) (Real.log_nonneg (hW n)))]
    rw [show T n ^ 4 = (T n ^ 2) ^ 2 by ring, he]
    ring
  refine ⟨hMT, ?_, ?_, ?_⟩
  · exact squeeze_zero' (Eventually.of_forall fun n ↦ div_nonneg (hM n) (hWp n).le)
      (Eventually.of_forall fun n ↦ div_le_div_of_nonneg_right
        (le_mul_of_one_le_right (hM n) (one_le_pow₀ (hT₁ n))) (hWp n).le) hMT
  · refine squeeze_zero' (Eventually.of_forall fun n ↦ div_nonneg (hM n) (mul_nonneg (hs n).le (hV n).le)) ?_ hMT
    filter_upwards [hVeq] with n hn
    change V n = s n / T n at hn
    rw [hn, show s n * (s n / T n) = W n / T n by rw [← mul_div_assoc, ← sq, Real.sq_sqrt (hWp n).le],
      div_div_eq_mul_div]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (le_self_pow₀ (hT₁ n) (by norm_num)) (hM n)) (hWp n).le
  · have hInv := tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp hWidth)
    have h := hMT.mul hInv
    rw [mul_zero] at h
    refine h.congr' ?_
    filter_upwards [hVeq] with n hn
    change V n = s n / T n at hn
    change (M n * T n ^ 4 / W n) * (s n)⁻¹ = M n * T n ^ 2 / (s n * V n ^ 2)
    rw [hn, div_pow, ← show s n ^ 2 = W n from Real.sq_sqrt (hWp n).le]
    field_simp [(hs n).ne', (hT n).ne']

theorem tendsto_logSquaredWidth_sparse_tail (m : ℕ → ℕ) (W : ℕ → ℝ) (hW : ∀ n, 1 ≤ W n)
    (hWidth : Tendsto W atTop atTop) (hMW : ∀ᶠ n in atTop, ((m n + 1 : ℕ) : ℝ) ≤ W n) :
    let T (n : ℕ) := openPathLogCubeCutoff (W n)
    Tendsto (fun n ↦ Real.sqrt ((1 + 2 * Real.exp (-(T n ^ 2 / 18))) ^ (m n + 1) - 1) /
      (((m n + 1 : ℕ) : ℝ) / W n)) atTop (𝓝 0) := by
  intro T
  let M (n : ℕ) : ℝ := (m n + 1 : ℕ)
  let E (n : ℕ) := 2 * Real.exp (-(T n ^ 2 / 18))
  have hM (n : ℕ) : 1 ≤ M n := by unfold M; exact_mod_cast Nat.succ_le_succ (Nat.zero_le (m n))
  have hWp (n : ℕ) : 0 < W n := zero_lt_one.trans_le (hW n)
  have hP (n : ℕ) : 0 < M n / W n := div_pos (zero_lt_one.trans_le (hM n)) (hWp n)
  have hE (n : ℕ) : 0 ≤ E n := by unfold E; positivity
  have hFast (j : ℕ) (hj : j ≤ 3) : Tendsto (fun n ↦ W n ^ j * E n) atTop (𝓝 0) := by
    have hj' : (j : ℝ) ≤ 3 := by exact_mod_cast hj
    have hCoef : ((j + 1 : ℕ) : ℝ) ≤ 144 * (1 / 18) := by
      push_cast
      linarith only [hj']
    have h := (tendsto_width_pow_mul_exp_neg_openPathLogCubeCutoff_sq hWidth j hCoef).const_mul 2
    rw [mul_zero] at h
    refine h.congr fun n ↦ ?_
    change 2 * (W n ^ j * Real.exp (-((1 / 18) * T n ^ 2))) = _
    unfold E
    rw [show (1 / 18) * T n ^ 2 = T n ^ 2 / 18 by ring]
    ring
  have hME : ∀ᶠ n in atTop, M n * E n ≤ 1 := by
    filter_upwards [hMW, (hFast 1 (by norm_num)).eventually (Iio_mem_nhds zero_lt_one)] with n hm he
    rw [pow_one] at he
    exact (mul_le_mul_of_nonneg_right hm (hE n)).trans he.le
  have hSmall : Tendsto (fun n ↦ Real.sqrt (2 * (W n ^ 3 * E n))) atTop (𝓝 0) := by
    have h := (hFast 3 le_rfl).const_mul (2 : ℝ)
    rw [mul_zero] at h
    simpa only [Function.comp_def, Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp h
  refine squeeze_zero' (Eventually.of_forall fun n ↦ div_nonneg (Real.sqrt_nonneg _) (hP n).le) ?_ hSmall
  filter_upwards [hME, hMW] with n hme hm
  have hBase : 1 ≤ 1 + E n := le_add_of_nonneg_right (hE n)
  have h1 : (1 + E n) ^ (m n + 1) - 1 ≤ Real.exp (M n * E n) - 1 := by
    apply sub_le_sub_right
    have h := pow_le_pow_left₀ (zero_le_one.trans hBase)
      ((add_comm (E n) 1 ▸ Real.add_one_le_exp (E n)) : 1 + E n ≤ Real.exp (E n)) (m n + 1)
    rw [← Real.exp_nat_mul] at h
    exact h
  have h2 : Real.exp (M n * E n) - 1 ≤ 2 * (W n * E n) := by
    have hME₀ := mul_nonneg (zero_le_one.trans (hM n)) (hE n)
    have h := Real.abs_exp_sub_one_le (show |M n * E n| ≤ 1 by rwa [abs_of_nonneg hME₀])
    have h' := (le_abs_self _).trans h
    rw [abs_of_nonneg hME₀] at h'
    exact h'.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hm (hE n)) (by norm_num))
  have h3 : (M n / W n)⁻¹ ≤ W n := by
    rw [inv_div]
    exact div_le_self (hWp n).le (hM n)
  change Real.sqrt ((1 + E n) ^ (m n + 1) - 1) / (M n / W n) ≤ _
  rw [div_eq_mul_inv]
  refine (mul_le_mul (Real.sqrt_le_sqrt (h1.trans h2)) h3
    (inv_nonneg.mpr (hP n).le) (Real.sqrt_nonneg _)).trans_eq ?_
  calc
    _ = Real.sqrt (2 * (W n * E n)) * Real.sqrt (W n ^ 2) := by rw [Real.sqrt_sq (hWp n).le]
    _ = _ := by
      rw [← Real.sqrt_mul (mul_nonneg (by norm_num) (mul_nonneg (hWp n).le (hE n)))]
      congr 1
      ring

end NHBandPoisson
