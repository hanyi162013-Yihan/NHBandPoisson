module

public import Mathlib.Analysis.Calculus.Taylor

/-! # Quadratic and cubic bounds for the same second-order Taylor remainder -/

@[expose] public section
noncomputable section
open Set
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 6000000

def quadraticTaylorAtZero (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  f 0 + deriv f 0 * x + iteratedDeriv 2 f 0 * x ^ 2 / 2

theorem taylor_within_zero_first_second {f : ℝ → ℝ} (hf : ContDiff ℝ 3 f)
    {x : ℝ} (hx : x ≠ 0) :
    taylorWithinEval f 1 (uIcc 0 x) 0 x = f 0 + deriv f 0 * x ∧
    taylorWithinEval f 2 (uIcc 0 x) 0 x = quadraticTaylorAtZero f x := by
  have hUnique := uniqueDiffOn_uIcc hx.symm
  have hMem : (0 : ℝ) ∈ uIcc 0 x := left_mem_uIcc
  have hCont1 : ContDiffAt ℝ 1 f 0 := hf.contDiffAt.of_le (by norm_num)
  have hCont2 : ContDiffAt ℝ 2 f 0 := hf.contDiffAt.of_le (by norm_num)
  have h1 : iteratedDerivWithin 1 f (uIcc 0 x) 0 = deriv f 0 := by
    rw [iteratedDerivWithin_eq_iteratedDeriv hUnique hCont1 hMem, iteratedDeriv_one]
  have h2 : iteratedDerivWithin 2 f (uIcc 0 x) 0 = iteratedDeriv 2 f 0 :=
    iteratedDerivWithin_eq_iteratedDeriv hUnique hCont2 hMem
  constructor
  · norm_num [taylorWithinEval_succ, h1, smul_eq_mul] <;> ring
  · norm_num [taylorWithinEval_succ, h1, h2, smul_eq_mul, quadraticTaylorAtZero] <;> ring

theorem first_taylor_remainder_second_derivative_bound {f : ℝ → ℝ} (hf : ContDiff ℝ 3 f)
    {C₂ : ℝ} (hC₂ : ∀ t, |iteratedDeriv 2 f t| ≤ C₂) (x : ℝ) :
    |f x - (f 0 + deriv f 0 * x)| ≤ C₂ * x ^ 2 / 2 := by
  by_cases hx : x = 0
  · simp only [hx, mul_zero, add_zero, sub_self, abs_zero, zero_pow two_ne_zero, mul_zero, zero_div]
    exact le_rfl
  obtain ⟨t, ht, hEq⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := 1) (Ne.symm hx)
    (hf.of_le (by norm_num)).contDiffOn
  rw [(taylor_within_zero_first_second hf hx).1] at hEq
  rw [hEq]
  norm_num only [sub_zero, Nat.factorial, abs_div, abs_mul, abs_pow, sq_abs]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (hC₂ t) (sq_nonneg x)) (by norm_num)

theorem quadratic_taylor_remainder_quadratic_bound {f : ℝ → ℝ} (hf : ContDiff ℝ 3 f)
    {C₂ : ℝ} (hC₂ : ∀ t, |iteratedDeriv 2 f t| ≤ C₂) (x : ℝ) :
    |f x - quadraticTaylorAtZero f x| ≤ C₂ * x ^ 2 := by
  have hFirst := first_taylor_remainder_second_derivative_bound hf hC₂ x
  have hCoeff : |iteratedDeriv 2 f 0 * x ^ 2 / 2| ≤ C₂ * x ^ 2 / 2 := by
    rw [abs_div, abs_mul, abs_of_nonneg (sq_nonneg x), abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (hC₂ 0) (sq_nonneg x)) (by norm_num)
  have hEq : f x - quadraticTaylorAtZero f x =
      (f x - (f 0 + deriv f 0 * x)) - iteratedDeriv 2 f 0 * x ^ 2 / 2 := by unfold quadraticTaylorAtZero; ring
  rw [hEq]
  exact (abs_sub _ _).trans ((add_le_add hFirst hCoeff).trans_eq (by ring))

theorem quadratic_taylor_remainder_cubic_bound {f : ℝ → ℝ} (hf : ContDiff ℝ 3 f)
    {C₃ : ℝ} (hC₃ : ∀ t, |iteratedDeriv 3 f t| ≤ C₃) (x : ℝ) :
    |f x - quadraticTaylorAtZero f x| ≤ C₃ * |x| ^ 3 / 6 := by
  by_cases hx : x = 0
  · simp [hx, quadraticTaylorAtZero]
  obtain ⟨t, ht, hEq⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := 2) (Ne.symm hx) hf.contDiffOn
  rw [(taylor_within_zero_first_second hf hx).2] at hEq
  rw [hEq]
  norm_num only [sub_zero, Nat.factorial, abs_div, abs_mul, abs_pow]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (hC₃ t) (pow_nonneg (abs_nonneg x) 3)) (by norm_num)

end PeriodicBands
