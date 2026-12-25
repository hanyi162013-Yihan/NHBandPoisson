module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! A cubic remainder for the entropy density near a unit block mass. -/

@[expose] public section

open scoped BigOperators

namespace NHBandPoisson

theorem abs_log_one_add_sub_quadratic_le {x : ℝ} (hx : |x| ≤ 1 / 2) :
    |Real.log (1 + x) - (x - x ^ 2 / 2)| ≤ 2 * |x| ^ 3 := by
  have hSmall : |(-x : ℝ)| < 1 := by
    rw [abs_neg]
    exact hx.trans_lt (by norm_num)
  have h := Real.abs_log_sub_add_sum_range_le hSmall 2
  have he : (∑ i ∈ Finset.range 2, (-x) ^ (i + 1) / (i + 1 : ℝ)) + Real.log (1 - -x) =
      Real.log (1 + x) - (x - x ^ 2 / 2) := by
    rw [sub_neg_eq_add]
    norm_num [Finset.sum_range_succ]
    ring
  rw [he, abs_neg] at h
  refine h.trans ((div_le_iff₀ (by linarith only [hx])).mpr ?_)
  calc
    |x| ^ 3 ≤ 2 * (1 - |x|) * |x| ^ 3 :=
      le_mul_of_one_le_left (pow_nonneg (abs_nonneg _) _) (by linarith only [hx])
    _ = 2 * |x| ^ 3 * (1 - |x|) := by ring

theorem abs_mulLog_one_add_sub_quadratic_le {x : ℝ} (hx : |x| ≤ 1 / 2) :
    |(1 + x) * Real.log (1 + x) - x - x ^ 2 / 2| ≤ 4 * |x| ^ 3 := by
  let R := Real.log (1 + x) - (x - x ^ 2 / 2)
  have hR : |R| ≤ 2 * |x| ^ 3 := abs_log_one_add_sub_quadratic_le hx
  have h₁ : |1 + x| ≤ 3 / 2 := by
    have h := abs_add_le (1 : ℝ) x
    rw [abs_one] at h
    linarith only [h, hx]
  rw [show (1 + x) * Real.log (1 + x) - x - x ^ 2 / 2 = (1 + x) * R + -(x ^ 3 / 2) by
    dsimp only [R]
    ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_neg, abs_div, abs_pow, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  calc
    _ ≤ (3 / 2 : ℝ) * (2 * |x| ^ 3) + |x| ^ 3 / 2 :=
      add_le_add (mul_le_mul h₁ hR (abs_nonneg _) (by norm_num)) le_rfl
    _ ≤ _ := by nlinarith only [pow_nonneg (abs_nonneg x) 3]

end NHBandPoisson

