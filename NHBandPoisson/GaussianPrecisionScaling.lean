module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! A scalar bound on the Gaussian partition change under a relative
decrease of the precision. -/

@[expose] public noncomputable section

namespace NHBandPoisson

theorem inv_pow_sqrt_one_sub_le_exp {b : ℝ} (hb : 0 ≤ b) (hb' : b ≤ 1 / 2) (k : ℕ) :
    ((Real.sqrt (1 - b)) ^ k)⁻¹ ≤ Real.exp (b * (k : ℝ)) := by
  let a := 1 - b
  have ha₁ : (1 / 2 : ℝ) ≤ a := by unfold a; linarith only [hb']
  have ha : 0 < a := (by norm_num : (0 : ℝ) < 1 / 2).trans_le ha₁
  have h := Real.one_sub_inv_le_log_of_pos ha
  have he : a⁻¹ - 1 ≤ 2 * b := by
    rw [inv_eq_one_div, div_sub_one ha.ne']
    have hs : (1 - a) / a ≤ (1 - a) / (1 / 2 : ℝ) :=
      div_le_div_of_nonneg_left (by unfold a; linarith only [hb]) (by norm_num) ha₁
    exact hs.trans_eq (by unfold a; ring)
  have hLog : -Real.log (Real.sqrt a) ≤ b := by
    rw [Real.log_sqrt ha.le]
    linarith only [h, he]
  change ((Real.sqrt a) ^ k)⁻¹ ≤ _
  rw [← Real.exp_log (Real.sqrt_pos.mpr ha), ← Real.exp_nat_mul, ← Real.exp_neg]
  apply Real.exp_le_exp.mpr
  calc
    _ = (k : ℝ) * -Real.log (Real.sqrt a) := by ring
    _ ≤ (k : ℝ) * b := mul_le_mul_of_nonneg_left hLog (Nat.cast_nonneg k)
    _ = _ := mul_comm _ _

end NHBandPoisson
