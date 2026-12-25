module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! # An explicit exponential coordinate threshold for the kernel argument -/

@[expose] public section
noncomputable section
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4000000

theorem deformed_norm_plus_sparse_coefficient_bound {w S C L : ℝ}
    (hw : 1 ≤ w) (hS : 0 ≤ S) (hC : 0 ≤ C) (hL : 0 ≤ L) :
    w * Real.exp S + Real.sqrt (L * w) + Real.exp (-S - C * w) ≤
      Real.exp (S + (L + 3) * w) := by
  have hw0 : 0 ≤ w := zero_le_one.trans hw
  have hB : 0 ≤ S + (L + 1) * w := by positivity
  have hwExp : w ≤ Real.exp w := by have h := Real.add_one_le_exp w; linarith
  have hFirst : w * Real.exp S ≤ Real.exp (S + (L + 1) * w) := by
    apply (mul_le_mul_of_nonneg_right hwExp (Real.exp_pos S).le).trans
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    nlinarith
  have hSecond : Real.sqrt (L * w) ≤ Real.exp (S + (L + 1) * w) := by
    have ht : 0 ≤ L * w := mul_nonneg hL hw0
    have hRoot : Real.sqrt (L * w) ≤ L * w + 1 := by
      apply Real.sqrt_le_iff.mpr
      exact ⟨by linarith, by nlinarith⟩
    have hExp := Real.add_one_le_exp (S + (L + 1) * w)
    nlinarith
  have hThird : Real.exp (-S - C * w) ≤ Real.exp (S + (L + 1) * w) := by
    apply Real.exp_le_exp.mpr
    nlinarith [mul_nonneg hC hw0]
  have hSum : w * Real.exp S + Real.sqrt (L * w) + Real.exp (-S - C * w) ≤
      3 * Real.exp (S + (L + 1) * w) := by linarith
  have hThree : (3 : ℝ) ≤ Real.exp 2 := by have h := Real.add_one_le_exp (2 : ℝ); norm_num at h ⊢; linarith
  apply hSum.trans
  apply (mul_le_mul_of_nonneg_right hThree (Real.exp_pos _).le).trans
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  nlinarith

theorem exponential_kernel_threshold_strict {w S C L : ℝ}
    (hw : 1 ≤ w) (hS : 0 ≤ S) (hC : 0 ≤ C) (hL : 0 ≤ L) :
    (w * Real.exp S + Real.sqrt (L * w) + Real.exp (-S - C * w)) *
      (Real.sqrt w * Real.exp (-2 * S - (C + L + 5) * w)) < Real.exp (-S - C * w) := by
  have hM := deformed_norm_plus_sparse_coefficient_bound hw hS hC hL
  have hRoot : Real.sqrt w ≤ w := Real.sqrt_le_iff.mpr ⟨zero_le_one.trans hw, by nlinarith⟩
  have hW : Real.sqrt w ≤ Real.exp w := hRoot.trans (by have h := Real.add_one_le_exp w; linarith)
  calc
    _ ≤ Real.exp (S + (L + 3) * w) *
        (Real.exp w * Real.exp (-2 * S - (C + L + 5) * w)) := by
      apply mul_le_mul hM (mul_le_mul_of_nonneg_right hW (Real.exp_pos _).le)
        (by positivity) (Real.exp_pos _).le
    _ = Real.exp (-S - (C + 1) * w) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    _ < _ := Real.exp_lt_exp.mpr (by linarith)

end PeriodicBands
