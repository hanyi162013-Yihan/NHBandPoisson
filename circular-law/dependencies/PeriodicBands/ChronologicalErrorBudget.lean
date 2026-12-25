module

public import PeriodicBands.SparseScalarErrorScale
public import PeriodicBands.OriginalDeterminantConstants

/-! # Putting the chronological error terms in the paper's form -/

@[expose] public section
noncomputable section
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4000000

theorem chronological_error_budget_bound {w q : ℕ} (hw : 0 < w) (hq : q ≤ w)
    {a d A P C r : ℝ} (ha : 0 ≤ a) (hd : 0 ≤ d) (hA : 0 ≤ A) (hP : 0 ≤ P) (hC : 0 ≤ C) :
    A * Real.exp (-a * q) + (P * Real.exp (-d * w) + r + (q : ℝ) * C / Real.sqrt (sparseMinorDimension w)) ≤
      (A + P) * Real.exp (-min a d * q) +
        (q : ℝ) * (C * Real.sqrt 2) * Real.sqrt ((1 + Real.log (w : ℝ)) / w) + r := by
  have hqR : (q : ℝ) ≤ w := by exact_mod_cast hq
  have hq0 : (0 : ℝ) ≤ q := by positivity
  have hRate0 : 0 ≤ min a d := le_min ha hd
  have hEarly : Real.exp (-a * q) ≤ Real.exp (-min a d * q) := by
    apply Real.exp_le_exp.mpr
    nlinarith [min_le_left a d]
  have hSupport : Real.exp (-d * w) ≤ Real.exp (-min a d * q) := by
    apply Real.exp_le_exp.mpr
    have hOne := mul_le_mul_of_nonneg_left hqR hRate0
    have hTwo := mul_le_mul_of_nonneg_right (min_le_right a d) (Nat.cast_nonneg w : (0 : ℝ) ≤ w)
    linarith
  have hScalar := mul_le_mul_of_nonneg_left (sparseMinorDimension_inverse_sqrt_bound hw)
    (mul_nonneg hq0 hC)
  have hEarlyA := mul_le_mul_of_nonneg_left hEarly hA
  have hSupportP := mul_le_mul_of_nonneg_left hSupport hP
  have hScalar' : (q : ℝ) * C / Real.sqrt (sparseMinorDimension w) ≤
      (q : ℝ) * (C * Real.sqrt 2) * Real.sqrt ((1 + Real.log (w : ℝ)) / w) := by
    convert hScalar using 1 <;> ring
  nlinarith

theorem large_q_scalar_budget_at_least_one {w q : ℕ} (hw : 16 ≤ w) (hq : w ≤ 4 * q) :
    1 ≤ (q : ℝ) * Real.sqrt ((1 + Real.log (w : ℝ)) / w) := by
  have hwR : (16 : ℝ) ≤ w := by exact_mod_cast hw
  have hwPos : (0 : ℝ) < w := by linarith
  have hqR : (w : ℝ) ≤ 4 * q := by exact_mod_cast hq
  have hRoot : 0 < Real.sqrt (w : ℝ) := Real.sqrt_pos.mpr hwPos
  have hRootSmall : Real.sqrt (w : ℝ) ≤ w / 4 := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    nlinarith [mul_nonneg hwPos.le (sub_nonneg.mpr hwR)]
  have hDen : (1 : ℝ) ≤ 1 + Real.log (w : ℝ) := by linarith [Real.log_natCast_nonneg w]
  have hScale : 1 / Real.sqrt (w : ℝ) ≤ Real.sqrt ((1 + Real.log (w : ℝ)) / w) := by
    have h := Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hDen hwPos.le)
    simpa only [Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 1), Real.sqrt_one] using h
  have hQRoot : Real.sqrt (w : ℝ) ≤ q := by linarith
  have hOne : 1 ≤ (q : ℝ) / Real.sqrt (w : ℝ) := (one_le_div hRoot).mpr hQRoot
  have h := mul_le_mul_of_nonneg_left hScale (Nat.cast_nonneg q : (0 : ℝ) ≤ q)
  have h' : (q : ℝ) / Real.sqrt (w : ℝ) ≤ (q : ℝ) * Real.sqrt ((1 + Real.log (w : ℝ)) / w) := by
    simpa only [mul_one_div] using h
  exact hOne.trans h'

end PeriodicBands
