module

public import PeriodicBands.SparseScalarErrorScale

/-! # The averaged scalar error has the paper's logarithmic rate

Only a first-order exponential bound and the floor lower bound for the
sparse dimension are needed to absorb the other exceptional events.
-/

@[expose] public section
noncomputable section
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4000000

theorem exp_negative_le_reciprocal {x : ℝ} (hx : 0 < x) : Real.exp (-x) ≤ 1 / x := by
  have hExp : x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
  rw [Real.exp_neg, one_div]
  exact (inv_le_inv₀ (Real.exp_pos x) hx).mpr hExp

theorem reciprocal_width_le_sqrt_log_ratio {w : ℕ} (hw : 0 < w) :
    1 / (w : ℝ) ≤ Real.sqrt ((1 + Real.log (w : ℝ)) / w) := by
  have hwR : (0 : ℝ) < w := by exact_mod_cast hw
  have hwOne : (1 : ℝ) ≤ w := by exact_mod_cast hw
  have hLog := Real.log_natCast_nonneg w
  apply (Real.le_sqrt (by positivity) (by positivity)).mpr
  have hRec : 1 / (w : ℝ) ≤ 1 := (div_le_one hwR).mpr hwOne
  have hSq : (1 / (w : ℝ)) ^ 2 ≤ 1 / (w : ℝ) := by nlinarith [div_pos (by norm_num : (0 : ℝ) < 1) hwR]
  exact hSq.trans (div_le_div_of_nonneg_right (by linarith : (1 : ℝ) ≤ 1 + Real.log (w : ℝ)) hwR.le)

theorem sparse_dimension_width_ratio_bound {w : ℕ} (hw : 0 < w) :
    (w : ℝ) / sparseMinorDimension w ≤ 2 * (1 + Real.log (w : ℝ)) := by
  have hLog := Real.log_natCast_nonneg w
  have hk : (0 : ℝ) < sparseMinorDimension w := by exact_mod_cast (sparseMinorDimension_bounds hw).1
  apply (div_le_iff₀ hk).mpr
  have h := (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (1 + Real.log (w : ℝ)))).mp
    (sparseMinorDimension_half_ratio_lower hw)
  nlinarith

def leastSingularRateConstant (a B C : ℝ) : ℝ := 3 * (12 / a + B + C * Real.sqrt 2)

theorem least_singular_averaged_failure_rate {a B C : ℝ} (ha : 0 < a) (hB : 0 ≤ B) (hC : 0 ≤ C)
    {w : ℕ} (hw : 0 < w) :
    let p := 3 * Real.exp (-(a / 4) * w) + B / (w : ℝ) ^ 3
    p + (w : ℝ) / sparseMinorDimension w * (p + C / Real.sqrt (sparseMinorDimension w : ℝ)) ≤
      leastSingularRateConstant a B C * (1 + Real.log (w : ℝ)) *
        Real.sqrt ((1 + Real.log (w : ℝ)) / w) := by
  let p := 3 * Real.exp (-(a / 4) * w) + B / (w : ℝ) ^ 3
  let l := 1 + Real.log (w : ℝ)
  let t := Real.sqrt (l / w)
  have hwR : (0 : ℝ) < w := by exact_mod_cast hw
  have hwOne : (1 : ℝ) ≤ w := by exact_mod_cast hw
  have hl : 1 ≤ l := by dsimp only [l]; linarith [Real.log_natCast_nonneg w]
  have ht : 0 ≤ t := Real.sqrt_nonneg _
  have hP : p ≤ (12 / a + B) / w := by
    have hExp := exp_negative_le_reciprocal (mul_pos (by positivity : (0 : ℝ) < a / 4) hwR)
    have hNoise : B / (w : ℝ) ^ 3 ≤ B / w :=
      div_le_div_of_nonneg_left hB hwR (by simpa only [pow_one] using pow_le_pow_right₀ hwOne (by omega : 1 ≤ 3))
    have hSum := add_le_add (mul_le_mul_of_nonneg_left hExp (by norm_num : (0 : ℝ) ≤ 3)) hNoise
    have hAlgebra : 3 * (1 / (a / 4 * (w : ℝ))) + B / w = (12 / a + B) / w := by
      field_simp [ha.ne', hwR.ne']
      <;> ring
    have hLeft : Real.exp (-(a / 4) * (w : ℝ)) = Real.exp (-(a / 4 * (w : ℝ))) := by
      congr 1
      ring
    dsimp only [p]
    rw [hLeft]
    exact hSum.trans_eq hAlgebra
  have hK : 0 ≤ 12 / a + B := by positivity
  have hPt : p ≤ (12 / a + B) * t := hP.trans (by
    rw [div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left (reciprocal_width_le_sqrt_log_ratio hw) hK)
  have hScalar : C / Real.sqrt (sparseMinorDimension w : ℝ) ≤ C * Real.sqrt 2 * t := by
    have h := mul_le_mul_of_nonneg_left (sparseMinorDimension_inverse_sqrt_bound hw) hC
    simpa only [t, l, mul_assoc, div_eq_mul_inv, one_mul] using h
  have hSum : p + C / Real.sqrt (sparseMinorDimension w : ℝ) ≤ (12 / a + B + C * Real.sqrt 2) * t := by
    nlinarith [hPt, hScalar]
  have hCoefficient : 1 + (w : ℝ) / sparseMinorDimension w ≤ 3 * l := by
    have h := sparse_dimension_width_ratio_bound hw
    dsimp only [l] at hl ⊢
    linarith
  have hProduct := mul_le_mul hCoefficient hSum (by positivity : 0 ≤ p + C / Real.sqrt (sparseMinorDimension w : ℝ))
    (by positivity : (0 : ℝ) ≤ 3 * l)
  calc
    _ ≤ (1 + (w : ℝ) / sparseMinorDimension w) * (p + C / Real.sqrt (sparseMinorDimension w : ℝ)) := by
      have hs : 0 ≤ C / Real.sqrt (sparseMinorDimension w : ℝ) := by positivity
      nlinarith
    _ ≤ 3 * l * ((12 / a + B + C * Real.sqrt 2) * t) := hProduct
    _ = _ := by unfold leastSingularRateConstant; ring

end PeriodicBands
