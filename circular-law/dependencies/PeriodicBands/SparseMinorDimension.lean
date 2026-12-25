module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.Order.Floor.Semiring

/-! # The sparse dimension and exponential minor cutoff used in Lemma C.7 -/

@[expose] public section
noncomputable section
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4000000

def sparseMinorDimension (w : ℕ) : ℕ := ⌊(w : ℝ) / (1 + Real.log w)⌋₊

theorem sparseMinorDimension_bounds {w : ℕ} (hw : 0 < w) :
    0 < sparseMinorDimension w ∧ sparseMinorDimension w ≤ w ∧
      (sparseMinorDimension w : ℝ) * Real.log w ≤ w := by
  have hwReal : 0 < (w : ℝ) := by exact_mod_cast hw
  have hLog := Real.log_natCast_nonneg w
  have hDen : 0 < 1 + Real.log (w : ℝ) := by linarith
  have hNonneg : 0 ≤ (w : ℝ) / (1 + Real.log w) := div_nonneg hwReal.le hDen.le
  have hFloor : (sparseMinorDimension w : ℝ) ≤ (w : ℝ) / (1 + Real.log w) := Nat.floor_le hNonneg
  have hMul := (le_div_iff₀ hDen).mp hFloor
  have hOne : (1 : ℝ) ≤ (w : ℝ) / (1 + Real.log w) := by
    apply (le_div_iff₀ hDen).mpr
    have h := Real.log_le_sub_one_of_pos hwReal
    linarith
  have hk : 1 ≤ sparseMinorDimension w := Nat.le_floor (by simpa only [Nat.cast_one] using hOne)
  have hkReal : 0 ≤ (sparseMinorDimension w : ℝ) := Nat.cast_nonneg _
  have hK : (sparseMinorDimension w : ℝ) ≤ w := by nlinarith [mul_nonneg hkReal hLog]
  exact ⟨hk, by exact_mod_cast hK, by nlinarith⟩

theorem sparse_minor_power_exponential_cutoff {δ w : ℝ} (hδ : 0 < δ) (hw : 1 ≤ w)
    {k : ℕ} (hk : 0 < k) (hkw : (k : ℝ) ≤ w) (hLog : (k : ℝ) * Real.log w ≤ w) :
    Real.exp (-((|Real.log δ| + 2) * w)) ≤ (δ / ((k : ℝ) * Real.sqrt w)) ^ k := by
  have hkReal : 0 < (k : ℝ) := by exact_mod_cast hk
  have hwPos : 0 < w := zero_lt_one.trans_le hw
  have hSqrt : 0 < Real.sqrt w := Real.sqrt_pos.mpr hwPos
  have hτ : 0 < δ / ((k : ℝ) * Real.sqrt w) := div_pos hδ (mul_pos hkReal hSqrt)
  have hLogK : Real.log (k : ℝ) ≤ Real.log w := Real.log_le_log hkReal hkw
  have hCost : (k : ℝ) * (-Real.log δ + Real.log (k : ℝ) + Real.log w / 2) ≤
      (|Real.log δ| + 2) * w := by
    have hA := mul_le_mul_of_nonneg_left (neg_le_abs (Real.log δ)) hkReal.le
    have hB := mul_le_mul_of_nonneg_left hLogK hkReal.le
    have hC := mul_le_mul_of_nonneg_right hkw (abs_nonneg (Real.log δ))
    nlinarith
  calc
    Real.exp (-((|Real.log δ| + 2) * w)) ≤
        Real.exp (Real.log ((δ / ((k : ℝ) * Real.sqrt w)) ^ k)) := by
      apply Real.exp_le_exp.mpr
      rw [Real.log_pow, Real.log_div hδ.ne' (mul_pos hkReal hSqrt).ne',
        Real.log_mul hkReal.ne' hSqrt.ne', Real.log_sqrt hwPos.le]
      nlinarith
    _ = _ := Real.exp_log (pow_pos hτ k)

theorem sparseMinorDimension_exponential_cutoff {δ : ℝ} (hδ : 0 < δ) {w : ℕ} (hw : 0 < w) :
    Real.exp (-((|Real.log δ| + 2) * w)) ≤
      (δ / ((sparseMinorDimension w : ℝ) * Real.sqrt w)) ^ sparseMinorDimension w := by
  have hBounds := sparseMinorDimension_bounds hw
  exact sparse_minor_power_exponential_cutoff hδ (by exact_mod_cast hw) hBounds.1
    (by exact_mod_cast hBounds.2.1) hBounds.2.2

end PeriodicBands
