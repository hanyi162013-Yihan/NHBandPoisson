module

public import NHBandPoisson.RingWindowFiniteCircleCellMean

/-! A geometric cell's mean deficit is controlled by the square-root
mass increment. The square-root readout avoids inverse mass factors. -/

@[expose] public noncomputable section

open Set

namespace NHBandPoisson

def weightedGeometricMass (x y : ℝ) (θ : unitInterval) : ℝ :=
  Real.exp ((1-(θ:ℝ))*Real.log x+(θ:ℝ)*Real.log y)

theorem weightedGeometricMass_sqrt_sq {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (θ : unitInterval) :
    weightedGeometricMass (Real.sqrt x) (Real.sqrt y) θ ^ 2 =
      weightedGeometricMass x y θ := by
  unfold weightedGeometricMass
  rw [← Real.exp_nat_mul,Real.log_sqrt hx.le,Real.log_sqrt hy.le]
  push_cast
  congr 1
  ring

theorem weightedGeometricMass_le_arithmetic_sub_sqrt_increment {x y : ℝ}
    (hx : 0 < x) (hy : 0 < y) (θ : unitInterval) :
    weightedGeometricMass x y θ ≤ (1-(θ:ℝ))*x+(θ:ℝ)*y -
      (θ:ℝ)*(1-(θ:ℝ))*(Real.sqrt x-Real.sqrt y)^2 := by
  have hs := exp_weighted_log_le_arithmetic (Real.sqrt_pos.mpr hx) (Real.sqrt_pos.mpr hy) θ
  change weightedGeometricMass (Real.sqrt x) (Real.sqrt y) θ ≤ _ at hs
  have he := pow_le_pow_left₀ (Real.exp_nonneg _) hs 2
  change weightedGeometricMass (Real.sqrt x) (Real.sqrt y) θ ^ 2 ≤ _ at he
  rw [weightedGeometricMass_sqrt_sq hx hy θ] at he
  refine he.trans_eq ?_
  linear_combination (1-(θ:ℝ))*Real.sq_sqrt hx.le+(θ:ℝ)*Real.sq_sqrt hy.le

theorem weightedGeometricMass_unitIntervalRingCellComplement (x y : ℝ) (θ : unitInterval) :
    weightedGeometricMass x y (unitIntervalRingCellComplement θ) = weightedGeometricMass y x θ := by
  unfold weightedGeometricMass unitIntervalRingCellComplement
  dsimp
  congr 1
  ring

theorem weightedGeometricMass_add_unitIntervalRingCellComplement_ge {x y : ℝ} (hx : 0 < x)
    (hy : 0 < y) (θ : unitInterval) :
    x+y-(Real.sqrt x-Real.sqrt y)^2 ≤
      weightedGeometricMass x y θ+weightedGeometricMass x y (unitIntervalRingCellComplement θ) := by
  let u := ((1-(θ:ℝ))*Real.log x+(θ:ℝ)*Real.log y)/2
  let v := ((θ:ℝ)*Real.log x+(1-(θ:ℝ))*Real.log y)/2
  have h₁ : Real.exp u^2 = weightedGeometricMass x y θ := by
    rw [← Real.exp_nat_mul]
    unfold weightedGeometricMass u
    push_cast
    congr 1
    ring
  have h₂ : Real.exp v^2 = weightedGeometricMass x y (unitIntervalRingCellComplement θ) := by
    rw [weightedGeometricMass_unitIntervalRingCellComplement,← Real.exp_nat_mul]
    unfold weightedGeometricMass v
    push_cast
    congr 1
    ring
  have h₃ : Real.exp u*Real.exp v = Real.sqrt x*Real.sqrt y := by
    rw [← Real.exp_add,← Real.exp_log (Real.sqrt_pos.mpr hx),
      ← Real.exp_log (Real.sqrt_pos.mpr hy),← Real.exp_add,Real.log_sqrt hx.le,Real.log_sqrt hy.le]
    unfold u v
    congr 1
    ring
  rw [← h₁,← h₂]
  nlinarith only [sq_nonneg (Real.exp u-Real.exp v),h₃,Real.sq_sqrt hx.le,Real.sq_sqrt hy.le]

theorem sqrt_mass_sub_sq_le_mul_log_sub_sq {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    (Real.sqrt x-Real.sqrt y)^2 ≤ (x+y)*(Real.log x-Real.log y)^2/4 := by
  let B := Real.sqrt (x+y)
  have hX : Real.sqrt x ≤ B := Real.sqrt_le_sqrt (by linarith)
  have hY : Real.sqrt y ≤ B := Real.sqrt_le_sqrt (by linarith)
  have h := abs_sub_le_mul_abs_log_sub (Real.sqrt_pos.mpr hx) (Real.sqrt_pos.mpr hy) hX hY
  rw [Real.log_sqrt hx.le,Real.log_sqrt hy.le,← sub_div,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)] at h
  have hSq := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs,mul_pow,div_pow,sq_abs,Real.sq_sqrt (by positivity : 0 ≤ x+y)] at hSq
  linarith only [hSq]

end NHBandPoisson
