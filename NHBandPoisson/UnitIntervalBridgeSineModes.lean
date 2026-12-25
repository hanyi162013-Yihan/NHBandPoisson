module

public import NHBandPoisson.UnitIntervalBridgeCovarianceIntegral
public import NHBandPoisson.UnitIntervalWeightedPathIntegral
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! The sine modes diagonalize the covariance kernel of the
unit-interval Brownian bridge. -/

@[expose] public noncomputable section

open MeasureTheory Set

namespace NHBandPoisson

def unitIntervalSineFrequency (n : ℕ) : ℝ :=
  ((n:ℝ)+1)*Real.pi

def unitIntervalSineWave (n : ℕ) (t : ℝ) : ℝ :=
  Real.sin (unitIntervalSineFrequency n*t)

theorem unitIntervalSineFrequency_pos (n : ℕ) : 0 < unitIntervalSineFrequency n := by
  unfold unitIntervalSineFrequency
  positivity

theorem continuous_unitIntervalSineWave (n : ℕ) : Continuous (unitIntervalSineWave n) :=
  Real.continuous_sin.comp (continuous_id.const_mul _)

@[simp] theorem unitIntervalSineWave_one (n : ℕ) : unitIntervalSineWave n 1 = 0 := by
  rw [unitIntervalSineWave,mul_one,unitIntervalSineFrequency,← Nat.cast_succ,Real.sin_nat_mul_pi]

private theorem integral_time_mul_sin {v : ℝ} (hv : v ≠ 0) (a b : ℝ) :
    (∫ t in a..b, t*Real.sin (v*t)) =
      (Real.sin (v*b)-v*b*Real.cos (v*b))/v^2-
        (Real.sin (v*a)-v*a*Real.cos (v*a))/v^2 := by
  let S (t : ℝ) := (Real.sin (v*t)-v*t*Real.cos (v*t))/v^2
  change _ = S b-S a
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
  · intro t _
    have hV := (hasDerivAt_id t).const_mul v
    have h := (hV.sin.sub (hV.mul hV.cos)).div_const (v^2)
    convert h using 1 <;> first | rfl | (simp only [S,id_eq,Pi.mul_apply] <;> field_simp [hv] <;> ring)
  · exact ((continuous_id).mul (Real.continuous_sin.comp (continuous_id.const_mul v))).intervalIntegrable _ _

private theorem integral_one_sub_time_mul_sin {v : ℝ} (hv : v ≠ 0) (a b : ℝ) :
    (∫ t in a..b, (1-t)*Real.sin (v*t)) =
      ((v*b-v)*Real.cos (v*b)-Real.sin (v*b))/v^2-
        ((v*a-v)*Real.cos (v*a)-Real.sin (v*a))/v^2 := by
  let S (t : ℝ) := ((v*t-v)*Real.cos (v*t)-Real.sin (v*t))/v^2
  change _ = S b-S a
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
  · intro t _
    have hV := (hasDerivAt_id t).const_mul v
    have h := (((hV.sub_const v).mul hV.cos).sub hV.sin).div_const (v^2)
    convert h using 1 <;> first | rfl | (simp only [S,id_eq,Pi.mul_apply] <;> field_simp [hv] <;> ring)
  · exact ((continuous_const.sub continuous_id).mul
      (Real.continuous_sin.comp (continuous_id.const_mul v))).intervalIntegrable _ _

set_option maxHeartbeats 9000000 in
theorem integral_unitIntervalBridgeCovarianceKernel_mul_sineWave (n : ℕ) {s : ℝ}
    (hs : s ∈ Icc 0 1) :
    (∫ t, unitIntervalBridgeCovarianceKernel s t*unitIntervalSineWave n t ∂unitIntervalUniformReal) =
      unitIntervalSineWave n s/(unitIntervalSineFrequency n)^2 := by
  let v := unitIntervalSineFrequency n
  let k (t : ℝ) := unitIntervalBridgeCovarianceKernel s t*Real.sin (v*t)
  have hv : v ≠ 0 := (unitIntervalSineFrequency_pos n).ne'
  have hSin : Real.sin v = 0 := by simpa only [v,unitIntervalSineWave,mul_one] using unitIntervalSineWave_one n
  have hk : Continuous k := (continuous_unitIntervalBridgeCovarianceKernel.comp
    (continuous_const.prodMk continuous_id)).mul (Real.continuous_sin.comp (continuous_id.const_mul v))
  have h₁ : (∫ t in 0..s, k t) = (1-s)*(∫ t in 0..s, t*Real.sin (v*t)) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hs.1] at ht
    change (min s t-s*t)*Real.sin (v*t) = _
    rw [min_eq_right ht.2]
    ring
  have h₂ : (∫ t in s..1, k t) = s*(∫ t in s..1, (1-t)*Real.sin (v*t)) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hs.2] at ht
    change (min s t-s*t)*Real.sin (v*t) = _
    rw [min_eq_left ht.1]
    ring
  change (∫ t, k t ∂unitIntervalUniformReal) = Real.sin (v*s)/v^2
  rw [unitIntervalUniformReal,integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (show (0:ℝ) ≤ 1 from zero_le_one),
    ← intervalIntegral.integral_add_adjacent_intervals (hk.intervalIntegrable 0 s) (hk.intervalIntegrable s 1),
    h₁,h₂,integral_time_mul_sin hv,integral_one_sub_time_mul_sin hv]
  simp only [mul_zero,Real.sin_zero,sub_zero,zero_div,mul_one,sub_self,zero_mul,hSin]
  ring

private theorem integral_cos_int_mul_pi (j : ℤ) :
    (∫ t in (0:ℝ)..1, Real.cos ((j:ℝ)*Real.pi*t)) = if j = 0 then 1 else 0 := by
  by_cases hj : j = 0
  · simp [hj]
  · rw [if_neg hj]
    let v := (j:ℝ)*Real.pi
    have hv : v ≠ 0 := mul_ne_zero (by exact_mod_cast hj) Real.pi_ne_zero
    have he : (∫ t in (0:ℝ)..1, Real.cos (v*t)) = Real.sin (v*1)/v-Real.sin (v*0)/v := by
      apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f:=fun t ↦ Real.sin (v*t)/v)
      · intro t _
        have h := (((hasDerivAt_id t).const_mul v).sin).div_const v
        convert h using 1 <;> first | rfl | (simp [hv] <;> field_simp [hv])
      · exact (Real.continuous_cos.comp (continuous_id.const_mul v)).intervalIntegrable _ _
    rw [he,mul_one,mul_zero,Real.sin_zero,zero_div,sub_zero]
    change Real.sin ((j:ℝ)*Real.pi)/v = 0
    rw [Real.sin_int_mul_pi,zero_div]

set_option maxHeartbeats 9000000 in
theorem integral_unitIntervalSineWave_mul (m n : ℕ) :
    (∫ t, unitIntervalSineWave m t*unitIntervalSineWave n t ∂unitIntervalUniformReal) =
      if m = n then 1/2 else 0 := by
  rw [unitIntervalUniformReal,integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (show (0:ℝ) ≤ 1 from zero_le_one)]
  let j := (m:ℤ)-(n:ℤ)
  let k := (m:ℤ)+(n:ℤ)+2
  let C (l : ℤ) (t : ℝ) := Real.cos ((l:ℝ)*Real.pi*t)
  have he : (∫ t in (0:ℝ)..1, unitIntervalSineWave m t*unitIntervalSineWave n t) =
      (1/2:ℝ)*(∫ t in (0:ℝ)..1, C j t-C k t) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro t _
    let x := unitIntervalSineFrequency m*t
    let y := unitIntervalSineFrequency n*t
    have hx : (j:ℝ)*Real.pi*t = x-y := by dsimp [j,x,y,unitIntervalSineFrequency]; push_cast; ring
    have hy : (k:ℝ)*Real.pi*t = x+y := by dsimp [k,x,y,unitIntervalSineFrequency]; push_cast; ring
    change Real.sin x*Real.sin y = (1/2)*(Real.cos ((j:ℝ)*Real.pi*t)-Real.cos ((k:ℝ)*Real.pi*t))
    rw [hx,hy,Real.cos_sub,Real.cos_add]
    ring
  have hC (l : ℤ) : IntervalIntegrable (C l) volume 0 1 :=
    (Real.continuous_cos.comp (continuous_id.const_mul _)).intervalIntegrable _ _
  rw [he,intervalIntegral.integral_sub (hC j) (hC k),show (∫ t in (0:ℝ)..1, C j t) = _ from integral_cos_int_mul_pi j,
    show (∫ t in (0:ℝ)..1, C k t) = _ from integral_cos_int_mul_pi k]
  have hk : k ≠ 0 := by dsimp [k]; omega
  have hj : j = 0 ↔ m = n := by dsimp [j]; omega
  rw [if_neg hk,sub_zero]
  by_cases h : m = n <;> simp [h,hj]

def unitIntervalNormalizedSineMode (n : ℕ) : C(unitInterval, ℝ) :=
  ⟨fun t ↦ Real.sqrt 2*unitIntervalSineWave n (t:ℝ),
    ((continuous_unitIntervalSineWave n).comp continuous_subtype_val).const_mul _⟩

@[simp] theorem unitIntervalNormalizedSineMode_apply (n : ℕ) (t : unitInterval) :
    unitIntervalNormalizedSineMode n t = Real.sqrt 2*unitIntervalSineWave n (t:ℝ) := rfl

def unitIntervalSineCoordinate (n : ℕ) : C(unitInterval, ℝ) →L[ℝ] ℝ :=
  unitIntervalWeightedPathIntegralCLM (unitIntervalNormalizedSineMode n)


end NHBandPoisson
