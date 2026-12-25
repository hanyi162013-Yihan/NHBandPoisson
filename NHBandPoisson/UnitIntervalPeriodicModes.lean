module

public import NHBandPoisson.UnitIntervalBridgeSineModes

/-! Mean-zero, real Fourier modes on an interval of length one. -/

@[expose] public noncomputable section

open MeasureTheory Set

namespace NHBandPoisson

def unitIntervalPeriodicFrequency (n : ℕ) : ℝ :=
  ((n : ℝ) + 1) * (2 * Real.pi)

theorem unitIntervalPeriodicFrequency_pos (n : ℕ) : 0 < unitIntervalPeriodicFrequency n := by
  unfold unitIntervalPeriodicFrequency
  positivity

def unitIntervalPeriodicWave (n : ℕ) (b : Bool) (t : ℝ) : ℝ :=
  if b then Real.sin (unitIntervalPeriodicFrequency n * t)
  else Real.cos (unitIntervalPeriodicFrequency n * t)

theorem continuous_unitIntervalPeriodicWave (n : ℕ) (b : Bool) :
    Continuous (unitIntervalPeriodicWave n b) := by
  cases b
  · exact Real.continuous_cos.comp (continuous_id.const_mul _)
  · exact Real.continuous_sin.comp (continuous_id.const_mul _)

@[simp] theorem unitIntervalPeriodicWave_true (n : ℕ) (t : ℝ) :
    unitIntervalPeriodicWave n true t = Real.sin (unitIntervalPeriodicFrequency n * t) := rfl

@[simp] theorem unitIntervalPeriodicWave_false (n : ℕ) (t : ℝ) :
    unitIntervalPeriodicWave n false t = Real.cos (unitIntervalPeriodicFrequency n * t) := rfl

theorem unitIntervalPeriodicWave_true_eq_sineWave (n : ℕ) :
    unitIntervalPeriodicWave n true = unitIntervalSineWave (2*n+1) := by
  funext t
  simp only [unitIntervalPeriodicWave_true,unitIntervalSineWave,unitIntervalSineFrequency,
    unitIntervalPeriodicFrequency]
  congr 1
  push_cast
  ring

private theorem sin_period (j : ℤ) : Real.sin ((j:ℝ)*(2*Real.pi)) = 0 := by
  rw [show (j:ℝ)*(2*Real.pi) = ((2*j:ℤ):ℝ)*Real.pi by push_cast; ring,
    Real.sin_int_mul_pi]

theorem integral_cos_int_mul_two_pi (j : ℤ) :
    (∫ t, Real.cos ((j:ℝ)*(2*Real.pi)*t) ∂unitIntervalUniformReal) =
      if j = 0 then 1 else 0 := by
  rw [unitIntervalUniformReal,integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (show (0:ℝ) ≤ 1 from zero_le_one)]
  by_cases hj : j = 0
  · simp [hj]
  · rw [ite_eq_right hj]
    let v := (j:ℝ)*(2*Real.pi)
    have hv : v ≠ 0 := mul_ne_zero (by exact_mod_cast hj) (by positivity)
    have h : (∫ t in (0:ℝ)..1, Real.cos (v*t)) = Real.sin (v*1)/v-Real.sin (v*0)/v := by
      apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t ↦ Real.sin (v*t)/v)
      · intro t _
        have h := (((hasDerivAt_id t).const_mul v).sin).div_const v
        convert h using 1 <;> first | rfl | simp [hv]
      · exact (Real.continuous_cos.comp (continuous_id.const_mul v)).intervalIntegrable _ _
    rw [h,mul_one,mul_zero,Real.sin_zero,zero_div,sub_zero]
    change Real.sin ((j:ℝ)*(2*Real.pi))/v = 0
    rw [sin_period,zero_div]

theorem integral_sin_int_mul_two_pi (j : ℤ) :
    (∫ t, Real.sin ((j:ℝ)*(2*Real.pi)*t) ∂unitIntervalUniformReal) = 0 := by
  rw [unitIntervalUniformReal,integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (show (0:ℝ) ≤ 1 from zero_le_one)]
  by_cases hj : j = 0
  · simp [hj]
  · let v := (j:ℝ)*(2*Real.pi)
    have hv : v ≠ 0 := mul_ne_zero (by exact_mod_cast hj) (by positivity)
    have h : (∫ t in (0:ℝ)..1, Real.sin (v*t)) = -Real.cos (v*1)/v - -Real.cos (v*0)/v := by
      apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t ↦ -Real.cos (v*t)/v)
      · intro t _
        have h := (((hasDerivAt_id t).const_mul v).cos.neg).div_const v
        convert h using 1 <;> first | rfl | simp [hv]
      · exact (Real.continuous_sin.comp (continuous_id.const_mul v)).intervalIntegrable _ _
    rw [h,mul_one,mul_zero,Real.cos_zero]
    change -Real.cos ((j:ℝ)*(2*Real.pi))/v - -1/v = 0
    rw [Real.cos_int_mul_two_pi,sub_self]

@[simp] theorem sin_unitIntervalPeriodicFrequency (n : ℕ) :
    Real.sin (unitIntervalPeriodicFrequency n) = 0 := by
  simpa only [unitIntervalPeriodicFrequency,Int.cast_add,Int.cast_natCast,Int.cast_one]
    using sin_period ((n:ℤ)+1)

@[simp] theorem cos_unitIntervalPeriodicFrequency (n : ℕ) :
    Real.cos (unitIntervalPeriodicFrequency n) = 1 := by
  rw [unitIntervalPeriodicFrequency,← Nat.cast_succ,Real.cos_nat_mul_two_pi]

theorem integral_unitIntervalPeriodicWave (n : ℕ) (b : Bool) :
    (∫ t, unitIntervalPeriodicWave n b t ∂unitIntervalUniformReal) = 0 := by
  cases b
  · have h := integral_cos_int_mul_two_pi ((n:ℤ)+1)
    rw [ite_eq_right (by omega)] at h
    simpa only [unitIntervalPeriodicWave_false,unitIntervalPeriodicFrequency,
      Int.cast_add,Int.cast_natCast,Int.cast_one] using h
  · simpa only [unitIntervalPeriodicWave_true,unitIntervalPeriodicFrequency,
      Int.cast_add,Int.cast_natCast,Int.cast_one] using integral_sin_int_mul_two_pi ((n:ℤ)+1)

def unitIntervalNormalizedPeriodicMode (n : ℕ) (b : Bool) : C(unitInterval, ℝ) :=
  ⟨fun t ↦ Real.sqrt 2 * unitIntervalPeriodicWave n b (t:ℝ),
    ((continuous_unitIntervalPeriodicWave n b).comp continuous_subtype_val).const_mul _⟩

@[simp] theorem unitIntervalNormalizedPeriodicMode_apply (n : ℕ) (b : Bool) (t : unitInterval) :
    unitIntervalNormalizedPeriodicMode n b t = Real.sqrt 2 * unitIntervalPeriodicWave n b (t:ℝ) :=
  rfl

def unitIntervalPeriodicCoordinate (n : ℕ) (b : Bool) : C(unitInterval, ℝ) →L[ℝ] ℝ :=
  unitIntervalWeightedPathIntegralCLM (unitIntervalNormalizedPeriodicMode n b)

theorem unitIntervalPeriodicCoordinate_eq_integral (n : ℕ) (b : Bool) (f : C(unitInterval, ℝ)) :
    unitIntervalPeriodicCoordinate n b f = Real.sqrt 2 *
      (∫ t, f (projIcc 0 1 zero_le_one t) * unitIntervalPeriodicWave n b t
        ∂unitIntervalUniformReal) := by
  let P := projIcc 0 1 (show (0:ℝ) ≤ 1 from zero_le_one)
  have hS : ∀ᵐ t ∂unitIntervalUniformReal, t ∈ Icc (0:ℝ) 1 := ae_restrict_mem measurableSet_Icc
  change (∫ t, f (P t) * unitIntervalNormalizedPeriodicMode n b (P t) ∂unitIntervalUniformReal) = _
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [hS] with t ht
  have he : (P t:ℝ) = t := by
    change max 0 (min 1 t) = t
    rw [min_eq_right ht.2,max_eq_right ht.1]
  rw [unitIntervalNormalizedPeriodicMode_apply,he]
  ring

set_option maxHeartbeats 9000000 in
theorem integral_unitIntervalPeriodicWave_mul (m n : ℕ) (a b : Bool) :
    (∫ t, unitIntervalPeriodicWave m a t * unitIntervalPeriodicWave n b t
      ∂unitIntervalUniformReal) = if (m,a) = (n,b) then 1/2 else 0 := by
  let j := (m:ℤ)-(n:ℤ)
  let k := (m:ℤ)+(n:ℤ)+2
  let C (l : ℤ) (t : ℝ) := Real.cos ((l:ℝ)*(2*Real.pi)*t)
  let S (l : ℤ) (t : ℝ) := Real.sin ((l:ℝ)*(2*Real.pi)*t)
  let ν := unitIntervalUniformReal
  have hC (l : ℤ) : Integrable (C l) ν := (Real.continuous_cos.comp
    (continuous_id.const_mul _)).continuousOn.integrableOn_compact isCompact_Icc
  have hS (l : ℤ) : Integrable (S l) ν := (Real.continuous_sin.comp
    (continuous_id.const_mul _)).continuousOn.integrableOn_compact isCompact_Icc
  have hj (t : ℝ) : (j:ℝ)*(2*Real.pi)*t =
      unitIntervalPeriodicFrequency m*t - unitIntervalPeriodicFrequency n*t := by
    dsimp [j,unitIntervalPeriodicFrequency]
    push_cast
    ring
  have hk (t : ℝ) : (k:ℝ)*(2*Real.pi)*t =
      unitIntervalPeriodicFrequency m*t + unitIntervalPeriodicFrequency n*t := by
    dsimp [k,unitIntervalPeriodicFrequency]
    push_cast
    ring
  have hCj : (∫ t, C j t ∂ν) = if m = n then 1 else 0 := by
    have he : j = 0 ↔ m = n := by dsimp [j]; omega
    simpa only [he] using integral_cos_int_mul_two_pi j
  have hCk : (∫ t, C k t ∂ν) = 0 := by
    have hne : k ≠ 0 := by dsimp [k]; omega
    simpa only [ite_eq_right hne] using integral_cos_int_mul_two_pi k
  have hSj : (∫ t, S j t ∂ν) = 0 := integral_sin_int_mul_two_pi j
  have hSk : (∫ t, S k t ∂ν) = 0 := integral_sin_int_mul_two_pi k
  cases a <;> cases b
  · have h (t : ℝ) : unitIntervalPeriodicWave m false t * unitIntervalPeriodicWave n false t =
        (1/2)*(C j t+C k t) := by
      simp only [unitIntervalPeriodicWave_false,C,hj,hk,Real.cos_sub,Real.cos_add]
      ring
    simp_rw [h]
    rw [integral_const_mul,integral_add (hC j) (hC k),hCj,hCk]
    by_cases he : m = n <;> simp [he]
  · have h (t : ℝ) : unitIntervalPeriodicWave m false t * unitIntervalPeriodicWave n true t =
        (1/2)*(S k t-S j t) := by
      simp only [unitIntervalPeriodicWave_false,unitIntervalPeriodicWave_true,S,hj,hk,
        Real.sin_sub,Real.sin_add]
      ring
    simp_rw [h]
    rw [integral_const_mul,integral_sub (hS k) (hS j),hSk,hSj]
    simp
  · have h (t : ℝ) : unitIntervalPeriodicWave m true t * unitIntervalPeriodicWave n false t =
        (1/2)*(S k t+S j t) := by
      simp only [unitIntervalPeriodicWave_false,unitIntervalPeriodicWave_true,S,hj,hk,
        Real.sin_sub,Real.sin_add]
      ring
    simp_rw [h]
    rw [integral_const_mul,integral_add (hS k) (hS j),hSk,hSj]
    simp
  · rw [unitIntervalPeriodicWave_true_eq_sineWave,unitIntervalPeriodicWave_true_eq_sineWave,
      integral_unitIntervalSineWave_mul]
    have he : 2*m+1 = 2*n+1 ↔ (m,true) = (n,true) := by simp
    simp only [he]

end NHBandPoisson
