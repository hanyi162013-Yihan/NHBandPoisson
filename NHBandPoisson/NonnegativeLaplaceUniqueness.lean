module

public import NHBandPoisson.CompactPowerMomentUniqueness
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-! Pushing a nonnegative law through the exponential turns its
Laplace values into power moments of a measure on the unit interval. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace NHBandPoisson

def expNegClippedToUnit (x : ℝ) : unitInterval :=
  ⟨min 1 (Real.exp (-x)),le_min zero_le_one (Real.exp_nonneg _),min_le_left _ _⟩

theorem continuous_expNegClippedToUnit : Continuous expNegClippedToUnit :=
  (continuous_const.min (Real.continuous_exp.comp continuous_neg)).subtype_mk _

theorem coe_expNegClippedToUnit {x : ℝ} (hx : 0 ≤ x) :
    (expNegClippedToUnit x : ℝ) = Real.exp (-x) :=
  min_eq_right (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hx))

theorem integral_pow_map_expNegClippedToUnit (R : Measure ℝ)
    (hR : ∀ᵐ x ∂R, 0 ≤ x) (n : ℕ) :
    (∫ y : unitInterval, (y:ℝ)^n ∂R.map expNegClippedToUnit) =
      ∫ x, Real.exp (-(n:ℝ)*x) ∂R := by
  have hM : Measurable (fun y : unitInterval ↦ (y:ℝ)^n) := measurable_subtype_coe.pow_const _
  rw [integral_map continuous_expNegClippedToUnit.measurable.aemeasurable hM.aestronglyMeasurable]
  apply integral_congr_ae
  filter_upwards [hR] with x hx
  rw [coe_expNegClippedToUnit hx,← Real.exp_nat_mul]
  congr 1
  ring

theorem measure_eq_of_nonnegative_laplace {P Q : Measure ℝ}
    [IsFiniteMeasure P] [IsFiniteMeasure Q]
    (hP : ∀ᵐ x ∂P, 0 ≤ x) (hQ : ∀ᵐ x ∂Q, 0 ≤ x)
    (h : ∀ u : ℝ, 0 ≤ u →
      (∫ x, Real.exp (-u*x) ∂P) = ∫ x, Real.exp (-u*x) ∂Q) :
    P = Q := by
  let T := expNegClippedToUnit
  have hT : Measurable T := continuous_expNegClippedToUnit.measurable
  have hMaps : P.map T = Q.map T := by
    apply measure_eq_of_interval_power_moments
    intro n
    change (∫ y : unitInterval, (y:ℝ)^n ∂P.map expNegClippedToUnit) =
      ∫ y : unitInterval, (y:ℝ)^n ∂Q.map expNegClippedToUnit
    rw [integral_pow_map_expNegClippedToUnit P hP n,integral_pow_map_expNegClippedToUnit Q hQ n]
    exact h n (Nat.cast_nonneg n)
  apply Measure.ext_of_Iic
  intro t
  by_cases ht : 0 ≤ t
  · have hEvent (R : Measure ℝ) (hR : ∀ᵐ x ∂R, 0 ≤ x) :
        R (Iic t) = (R.map T) (Ici (T t)) := by
      rw [Measure.map_apply hT measurableSet_Ici]
      apply measure_congr
      filter_upwards [hR] with x hx
      change (x ≤ t) = ((T t:ℝ) ≤ (T x:ℝ))
      rw [show (T t:ℝ) = Real.exp (-t) from coe_expNegClippedToUnit ht,
        show (T x:ℝ) = Real.exp (-x) from coe_expNegClippedToUnit hx,Real.exp_le_exp]
      exact propext (neg_le_neg_iff.symm)
    rw [hEvent P hP,hEvent Q hQ,hMaps]
  · have hZ (R : Measure ℝ) (hR : ∀ᵐ x ∂R, 0 ≤ x) : R (Iic t) = 0 := by
      apply measure_eq_zero_iff_ae_notMem.mpr
      filter_upwards [hR] with x hx
      exact not_le_of_gt ((lt_of_not_ge ht).trans_le hx)
    rw [hZ P hP,hZ Q hQ]

end NHBandPoisson
