module

public import Mathlib.Probability.Distributions.Poisson.Basic

/-! For a Poisson count of rate r, the probability of at least k
points is at most r to the k-th power. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace NHBandPoisson

theorem poissonMeasure_singleton_add_le (r : ℝ≥0) (n k : ℕ) :
    poissonMeasure r {n+k}≤(r:ℝ≥0∞)^k*poissonMeasure r {n} := by
  rw [poissonMeasure_singleton,poissonMeasure_singleton,
    ← ENNReal.coe_pow,← ENNReal.ofReal_coe_nnreal,← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  push_cast
  rw [pow_add]
  calc
    _≤Real.exp (-(r:ℝ))*((r:ℝ)^n*(r:ℝ)^k)/(n.factorial:ℝ) := by
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      exact_mod_cast Nat.factorial_le (Nat.le_add_right n k)
    _=_ := by ring

theorem poissonMeasure_atLeast_le_pow (r : ℝ≥0) (k : ℕ) :
    poissonMeasure r {n | k≤n}≤(r:ℝ≥0∞)^k := by
  have hEq : {n : ℕ | k≤n}=⋃ n : ℕ,{n+k} := by
    ext j
    simp only [mem_ofPred_eq,mem_iUnion,mem_singleton_iff]
    constructor
    · intro h
      exact ⟨j-k,by omega⟩
    · rintro ⟨n,rfl⟩
      omega
  have hFull : (∑' n : ℕ,poissonMeasure r {n})=1 := by
    rw [← measure_iUnion (fun _ _ hn ↦ disjoint_singleton.mpr hn)
      (fun n : ℕ ↦ measurableSet_singleton n)]
    rw [show (⋃ n : ℕ,{n})=univ by ext n; simp,measure_univ]
  calc
    _≤∑' n : ℕ,poissonMeasure r {n+k} := by rw [hEq]; exact measure_iUnion_le _
    _≤∑' n : ℕ,(r:ℝ≥0∞)^k*poissonMeasure r {n} :=
      ENNReal.tsum_le_tsum (fun n ↦ poissonMeasure_singleton_add_le r n k)
    _=_ := by rw [ENNReal.tsum_mul_left,hFull,mul_one]

theorem poissonMeasure_real_atLeast_le_pow (r : ℝ≥0) (k : ℕ) :
    (poissonMeasure r).real {n | k≤n}≤(r:ℝ)^k := by
  have h := ENNReal.toReal_mono (by simp : (r:ℝ≥0∞)^k≠∞) (poissonMeasure_atLeast_le_pow r k)
  simpa only [measureReal_def,ENNReal.toReal_pow,ENNReal.coe_toReal] using h

end NHBandPoisson
