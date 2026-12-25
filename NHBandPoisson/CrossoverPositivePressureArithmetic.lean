module

public import NHBandPoisson.CrossoverPositiveCubicArithmetic
public import NHBandPoisson.CrossoverPositiveQuarticDirectArithmetic
public import NHBandPoisson.CrossoverPositiveQuarticArithmeticSound
public import NHBandPoisson.CrossoverPositivePressureRankReduction

/-! Both terms of the critical positive pressure have certified
finite evaluations in a common quadratic rational algebra. -/

@[expose] public section

namespace NHBandPoisson

def crossoverPositivePressureCriticalRankArithmetic (k : ℕ) : CrossoverCriticalRootAlgebra :=
  -crossoverPositiveQuarticDirectCriticalRankArithmetic k+
    algebraMap ℚ CrossoverCriticalRootAlgebra (1/2)*crossoverPositiveCubicCriticalRankArithmetic k

theorem crossoverPositivePressure_critical_eq_rankArithmetic (k : ℕ) :
    crossoverPositivePressure k 0=
      crossoverCriticalRootRealEvaluation (crossoverPositivePressureCriticalRankArithmetic (k+1)) := by
  have h (x : CrossoverCriticalRootAlgebra) :
      (crossoverCriticalRootEvaluation x).re=crossoverCriticalRootRealEvaluation x := by
    obtain ⟨a,b⟩ := x
    rw [re_crossoverCriticalRootEvaluation_mk,crossoverCriticalRootRealEvaluation_mk]
  unfold crossoverPositivePressure crossoverPositivePressureCriticalRankArithmetic
  rw [crossoverStationaryQuarticMean_critical_eq_rankArithmetic,
    crossoverPositiveWickVariance_critical_eq_rankArithmetic,
    crossoverPositiveQuarticDirectCriticalRankArithmetic_eq,h,map_add,map_neg,map_mul,AlgHom.commutes]
  change _ = _ + ((1/2:ℚ):ℝ)*_
  push_cast
  ring

theorem crossoverPositivePressure_critical_eq_of_rankArithmetic
    (h₁ : crossoverPositivePressureCriticalRankArithmetic 1=algebraMap ℚ CrossoverCriticalRootAlgebra (7/48))
    (h₂ : crossoverPositivePressureCriticalRankArithmetic 2=algebraMap ℚ CrossoverCriticalRootAlgebra (5/3))
    (h₃ : crossoverPositivePressureCriticalRankArithmetic 3=algebraMap ℚ CrossoverCriticalRootAlgebra (95/16))
    (k : ℕ) : crossoverPositivePressure k 0=(11*((k+1:ℕ):ℝ)^3-4*((k+1:ℕ):ℝ))/48 := by
  apply crossoverPositivePressure_critical_eq_of_three_ranks
  · rw [crossoverPositivePressure_critical_eq_rankArithmetic,h₁,AlgHom.commutes]
    norm_num
  · rw [crossoverPositivePressure_critical_eq_rankArithmetic,h₂,AlgHom.commutes]
    norm_num
  · rw [crossoverPositivePressure_critical_eq_rankArithmetic,h₃,AlgHom.commutes]
    norm_num

end NHBandPoisson
