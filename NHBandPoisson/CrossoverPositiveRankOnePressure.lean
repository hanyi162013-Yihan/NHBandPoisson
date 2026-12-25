module

public import NHBandPoisson.CrossoverPositivePressureArithmetic

/-! The first of the three critical pressure values is checked in
the rational quadratic algebra. -/

@[expose] public noncomputable section

namespace NHBandPoisson

set_option maxRecDepth 32768 in
set_option maxHeartbeats 30000000 in
theorem crossoverPositivePressureCriticalRankArithmetic_one :
    crossoverPositivePressureCriticalRankArithmetic 1=
      algebraMap ℚ CrossoverCriticalRootAlgebra (7/48) := by
  decide +kernel

theorem crossoverPositivePressure_critical_rank_one :
    crossoverPositivePressure 0 0=7/48 := by
  rw [crossoverPositivePressure_critical_eq_rankArithmetic]
  change crossoverCriticalRootRealEvaluation (crossoverPositivePressureCriticalRankArithmetic 1)=_
  rw [crossoverPositivePressureCriticalRankArithmetic_one,AlgHom.commutes]
  norm_num

end NHBandPoisson
