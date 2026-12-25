module

public import NHBandPoisson.CrossoverPositiveQuarticArithmeticSound
public import NHBandPoisson.CrossoverPositiveQuarticDirectArithmetic

/-! The rank-one critical quartic evaluation is checked in Lean's
kernel, in rational coordinates for the quadratic algebra. -/

@[expose] public noncomputable section

open scoped QuadraticAlgebra BigOperators
namespace NHBandPoisson
local notation "R" => CrossoverCriticalRootAlgebra
private def rankOneQuarticBlock (i j : Fin 2) : R :=
  let v := algebraMap ℚ R (3/2)*ω
  let c := (ω-2)*v
  let u : Fin 4→Fin 1 := fun _ ↦ 0
  ((crossoverFiniteWalkList 2 2).map fun s ↦
    let w := crossoverPositiveWalkWord u (Fin.cons i (Fin.cons j s))
    algebraMap ℚ R (crossoverPositiveFastWordCoefficient (List.ofFn w))*
      crossoverPositiveQuarticWordArithmetic 1 v c w u).sum
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
private theorem rankOneQuartic_00 :
    rankOneQuarticBlock 0 0=⟨-13/32,3/16⟩ := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
private theorem rankOneQuartic_01 :
    rankOneQuarticBlock 0 1=⟨1/8,-1/16⟩ := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
private theorem rankOneQuartic_10 :
    rankOneQuarticBlock 1 0=⟨1/8,-1/16⟩ := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
private theorem rankOneQuartic_11 :
    rankOneQuarticBlock 1 1=⟨-13/32,3/16⟩ := by
  decide +kernel

private theorem rankOneQuartic_blocks :
    crossoverPositiveQuarticDirectCriticalRankArithmetic 1=∑ i : Fin 2,∑ j : Fin 2,rankOneQuarticBlock i j := by
  unfold crossoverPositiveQuarticDirectCriticalRankArithmetic
  dsimp only
  rw [sum_crossoverFiniteWalkList]
  rw [Finset.sum_eq_single (fun _ : Fin 4 ↦ (0:Fin 1))]
  · unfold crossoverPositiveQuarticDirectListArithmetic rankOneQuarticBlock
    simp only [sum_crossoverFiniteWalkList]
    rw [sum_finSucc_functions]
    apply Finset.sum_congr rfl
    intro i _
    rw [sum_finSucc_functions]
  · intro u _ h
    exact (h (Subsingleton.elim _ _)).elim
  · simp

theorem crossoverPositiveQuarticCriticalRankArithmetic_one :
    crossoverPositiveQuarticCriticalRankArithmetic 1=(⟨-9/16,1/4⟩ : R) := by
  rw [← crossoverPositiveQuarticDirectCriticalRankArithmetic_eq,rankOneQuartic_blocks]
  simp only [Fin.sum_univ_two,rankOneQuartic_00,rankOneQuartic_01,rankOneQuartic_10,rankOneQuartic_11]
  decide +kernel

theorem crossoverStationaryQuarticMean_critical_rank_one :
    crossoverStationaryQuarticMean 0 0= -9/16+Real.sqrt 3/4 := by
  rw [crossoverStationaryQuarticMean_critical_eq_rankArithmetic]
  change (crossoverCriticalRootEvaluation (crossoverPositiveQuarticCriticalRankArithmetic 1)).re=_
  rw [crossoverPositiveQuarticCriticalRankArithmetic_one,re_crossoverCriticalRootEvaluation_mk]
  push_cast
  ring

end NHBandPoisson
