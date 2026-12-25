module

public import NHBandPoisson.CrossoverPositivePressureArithmetic

/-! The rank-two critical pressure identity, checked in blocks indexed
by the first two vertices of the trace walk. -/

@[expose] public section

open scoped QuadraticAlgebra BigOperators

namespace NHBandPoisson

local notation "R" => CrossoverCriticalRootAlgebra

private def rankTwoQuarticBlock (i j : Fin 2) : R :=
  let v := algebraMap ℚ R (3/2)*ω
  let c := (ω-2)*v
  ((crossoverFiniteWalkList 2 2).map (fun u ↦
    crossoverPositiveQuarticDirectListArithmetic 2 v c (Fin.cons i (Fin.cons j u)))).sum

private def rankTwoCubicBlock (i j : Fin 2) : R :=
  let v := algebraMap ℚ R (3/2)*ω
  let paths := crossoverFiniteWalkList 2 3
  v^3*((crossoverFiniteWalkList 2 1).map (fun u ↦
    (paths.map (crossoverPositiveCubicWalkPairArithmetic (Fin.cons i (Fin.cons j u)))).sum)).sum

private theorem sum_rankTwoWalks_by_prefix {M : Type*} [AddCommMonoid M] (m : ℕ)
    (f : (Fin (m+2) → Fin 2) → M) :
    ((crossoverFiniteWalkList 2 (m+2)).map f).sum =
      ∑ i : Fin 2, ∑ j : Fin 2,
        ((crossoverFiniteWalkList 2 m).map (fun p ↦ f (Fin.cons i (Fin.cons j p)))).sum := by
  simp only [sum_crossoverFiniteWalkList]
  rw [sum_finSucc_functions]
  apply Finset.sum_congr rfl
  intro i _
  rw [sum_finSucc_functions]

private theorem crossoverPositiveQuarticDirectCriticalRankArithmetic_two_blocks :
    crossoverPositiveQuarticDirectCriticalRankArithmetic 2 = ∑ i : Fin 2, ∑ j : Fin 2, rankTwoQuarticBlock i j := by
  unfold crossoverPositiveQuarticDirectCriticalRankArithmetic
  exact sum_rankTwoWalks_by_prefix 2 _

private theorem crossoverPositiveCubicCriticalRankArithmetic_two_blocks :
    crossoverPositiveCubicCriticalRankArithmetic 2 = ∑ i : Fin 2, ∑ j : Fin 2, rankTwoCubicBlock i j := by
  unfold crossoverPositiveCubicCriticalRankArithmetic
  dsimp only
  rw [sum_rankTwoWalks_by_prefix 1,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  rfl

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
private theorem rankTwoQuartic_00 : rankTwoQuarticBlock 0 0 = ⟨-87/64,109/192⟩ := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
private theorem rankTwoQuartic_01 : rankTwoQuarticBlock 0 1 = ⟨91/64,-113/192⟩ := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
private theorem rankTwoQuartic_10 : rankTwoQuarticBlock 1 0 = ⟨-291/64,407/192⟩ := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
private theorem rankTwoQuartic_11 : rankTwoQuarticBlock 1 1 = ⟨-25/64,53/192⟩ := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
private theorem rankTwoCubic_00 : rankTwoCubicBlock 0 0 = ⟨-3/2,27/32⟩ := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
private theorem rankTwoCubic_01 : rankTwoCubicBlock 0 1 = ⟨7/24,-11/32⟩ := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
private theorem rankTwoCubic_10 : rankTwoCubicBlock 1 0 = ⟨-65/24,79/32⟩ := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
private theorem rankTwoCubic_11 : rankTwoCubicBlock 1 1 = ⟨-5/2,57/32⟩ := by
  decide +kernel

theorem crossoverPositivePressureCriticalRankArithmetic_two :
    crossoverPositivePressureCriticalRankArithmetic 2 = algebraMap ℚ R (5/3) := by
  unfold crossoverPositivePressureCriticalRankArithmetic
  rw [crossoverPositiveQuarticDirectCriticalRankArithmetic_two_blocks,
    crossoverPositiveCubicCriticalRankArithmetic_two_blocks]
  simp only [Fin.sum_univ_two,rankTwoQuartic_00,rankTwoQuartic_01,rankTwoQuartic_10,rankTwoQuartic_11,
    rankTwoCubic_00,rankTwoCubic_01,rankTwoCubic_10,rankTwoCubic_11]
  decide +kernel

theorem crossoverPositivePressure_critical_rank_two :
    crossoverPositivePressure 1 0=5/3 := by
  rw [crossoverPositivePressure_critical_eq_rankArithmetic]
  change crossoverCriticalRootRealEvaluation (crossoverPositivePressureCriticalRankArithmetic 2)=_
  rw [crossoverPositivePressureCriticalRankArithmetic_two,AlgHom.commutes]
  norm_num

end NHBandPoisson
