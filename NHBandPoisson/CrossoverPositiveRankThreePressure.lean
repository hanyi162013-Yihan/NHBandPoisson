module

public import NHBandPoisson.CrossoverPositiveRankOnePressure
public import NHBandPoisson.CrossoverPositiveRankTwoPressure

/-! The rank-three pressure evaluation is grouped by the first two
vertices of the outer trace walk. Each block is checked in the kernel. -/

@[expose] public section

open scoped QuadraticAlgebra BigOperators

namespace NHBandPoisson

local notation "R" => CrossoverCriticalRootAlgebra

private def rankThreeQuarticBlock (i j : Fin 3) : R :=
  let v := algebraMap ℚ R (3/2)*ω
  let c := (ω-2)*v
  ((crossoverFiniteWalkList 3 2).map (fun u ↦
    crossoverPositiveQuarticDirectListArithmetic 3 v c (Fin.cons i (Fin.cons j u)))).sum

private def rankThreeCubicBlock (i j : Fin 3) : R :=
  let v := algebraMap ℚ R (3/2)*ω
  let paths := crossoverFiniteWalkList 3 3
  v^3*((crossoverFiniteWalkList 3 1).map (fun u ↦
    (paths.map (crossoverPositiveCubicWalkPairArithmetic (Fin.cons i (Fin.cons j u)))).sum)).sum

private theorem sum_rankThreeWalks_by_prefix {M : Type*} [AddCommMonoid M] (m : ℕ)
    (f : (Fin (m+2)→Fin 3)→M) :
    ((crossoverFiniteWalkList 3 (m+2)).map f).sum=
      ∑ i : Fin 3,∑ j : Fin 3,((crossoverFiniteWalkList 3 m).map (fun p ↦ f (Fin.cons i (Fin.cons j p)))).sum := by
  simp only [sum_crossoverFiniteWalkList]
  rw [sum_finSucc_functions]
  apply Finset.sum_congr rfl
  intro i _
  rw [sum_finSucc_functions]

private theorem crossoverPositiveQuarticDirectCriticalRankArithmetic_three_blocks :
    crossoverPositiveQuarticDirectCriticalRankArithmetic 3=∑ i : Fin 3,∑ j : Fin 3,rankThreeQuarticBlock i j := by
  unfold crossoverPositiveQuarticDirectCriticalRankArithmetic
  exact sum_rankThreeWalks_by_prefix 2 _

private theorem crossoverPositiveCubicCriticalRankArithmetic_three_blocks :
    crossoverPositiveCubicCriticalRankArithmetic 3=∑ i : Fin 3,∑ j : Fin 3,rankThreeCubicBlock i j := by
  unfold crossoverPositiveCubicCriticalRankArithmetic
  dsimp only
  rw [sum_rankThreeWalks_by_prefix 1,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  rfl

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
private theorem rankThreeQuartic_00 : rankThreeQuarticBlock 0 0 = ⟨-69/32, 85/96⟩ := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
private theorem rankThreeQuartic_01 : rankThreeQuarticBlock 0 1 = ⟨195/64, -305/192⟩ := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
private theorem rankThreeQuartic_02 : rankThreeQuarticBlock 0 2 = ⟨155/64, -59/64⟩ := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
private theorem rankThreeQuartic_10 : rankThreeQuarticBlock 1 0 = ⟨-491/64, 703/192⟩ := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
private theorem rankThreeQuartic_11 : rankThreeQuarticBlock 1 1 = ⟨-19/16, 19/32⟩ := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
private theorem rankThreeQuartic_12 : rankThreeQuarticBlock 1 2 = ⟨83/64, -73/192⟩ := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
private theorem rankThreeQuartic_20 : rankThreeQuarticBlock 2 0 = ⟨-515/64, 221/64⟩ := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
private theorem rankThreeQuartic_21 : rankThreeQuarticBlock 2 1 = ⟨-219/64, 359/192⟩ := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
private theorem rankThreeQuartic_22 : rankThreeQuarticBlock 2 2 = ⟨-7/32, 29/96⟩ := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
private theorem rankThreeCubic_00 : rankThreeCubicBlock 0 0 = ⟨-13/6, 19/16⟩ := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
private theorem rankThreeCubic_01 : rankThreeCubicBlock 0 1 = ⟨13/8, -39/32⟩ := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
private theorem rankThreeCubic_02 : rankThreeCubicBlock 0 2 = ⟨13/8, -39/32⟩ := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
private theorem rankThreeCubic_10 : rankThreeCubicBlock 1 0 = ⟨-5, 123/32⟩ := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
private theorem rankThreeCubic_11 : rankThreeCubicBlock 1 1 = ⟨-19/6, 17/8⟩ := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
private theorem rankThreeCubic_12 : rankThreeCubicBlock 1 2 = ⟨-2, 33/32⟩ := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
private theorem rankThreeCubic_20 : rankThreeCubicBlock 2 0 = ⟨-27/8, 111/32⟩ := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
private theorem rankThreeCubic_21 : rankThreeCubicBlock 2 1 = ⟨-27/8, 111/32⟩ := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
private theorem rankThreeCubic_22 : rankThreeCubicBlock 2 2 = ⟨-25/6, 49/16⟩ := by
  decide +kernel

theorem crossoverPositivePressureCriticalRankArithmetic_three :
    crossoverPositivePressureCriticalRankArithmetic 3=algebraMap ℚ R (95/16) := by
  unfold crossoverPositivePressureCriticalRankArithmetic
  rw [crossoverPositiveQuarticDirectCriticalRankArithmetic_three_blocks,
    crossoverPositiveCubicCriticalRankArithmetic_three_blocks]
  simp only [Fin.sum_univ_three, rankThreeQuartic_00, rankThreeQuartic_01, rankThreeQuartic_02,
    rankThreeQuartic_10, rankThreeQuartic_11, rankThreeQuartic_12,
    rankThreeQuartic_20, rankThreeQuartic_21, rankThreeQuartic_22,
    rankThreeCubic_00, rankThreeCubic_01, rankThreeCubic_02,
    rankThreeCubic_10, rankThreeCubic_11, rankThreeCubic_12,
    rankThreeCubic_20, rankThreeCubic_21, rankThreeCubic_22]
  decide +kernel

noncomputable section

theorem crossoverPositivePressure_critical_rank_three :
    crossoverPositivePressure 2 0=95/16 := by
  rw [crossoverPositivePressure_critical_eq_rankArithmetic]
  change crossoverCriticalRootRealEvaluation (crossoverPositivePressureCriticalRankArithmetic 3)=_
  rw [crossoverPositivePressureCriticalRankArithmetic_three,AlgHom.commutes]
  norm_num

theorem crossoverPositivePressure_critical (k : ℕ) :
    crossoverPositivePressure k 0=(11*((k+1:ℕ):ℝ)^3-4*((k+1:ℕ):ℝ))/48 :=
  crossoverPositivePressure_critical_eq_of_rankArithmetic
    crossoverPositivePressureCriticalRankArithmetic_one
    crossoverPositivePressureCriticalRankArithmetic_two
    crossoverPositivePressureCriticalRankArithmetic_three k

end

end NHBandPoisson
