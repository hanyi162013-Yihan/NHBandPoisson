module

public import NHBandPoisson.CrossoverScalarEdgeQuadraticLag

/-! Exact scalar trace-square contractions for the positive and angular
first derivatives of the flat edge matrix. -/

@[expose] public section

open scoped QuadraticAlgebra

namespace NHBandPoisson

local notation "R" => CrossoverCriticalRootAlgebra
local notation "Entry" => ℤ × ℤ × ℚ

def crossoverScalarPositiveEdgeLinearEntries : List Entry :=
  [(-1,-1,1/3),(-1,0,2/3),(0,-1,2/3),(0,0,2),(0,1,-1/6),(1,0,-1/6),(1,1,-1/3)]

def crossoverScalarAngularEdgeLinearEntries : List Entry := [(0,0,2),(0,1,1)]

private def crossoverScalarEdgeLagArithmetic (u v : ℤ) : R :=
  let r : R := ω-2
  r^crossoverScalarEdgeLagDegree u v (-1) +
    r^crossoverScalarEdgeLagDegree u v 0 +
    r^crossoverScalarEdgeLagDegree u v 1 +
    (r^crossoverScalarEdgeLagDegree u v (-2) +
      r^crossoverScalarEdgeLagDegree u v 2)*⟨1/2,5/18⟩

private theorem inv_scalarEdgeCubicGeometric :
    (1-(Real.sqrt 3-2)^3)⁻¹ = 1/2+5*Real.sqrt 3/18 := by
  let s := Real.sqrt 3
  have hs : s^2 = 3 := Real.sq_sqrt (by norm_num)
  have hc : s^3 = 3*s := by rw [pow_succ,hs]
  have hr : (s-2)^3 = 15*s-26 := by linear_combination hc-6*hs
  change (1-(s-2)^3)⁻¹ = _
  rw [hr]
  have h : (1-(15*s-26))*(1/2+5*s/18)=1 := by
    linear_combination (-25/6)*hs
  exact inv_eq_of_mul_eq_one_right h

private theorem crossoverScalarEdgeLagArithmetic_real (u v : ℤ) :
    crossoverCriticalRootRealEvaluation (crossoverScalarEdgeLagArithmetic u v) =
      crossoverScalarEdgeLagFactor (Real.sqrt 3-2) u v := by
  unfold crossoverScalarEdgeLagArithmetic crossoverScalarEdgeLagFactor
  dsimp only
  simp only [map_add,map_mul,map_pow,map_sub,map_ofNat,crossoverCriticalRootRealEvaluation_omega,
    crossoverCriticalRootRealEvaluation_mk,div_eq_mul_inv,inv_scalarEdgeCubicGeometric]
  norm_num <;> ring <;> simp

private def crossoverScalarEdgeTraceSquareRowArithmetic (entries : List Entry) (x : Entry) : R :=
  (⟨0,1/8⟩:R) * (entries.map (fun y ↦ algebraMap ℚ R (x.2.2*y.2.2) *
    crossoverScalarEdgeLagArithmetic (x.2.1-y.1) (x.1-y.2.1))).sum

noncomputable def crossoverScalarEdgeTraceSquare (entries : List Entry) : ℝ :=
  (entries.map (fun x ↦ (Real.sqrt 3/8) *
    (entries.map (fun y ↦ ((x.2.2*y.2.2:ℚ):ℝ) *
      crossoverScalarEdgeLagFactor (Real.sqrt 3-2) (x.2.1-y.1) (x.1-y.2.1))).sum)).sum

private theorem crossoverScalarEdgeTraceSquare_real (entries : List Entry) :
    crossoverCriticalRootRealEvaluation
      (entries.map (crossoverScalarEdgeTraceSquareRowArithmetic entries)).sum =
      crossoverScalarEdgeTraceSquare entries := by
  unfold crossoverScalarEdgeTraceSquare
  rw [map_list_sum, List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro x _
  unfold Function.comp crossoverScalarEdgeTraceSquareRowArithmetic
  rw [map_mul,crossoverCriticalRootRealEvaluation_mk,map_list_sum,List.map_map]
  have hScalar : ((0:ℚ):ℝ) + ((1/8:ℚ):ℝ)*Real.sqrt 3 = Real.sqrt 3/8 := by push_cast; ring
  rw [hScalar]
  apply congrArg ((Real.sqrt 3/8) * ·)
  apply congrArg List.sum
  apply List.map_congr_left
  intro y _
  rw [Function.comp_apply,map_mul,AlgHom.commutes,crossoverScalarEdgeLagArithmetic_real]
  rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem crossoverScalarPositiveEdgeTraceSquare_arithmetic :
    (crossoverScalarPositiveEdgeLinearEntries.map
      (crossoverScalarEdgeTraceSquareRowArithmetic crossoverScalarPositiveEdgeLinearEntries)).sum =
      (⟨-19/8,15/8⟩:R) := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem crossoverScalarAngularEdgeTraceSquare_arithmetic :
    (crossoverScalarAngularEdgeLinearEntries.map
      (crossoverScalarEdgeTraceSquareRowArithmetic crossoverScalarAngularEdgeLinearEntries)).sum =
      (⟨-5/8,3/4⟩:R) := by decide +kernel

theorem crossoverScalarPositiveEdgeTraceSquare_eq :
    crossoverScalarEdgeTraceSquare crossoverScalarPositiveEdgeLinearEntries = -19/8+15*Real.sqrt 3/8 := by
  rw [← crossoverScalarEdgeTraceSquare_real,crossoverScalarPositiveEdgeTraceSquare_arithmetic,
    crossoverCriticalRootRealEvaluation_mk]
  push_cast
  ring

theorem crossoverScalarAngularEdgeTraceSquare_eq :
    crossoverScalarEdgeTraceSquare crossoverScalarAngularEdgeLinearEntries = -5/8+3*Real.sqrt 3/4 := by
  rw [← crossoverScalarEdgeTraceSquare_real,crossoverScalarAngularEdgeTraceSquare_arithmetic,
    crossoverCriticalRootRealEvaluation_mk]
  push_cast
  ring

end NHBandPoisson
