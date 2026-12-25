module

public import NHBandPoisson.CrossoverScalarEdgeTraceLog

/-! The antisymmetric two-entry stencil from triangular coordinates
has an explicit stationary trace-square contraction. -/

@[expose] public noncomputable section

namespace NHBandPoisson

/-- The skew part of nine times the positive first edge variation. -/
def crossoverCenterPositiveSkewEntries : List (ℤ×ℤ×ℚ) := [(0,1,1/2),(1,0,-1/2)]

private theorem crossoverScalarEdgeLagFactor_one_neg_one_sub_zero_zero (r : ℝ) :
    crossoverScalarEdgeLagFactor r 1 (-1)-crossoverScalarEdgeLagFactor r 0 0=r^2-1 := by
  norm_num [crossoverScalarEdgeLagFactor,crossoverScalarEdgeLagDegree]

private theorem crossoverScalarEdgeLagFactor_neg_one_one_eq (r : ℝ) :
    crossoverScalarEdgeLagFactor r (-1) 1=crossoverScalarEdgeLagFactor r 1 (-1) := by
  norm_num [crossoverScalarEdgeLagFactor,crossoverScalarEdgeLagDegree]

set_option maxHeartbeats 6000000 in
theorem crossoverScalarEdgeTraceSquare_centerPositiveSkew :
    crossoverScalarEdgeTraceSquare crossoverCenterPositiveSkewEntries =
      (3*Real.sqrt 3/2)^2*(Real.sqrt 3-2)/18 := by
  let s := Real.sqrt 3
  let r := s-2
  let v := 3*s/2
  have hs : s^2=3 := Real.sq_sqrt (by norm_num)
  have hA : crossoverScalarEdgeTraceSquare crossoverCenterPositiveSkewEntries =
      (s/8)*(crossoverScalarEdgeLagFactor r 1 (-1)-crossoverScalarEdgeLagFactor r 0 0)/2 := by
    unfold crossoverScalarEdgeTraceSquare crossoverCenterPositiveSkewEntries
    norm_num [List.map,List.sum]
    rw [crossoverScalarEdgeLagFactor_neg_one_one_eq]
    unfold s r
    ring
  rw [hA,crossoverScalarEdgeLagFactor_one_neg_one_sub_zero_zero]
  change (s/8)*(r^2-1)/2=v^2*r/18
  have hc : s^3=3*s := by rw [pow_succ,hs,mul_comm]
  unfold v r
  nlinarith only [hs,hc]

end NHBandPoisson
