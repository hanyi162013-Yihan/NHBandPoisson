module

public import NHBandPoisson.CrossoverQuadraticFramePathRankStep
public import NHBandPoisson.CrossoverQuadraticStateJointLimit
public import NHBandPoisson.CrossoverActualShearReturnRatio

/-! The finite quadratic rank extension is obtained from the same
state-dependent Gaussian driver and return factor as the path limit. -/

@[expose] public noncomputable section

open Filter Matrix MeasureTheory ProbabilityTheory
open scoped Topology Matrix.Norms.Elementwise

namespace NHBandPoisson

local notation "I[" k "]" => Fin k×Fin 2
local notation "U[" k "," l "]" => GinibreHermitianComponent k→RingIncrements (l+1)
local notation "X[" k "]" => C(unitInterval,Fin k→ℝ)×C(unitInterval,Fin k→Fin k→ℂ)
local notation "B" => C(unitInterval,ℝ)
local notation "Z[" k "]" => X[k]×B
local notation "V[" k "]" => C(unitInterval,EuclideanSpace ℝ I[k])
local notation "R[" k "]" => Matrix I[k] I[k] ℝ
local notation "D[" k "," l "]" => EuclideanSpace ℝ (Fin (l+1)×I[k])

def crossoverQuadraticStateRankMap (k l : ℕ) (q W : ℝ) (p : Z[k]×D[k,l]) : X[k+1]×ℝ :=
  let w := crossoverTriangularShearWeight k
  let C := crossoverMatrixRowEndpointCrossMoment (crossoverCyclicComplexShearFiberLaw k l q W (fun s ↦ w (p.1,s)))
  let A := crossoverCyclicShearReferenceCovariance k l q W
  let T := crossoverGaussianBlockPrefixPath
    (fun i ↦ gaussianComplexMatrixRealification (w (p.1,crossoverGridEndpoint l i.castSucc))ᴴ)
  let G := crossoverMatrixTerminalRegressionPath (crossoverMatrixTerminalCoefficient C)
  crossoverQuadraticStateWithReturnGrid k l (p.1,(G (T p.2),crossoverGaussianReturnDensityRatio A (C 1)))

set_option maxHeartbeats 8200000 in
theorem crossoverQuadraticFrameRankMap_eq_stateRankMap
    (k l : ℕ) {q δ W : ℝ} (hq : 0≤q) (hδ : 0<δ) (hδ' : δ≤1) (hBulk : q≤1-δ) (hW : 0<W)
    (u : U[k,l]) (b : RingIncrements (l+1)) (z : D[k,l]) :
    let p := (crossoverClosedTangentStatePath k l u,ringIncrementPathReadout (l+1) (1/2) b)
    crossoverQuadraticFrameRankMap k l q W u b z=crossoverQuadraticStateRankMap k l q W (p,z) := by
  intro p
  let e := ginibreTangentRowSplit k l
  let f := crossoverFrozenOfLeadingAndDiagonal k l (u,b)
  let y := e.symm (f,0)
  let E := ginibreFrameClosingRowWeight (ringFreeIncrements b) (ginibreFrameQuadraticReadoutEquiv k l u)
  let w := crossoverTriangularShearWeight k
  let K := ginibreCyclicComplexRowCovariance l q W
  have hF : (ginibreTangentRowSplit k l y).1=f := congrArg Prod.fst (e.apply_symm_apply _)
  have hU : ginibreTangentFrozenLeadingComponents f=u := ginibreTangentFrozenLeadingComponents_of_leading_and_diagonal k l (u,b)
  have hB : f (.inl (Fin.last k))=b := crossoverFrozenOfLeadingAndDiagonal_last k l (u,b)
  have hDiag : crossoverClosedTangentLastLogPath k l y=p.2 := by
    unfold crossoverClosedTangentLastLogPath
    rw [hF,hB]
  have hE : ginibreTangentFrozenClosingWeight f=E := by
    change ginibreFrameClosingRowWeight (ringFreeIncrements (f (.inl (Fin.last k))))
      (ginibreFrameQuadraticReadoutEquiv k l (ginibreTangentFrozenLeadingComponents f))=E
    rw [hB,hU]
  have hGrid (i : Fin (l+1)) : w (p,crossoverGridEndpoint l i.castSucc)=E i := by
    have h := crossoverTriangularShearWeight_frozen_at_grid k l y i
    dsimp only at h
    rwa [hF,hU,hDiag,hE] at h
  have hC : crossoverShearRowFreePathLaw K E=crossoverCyclicComplexShearFiberLaw k l q W (fun s ↦ w (p,s)) := by
    have h := crossoverShearRowFreePathLaw_eq_cyclicBlock (k:=k) (l:=l) hq hδ hBulk hW E
    dsimp only at h
    rw [h]
    unfold crossoverCyclicComplexShearFiberLaw
    simp only [hGrid]
    rfl
  have hRet := ginibreActualFrozenShear_returnRatio_eq_path f hq hδ hδ' hBulk hW
  dsimp only at hRet
  rw [hE] at hRet
  have hC' : crossoverCyclicComplexShearFiberLaw k l q W
      (fun s ↦ crossoverPositiveShearPathWeight k (crossoverPositiveShearFrozenPaths k l f,s))=
        crossoverCyclicComplexShearFiberLaw k l q W (fun s ↦ w (p,s)) := by
    unfold crossoverCyclicComplexShearFiberLaw
    simp only [crossoverPositiveShearFrozenPaths_at_grid,hE,hGrid]
  rw [hC'] at hRet
  unfold crossoverQuadraticFrameRankMap crossoverQuadraticStateRankMap crossoverQuadraticStateWithReturnGrid
    crossoverQuadraticStateWithReturn
  dsimp only
  simp only [hGrid,w,← hC,E,K]
  congr 1
  rwa [hC]

end NHBandPoisson
