module

public import NHBandPoisson.CrossoverClosedDriverLogPath
public import NHBandPoisson.CrossoverQuadraticProposalLimit

/-! The finite rank extension of the closed state and the accumulated
return weight uses the same current Gaussian row as the free driver. -/

@[expose] public noncomputable section

open MeasureTheory Matrix ProbabilityTheory
open scoped ENNReal ComplexOrder Kronecker Matrix.Norms.Elementwise

namespace NHBandPoisson

set_option maxHeartbeats 9000000 in
theorem crossoverClosedDriverStateAndReturn_succ
    (k n : ℕ) {q δ W : ℝ} (hq : 0 ≤ q) (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (hBulk : q ≤ 1 - δ) (hW : 0 < W) (p : CrossoverHierarchicalFrameDrivers n (k+1)) :
    let K := ginibreCyclicComplexRowCovariance n q W
    let b := ((addRingMeanEquiv n).symm p.2.1).1
    let y := crossoverClosedDriverStatePath K p.1
    let z := euclideanCoordinateReadout (ginibreFrameFullConditionedRowSiteIndex n k) p.2.2
    let u := (y,ringIncrementPathReadout (n+1) (1/2) b)
    let R := crossoverQuadraticStateRankMap k n q W (u,z)
    (crossoverClosedDriverStatePath K p,crossoverDriverReturnWeight n (k+1) q W p) =
      (R.1,crossoverDriverReturnWeight n k q W p.1 * R.2) := by
  intro K b y z u R
  let hK := (ginibreCyclicComplexRowCovariance_bounds hq hδ hBulk hW n).1
  let v := (ginibreFrameQuadraticReadoutEquiv k n).symm (crossoverClosedDriverFrame K p.1)
  let x := crossoverClosedDriverFrame K p.1
  let a := ringFreeIncrements b
  let w := ginibreFrameCoupledFreeRow K ((a,x),p.2.2)
  let E := ginibreFrameClosingRowWeight a x
  have hx : ginibreFrameQuadraticReadoutEquiv k n v = x := (ginibreFrameQuadraticReadoutEquiv k n).apply_symm_apply _
  have hR : crossoverQuadraticFrameRankMap k n q W v b z = R :=
    crossoverQuadraticFrameRankMap_eq_stateRankMap k n hq hδ hδ' hBulk hW v b z
  have hB : crossoverClosedDriverFrame K p = ginibreFrameRankAssemble x a w := rfl
  have hS := crossoverQuadraticClosedArrayState_eq_row k n v b w
  dsimp only at hS
  rw [hx] at hS
  have hP := crossoverFrameCoupledShearPath_eq_terminalProjection K hK a x p.2.2
  dsimp only at hP
  change crossoverGaussianBlockPrefixPath (fun i ↦ gaussianComplexMatrixRealification (E i)ᴴ)
    (ginibreFrameFullConditionedRowSiteReadout a x w) = _ at hP
  have hF : crossoverClosedDriverStatePath K p = (crossoverQuadraticFrameRankMap k n q W v b z).1 := by
    change crossoverClosedTangentStatePath (k+1) n ((ginibreFrameQuadraticReadoutEquiv (k+1) n).symm
      (crossoverClosedDriverFrame K p)) = _
    rw [hB, hS, hP]
    unfold crossoverQuadraticFrameRankMap
    dsimp only
    rw [hx]
  have hRatio : R.2 = ginibreRowConstraintDensityRatio K E := by
    rw [← hR]
    unfold crossoverQuadraticFrameRankMap
    dsimp only
    rw [hx]
  have hPos : 0 ≤ R.2 := by
    change 0 ≤ Real.sqrt _
    exact Real.sqrt_nonneg _
  apply Prod.ext
  · rw [hF, hR]
  · change (ginibreFrameHierarchicalDensity n q W (k+1) (crossoverClosedDriverFrame K p)).toReal =
      (ginibreFrameHierarchicalDensity n q W k x).toReal * R.2
    rw [hB, ginibreFrameHierarchicalDensity_assemble, ENNReal.toReal_mul, ← hRatio, ENNReal.toReal_ofReal hPos]

theorem measurePreserving_crossoverRecursiveShearReindex
    (k n : ℕ) {q δ W : ℝ} (hq : 0 ≤ q) (hδ : 0 < δ) (hBulk : q ≤ 1 - δ) (hW : 0 < W) :
    let K := ginibreCyclicComplexRowCovariance n q W
    MeasurePreserving (euclideanCoordinateReadout (ginibreFrameFullConditionedRowSiteIndex n k))
      (gaussianProperComplex (ginibreFrameReindexedRowCovariance (k := k) K))
      (crossoverQuadraticDriverLaw k n q W : Measure _) := by
  intro K
  let I := Fin k
  let J := Fin (n+1)
  let r := ginibreFrameGaussianRowIndex n k
  let g := Equiv.prodCongr r (Equiv.refl (Fin 2))
  let e := (Equiv.prodAssoc J I (Fin 2)).symm
  let f := ginibreFrameFullConditionedRowSiteIndex n k
  let S := K ⊗ₖ (1 : Matrix I I ℂ)
  let B := gaussianProperComplexRealCovariance S
  have hK := (ginibreCyclicComplexRowCovariance_bounds hq hδ hBulk hW n).1
  have hB : B.PosSemidef := posSemidef_gaussianProperComplexRealCovariance
    (hK.kronecker Matrix.PosDef.one).posSemidef
  have h := map_crossoverCyclicProperComplexDriver k n hq hδ hBulk hW
  change (multivariateGaussian 0 B).map (euclideanCoordinateReadout e) =
    (crossoverQuadraticDriverLaw k n q W : Measure _) at h
  refine ⟨(euclideanCoordinateReadout f).continuous.measurable, ?_⟩
  rw [← h]
  change (multivariateGaussian 0 (B.submatrix g g)).map (euclideanCoordinateReadout f) =
    (multivariateGaussian 0 B).map (euclideanCoordinateReadout e)
  rw [(measurePreserving_euclideanCoordinateReadout_multivariateGaussian f 0 (hB.submatrix g)).map_eq,
    (measurePreserving_euclideanCoordinateReadout_multivariateGaussian e 0 hB).map_eq]
  congr 1
  ext i j
  change B (g (f i)) (g (f j)) = B (e i) (e j)
  have hF (i : J × (I×Fin 2)) : g (f i) = e i := by
    rcases i with ⟨i,b,c⟩
    change (r (r.symm (i,b)),c) = ((i,b),c)
    rw [Equiv.apply_symm_apply]
  rw [hF,hF]

end NHBandPoisson
