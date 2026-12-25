module

public import NHBandPoisson.CrossoverActualShearConditionedLimit
public import NHBandPoisson.CrossoverCyclicShearRowCovariance
public import NHBandPoisson.GinibreFrameShiftMomentDisintegration

/-! The return-density factor in the path limit is exactly the
finite conditional Schur row factor on the actual frozen weights. -/

@[expose] public noncomputable section

open Matrix MeasureTheory ProbabilityTheory
open scoped ComplexOrder Matrix.Norms.Elementwise

namespace NHBandPoisson

set_option maxHeartbeats 5300000 in
theorem ginibreActualFrozenShear_returnRatio_eq_path
    {k l : ℕ} (f : GinibreTangentFrozenComponent k→RingIncrements (l+1))
    {q δ W : ℝ} (hq : 0≤q) (hδ : 0<δ) (hδ' : δ≤1) (hBulk : q≤1-δ) (hW : 0<W) :
    let K := ginibreCyclicComplexRowCovariance l q W
    let C := crossoverMatrixRowEndpointCrossMoment
      (crossoverCyclicComplexShearFiberLaw k l q W (fun u ↦ crossoverPositiveShearPathWeight k
        (crossoverPositiveShearFrozenPaths k l f,u))) 1
    ginibreRowConstraintDensityRatio K (ginibreTangentFrozenClosingWeight f)=
      crossoverGaussianReturnDensityRatio (crossoverCyclicShearReferenceCovariance k l q W) C := by
  intro K C
  let E := ginibreTangentFrozenClosingWeight f
  have hK : K.PosDef := (ginibreCyclicComplexRowCovariance_bounds hq hδ hBulk hW l).1
  have hE : IsUnit (∑ i,E i) := (Matrix.isUnit_iff_isUnit_det _).mpr
    (isUnit_det_sum_ginibreTangentFrozenClosingWeight f)
  have h := ginibreRowConstraintDensityRatio_eq_crossoverPathReturnDensity hK E hE
  dsimp only at h
  rw [show crossoverMatrixRowEndpointCrossMoment (crossoverShearRowFreePathLaw K
    (fun _ ↦ (1:Matrix (Fin k) (Fin k) ℂ))) 1=_
    from crossoverShearRowFreePathLaw_additive_endpoint k l hq hδ hδ' hBulk hW] at h
  have hFree : crossoverShearRowFreePathLaw K E =
      crossoverCyclicComplexShearFiberLaw k l q W (fun u ↦ crossoverPositiveShearPathWeight k
        (crossoverPositiveShearFrozenPaths k l f,u)) := by
    have hp := crossoverShearRowFreePathLaw_eq_cyclicBlock hq hδ hBulk hW E
    dsimp only at hp
    rw [hp]
    unfold crossoverCyclicComplexShearFiberLaw
    have hGrid (i : Fin (l+1)) : crossoverPositiveShearPathWeight k
        (crossoverPositiveShearFrozenPaths k l f,crossoverGridEndpoint l i.castSucc)=E i :=
      crossoverPositiveShearFrozenPaths_at_grid f i
    simp_rw [hGrid]
    rfl
  rw [hFree] at h
  exact h

end NHBandPoisson
