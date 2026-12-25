module

public import NHBandPoisson.CrossoverFreeDriverPathSplit
public import NHBandPoisson.CrossoverQuadraticProposalLimit

/-! The pointwise rank readout uses an independent fresh Gaussian row
under the unweighted recursive driver marginal. -/

@[expose] public noncomputable section

open Matrix MeasureTheory Set ProbabilityTheory
open scoped ComplexOrder

namespace NHBandPoisson

local notation "B" => C(unitInterval,ℝ)
local notation "X[" k "]" => C(unitInterval,Fin k → ℝ) × C(unitInterval,Fin k → Fin k → ℂ)
local notation "Z[" k "]" => X[k] × B
local notation "D[" k "," n "]" => EuclideanSpace ℝ (Fin (n+1) × (Fin k × Fin 2))
local notation "Y[" k "," n "]" => CrossoverHierarchicalFrameDrivers n k

def crossoverDriverClosedStateWithReturn (n k : ℕ) (q W : ℝ) (p : Y[k,n]) : X[k] × ℝ :=
  (crossoverClosedDriverStatePath (ginibreCyclicComplexRowCovariance n q W) p,
    crossoverDriverReturnWeight n k q W p)

theorem measurable_crossoverDriverClosedStateWithReturn (n k : ℕ) (q W : ℝ) :
    Measurable (crossoverDriverClosedStateWithReturn n k q W) :=
  (measurable_crossoverClosedDriverStatePath _).prodMk (measurable_crossoverDriverReturnWeight n k q W)

def crossoverFrozenDriverRankInput (k n : ℕ) (q W : ℝ) (p : Y[k+1,n]) :
    (Z[k] × ℝ) × D[k,n] :=
  let y := crossoverDriverClosedStateWithReturn n k q W p.1
  let d := ringIncrementPathReadout (n+1) (1/2) ((addRingMeanEquiv n).symm p.2.1).1
  let z := euclideanCoordinateReadout (ginibreFrameFullConditionedRowSiteIndex n k) p.2.2
  (((y.1,d),y.2),z)

private theorem continuous_crossoverFrozenDriverDiagonal (n : ℕ) :
    Continuous (fun v : EuclideanSpace ℝ (Fin (n+1)) ↦
      ringIncrementPathReadout (n+1) (1/2) ((addRingMeanEquiv n).symm v).1) :=
  (continuous_ringIncrementPathReadout _ _).comp (addRingMeanEquiv n).symm.continuous.fst

theorem measurable_crossoverFrozenDriverRankInput (k n : ℕ) (q W : ℝ) :
    Measurable (crossoverFrozenDriverRankInput k n q W) := by
  have hY : Measurable (fun p : Y[k+1,n] ↦ crossoverDriverClosedStateWithReturn n k q W p.1) :=
    (measurable_crossoverDriverClosedStateWithReturn n k q W).comp measurable_fst
  have hB := (continuous_crossoverFrozenDriverDiagonal n).measurable.comp
    (measurable_snd.fst : Measurable (fun p : Y[k+1,n] ↦ p.2.1))
  have hZ := (euclideanCoordinateReadout (ginibreFrameFullConditionedRowSiteIndex n k)).continuous.measurable.comp
    (measurable_snd.snd : Measurable (fun p : Y[k+1,n] ↦ p.2.2))
  exact ((hY.fst.prodMk hB).prodMk hY.snd).prodMk hZ

theorem map_crossoverFrozenDriverRankInput_prod (k n : ℕ) {q δ W : ℝ}
    (hq : 0 ≤ q) (hδ : 0 < δ) (hBulk : q ≤ 1 - δ) (hW : 0 < W) :
    let μ := crossoverHierarchicalFrameDriverProbability n q W (k+1)
    let P := μ.map (crossoverFrozenDriverRankInput k n q W)
    P = (P.map Prod.fst).prod (crossoverQuadraticDriverLaw k n q W) := by
  intro μ P
  let K := ginibreCyclicComplexRowCovariance n q W
  let ν := crossoverHierarchicalFrameDriverLaw n q W k
  let η := quadraticRingReferenceGaussian q W (n+1)
  let ξ := gaussianProperComplex (ginibreFrameReindexedRowCovariance (k := k) K)
  let L (p : Y[k,n] × EuclideanSpace ℝ (Fin (n+1))) : Z[k] × ℝ :=
    let y := crossoverDriverClosedStateWithReturn n k q W p.1
    let d := ringIncrementPathReadout (n+1) (1/2) ((addRingMeanEquiv n).symm p.2).1
    ((y.1,d),y.2)
  let Z := euclideanCoordinateReadout (ginibreFrameFullConditionedRowSiteIndex n k)
  let e := (MeasurableEquiv.prodAssoc : (Y[k,n] × EuclideanSpace ℝ (Fin (n+1))) × _ ≃ᵐ Y[k+1,n]).symm
  have hL : Measurable L := by
    have hY : Measurable (fun p : Y[k,n] × EuclideanSpace ℝ (Fin (n+1)) ↦
        crossoverDriverClosedStateWithReturn n k q W p.1) :=
      (measurable_crossoverDriverClosedStateWithReturn n k q W).comp measurable_fst
    have hB := (continuous_crossoverFrozenDriverDiagonal n).measurable.comp
      (measurable_snd : Measurable (fun p : Y[k,n] × EuclideanSpace ℝ (Fin (n+1)) ↦ p.2))
    exact (hY.fst.prodMk hB).prodMk hY.snd
  have hZ := measurePreserving_crossoverRecursiveShearReindex k n hq hδ hBulk hW
  let _ : IsProbabilityMeasure ν := isProbabilityMeasure_crossoverHierarchicalFrameDriverLaw n q W k
  let _ : IsProbabilityMeasure η := by unfold η quadraticRingReferenceGaussian; infer_instance
  let _ : IsProbabilityMeasure ξ := by unfold ξ gaussianProperComplex; infer_instance
  let R : ProbabilityMeasure (Z[k] × ℝ) := ⟨(ν.prod η).map L,
    (Measure.isProbabilityMeasure_map_iff hL.aemeasurable).mpr inferInstance⟩
  have hP : P = R.prod (crossoverQuadraticDriverLaw k n q W) := by
    apply ProbabilityMeasure.toMeasure_injective
    rw [ProbabilityMeasure.toMeasure_prod]
    change (ν.prod (η.prod ξ)).map (Prod.map L Z ∘ e) =
      ((ν.prod η).map L).prod (crossoverQuadraticDriverLaw k n q W : Measure _)
    rw [← Measure.map_map (hL.prodMap hZ.measurable) e.measurable]
    have hAssoc := (measurePreserving_prodAssoc ν η ξ).symm MeasurableEquiv.prodAssoc
    change MeasurePreserving e (ν.prod (η.prod ξ)) ((ν.prod η).prod ξ) at hAssoc
    rw [hAssoc.map_eq, ← Measure.map_prod_map _ _ hL hZ.measurable, hZ.map_eq]
  rw [hP, ProbabilityMeasure.map_fst_prod]

end NHBandPoisson
