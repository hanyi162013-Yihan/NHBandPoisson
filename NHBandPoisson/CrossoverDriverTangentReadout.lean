module

public import NHBandPoisson.CrossoverDriverReturnWeightedReadout
public import NHBandPoisson.CrossoverFrozenFrameCoordinates

/-! The normalized recursive driver gives the exact probability law
on closed tangent coordinates used by the positive likelihood. -/

@[expose] public noncomputable section

open MeasureTheory Matrix Set
open scoped ComplexOrder ENNReal

namespace NHBandPoisson

def crossoverDriverTangentReadout {n k : ℕ} (K : Matrix (Fin (n+1)) (Fin (n+1)) ℂ)
    (p : CrossoverHierarchicalFrameDrivers n k) : GinibreHermitianComponent k → RingIncrements (n+1) :=
  (ginibreFrameQuadraticReadoutEquiv k n).symm (crossoverClosedDriverFrame K p)

theorem measurable_crossoverDriverTangentReadout {n k : ℕ} (K : Matrix (Fin (n+1)) (Fin (n+1)) ℂ) :
    Measurable (crossoverDriverTangentReadout (k := k) K) :=
  (ginibreFrameQuadraticReadoutEquiv k n).symm.measurable.comp
    (measurable_fst.comp (measurable_crossoverHierarchicalFrameDriverReadout K k))

theorem measurePreserving_crossoverNormalizedDriverTangentReadout {q δ W : ℝ}
    (hq : 0 ≤ q) (hδ : 0 < δ) (hδ' : δ ≤ 1) (hBulk : q ≤ 1-δ) (hW : 0 < W)
    (k n : ℕ) (hFin : ginibreFrameQuadraticTangentMeasure k n q W univ < ⊤) :
    MeasurePreserving (crossoverDriverTangentReadout (k := k+1) (ginibreCyclicComplexRowCovariance n q W))
      (crossoverNormalizedQuadraticDriverLaw k n q W hFin)
      ((crossoverQuadraticFrameArrayMeasure k n q W hFin).normalize : Measure _) := by
  let e := ginibreFrameQuadraticReadoutEquiv (k+1) n
  let A := crossoverQuadraticFrameArrayMeasure k n q W hFin
  have hClosed := measurePreserving_crossoverNormalizedQuadraticDriverLaw hq hδ hδ' hBulk hW k n hFin
  have he : MeasurePreserving e.symm (crossoverNormalizedQuadraticReadoutLaw k n q W hFin : Measure _)
      (A.normalize : Measure _) := by
    refine ⟨e.symm.measurable, ?_⟩
    change ((A.normalize : Measure _).map e).map e.symm = (A.normalize : Measure _)
    rw [Measure.map_map e.symm.measurable e.measurable, e.symm_comp_self, Measure.map_id]
  exact he.comp hClosed

theorem ginibreFrameClosedTangentField_crossoverDriverTangentReadout {n k : ℕ}
    (K : Matrix (Fin (n+1)) (Fin (n+1)) ℂ) (p : CrossoverHierarchicalFrameDrivers n (k+1)) :
    ginibreFrameClosedTangentField (crossoverDriverTangentReadout K p) =
      ginibreFrameCloseCoordinates (crossoverClosedDriverFrame K p) := by
  let e := ginibreFrameQuadraticReadoutEquiv (k+1) n
  change ginibreFrameCloseCoordinates (e (e.symm (crossoverClosedDriverFrame K p))) = _
  rw [e.apply_symm_apply]

end NHBandPoisson
