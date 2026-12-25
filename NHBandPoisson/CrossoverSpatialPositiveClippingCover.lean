module

public import NHBandPoisson.CrossoverPositiveDefectSectorIntegral
public import NHBandPoisson.GinibreFrameClippingBox

/-! The positive defect sectors contain the complement of the fixed
physical clipping box whenever the defect threshold is chosen small
enough in Hermitian coordinates. -/

@[expose] public noncomputable section

open Set

namespace NHBandPoisson

variable {k l : ℕ}
local notation "X" => HermitianMatrixCoordinates (k+1)
local notation "U" => GinibreHermitianComponent (k+1) → RingIncrements (l+1)

theorem mem_ginibreFrameClippingBox_of_positiveDefectSet_eq_empty
    (x : U) {r β : ℝ}
    (hChart : ∀ y : X, ‖y‖ ≤ r → ∀ p, |ginibreHermitianTangentComponent y p| ≤ β)
    (h : crossoverPositiveDefectSet r
      (ginibreFrameSuccessiveClosure l (k+1) (ginibreFrameTangentFreeCoordinates x)).1 = ∅) :
    x ∈ ginibreFrameClippingBox β := by
  intro i p
  apply hChart
  by_contra! hSize
  let y := (ginibreFrameSuccessiveClosure l (k+1) (ginibreFrameTangentFreeCoordinates x)).1
  have hi : i ∈ crossoverPositiveDefectSet r y := by
    simp only [crossoverPositiveDefectSet,Finset.mem_filter,Finset.mem_univ,true_and]
    exact hSize
  exact Finset.notMem_empty i (h ▸ hi)

end NHBandPoisson
