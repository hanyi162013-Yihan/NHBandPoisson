module

public import NHBandPoisson.CrossoverCubicHybridStandardizedReadout

/-! At the rank of the higher row, the current correction and both
higher coordinates agree with the independent higher-driver readout. -/

@[expose] public noncomputable section

open Matrix

namespace NHBandPoisson

local notation "X[" k "]" => HermitianMatrixCoordinates k
local notation "P[" n "," k "]" => CrossoverHierarchicalFrameDrivers n k

private theorem crossoverFrameHigherDriverReadout_currentSplit {n k m : ℕ}
    (K : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (p : P[n,k+1+m+1]) :
    let S := crossoverFrameCurrentShearSplit n k (m + 1)
    let H := crossoverHierarchicalFrameHigherDriverReadout n k m K
    (H p).1 = crossoverFrameOtherFrozenDriverReadout K (S p).1 ∧ (H p).2.1 = (S p).2 := by
  intro S H
  let b := crossoverFrameOtherDriverBase n k (m + 1) (S p).1
  have h := crossoverHierarchicalFrameDriverPrefix_currentShearSplit_symm n k (m + 1)
    (S p).1 (S p).2
  have hP : S.symm ((S p).1, (S p).2) = p := by rw [Prod.mk.eta, MeasurableEquiv.symm_apply_apply]
  change crossoverHierarchicalFrameDriverPrefix n (k + 1) (m + 1)
      (S.symm ((S p).1, (S p).2)) = (b.1, (b.2, (S p).2)) at h
  rw [hP] at h
  change crossoverHierarchicalFrameDriverPrefix n (k + 1) m p.1 = (b.1, (b.2, (S p).2)) at h
  unfold H crossoverHierarchicalFrameHigherDriverReadout
  dsimp only
  rw [h]
  exact ⟨rfl, rfl⟩

theorem crossoverStandardizedDriverHybridComponent_higherTop_real {n k m : ℕ}
    (K : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (s : ℝ)
    (p : P[n,k+1+m+1]) (i : Fin (n + 1)) (b : Fin (k + 1 + m))
    (a : GinibreHermitianComponent (k + 1 + m + 1))
    (ha : crossoverFrameComplexComponentShear a = some (hermitianLastUpperEntry b)) (d : Fin 2) :
    let H := crossoverHierarchicalFrameHigherDriverReadout n k m K
    crossoverComplexRealPart d (crossoverStandardizedDriverHybridComponent K s k p i a) =
      crossoverFrameShearOrientationSign a d *
        (s * crossoverUnrestrictedShearComponents (H p).2.2 (b, d) i) := by
  intro H
  let h := k + 1 + m
  let x := crossoverHierarchicalFrameDriverReadout K (h + 1) p
  let y := crossoverHierarchicalFrameDriverReadout K h p.1
  let e := hermitianLastUpperEntry b
  have hr : e.2.val.val = h := rfl
  have hkr : ¬ h < k := by dsimp [h]; omega
  have hRead : hermitianLastCoordinateSplitEquiv h (x.2 i) =
      (p.2.1 i, (crossoverUnrestrictedShear p.2.2 i, y.2 i)) := by
    change hermitianLastCoordinateSplitEquiv h ((hermitianLastCoordinateSplitEquiv h).symm _) = _
    rw [MeasurableEquiv.apply_symm_apply]
  have hE := congrArg (fun v : ℝ × ((Fin h → ℂ) × X[h]) ↦ v.2.1 b) hRead
  rw [hermitianLastCoordinateSplitEquiv_apply h] at hE
  have hFree : (x.2 i).2 e = crossoverUnrestrictedShear (H p).2.2 i b := hE
  unfold crossoverStandardizedDriverHybridComponent
  rw [crossoverComplexRealPart_real_mul, crossoverFrameComplexComponent_eq_oriented_shear _ a e ha]
  change s * crossoverComplexRealPart d (crossoverFrameShearOrientation a (if e.2.val.val < k then
      (ginibreFrameCloseCoordinates x.1 i).2 e else (x.2 i).2 e)) = _
  rw [hr, ite_eq_right hkr, hFree, crossoverComplexRealPart_orientation, crossoverFreeShearComponent_realPart]
  ring

set_option maxHeartbeats 3500000 in
theorem crossoverStandardizedDriverHybridComponent_current_higherSplit_real {n k m : ℕ}
    (K : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (s : ℝ)
    (p : P[n,k+1+m+1]) (i : Fin (n + 1)) (b : Fin k)
    (a : GinibreHermitianComponent (k + 1 + m + 1))
    (ha : crossoverFrameComplexComponentShear a = some (crossoverFrameDriverShearEntry k b (m + 1)))
    (d : Fin 2) :
    let H := crossoverHierarchicalFrameHigherDriverReadout n k m K
    let f := crossoverStandardizedDriverHybridComponent K s k p i a
    let g := crossoverStandardizedDriverHybridComponent K s (k + 1) p i a
    crossoverComplexRealPart d (g - f) =
      -crossoverFrameShearOrientationSign a d *
        crossoverCoupledShearSiteCorrection K (H p).1.2 (H p).1.1 s (H p).2.1 i (b, d) := by
  intro H f g
  obtain ⟨hl, hz⟩ := crossoverFrameHigherDriverReadout_currentSplit K p
  rw [hl, hz]
  exact (crossoverStandardizedDriverHybridComponent_current_readouts (m := m + 1) K s p i b a ha d).2

end NHBandPoisson
