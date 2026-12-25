module

public import NHBandPoisson.CrossoverFrameDriverShearCoordinate

/-! The current row's complex coordinates have the exact free and
closed readouts used in the site correction estimates. -/

@[expose] public noncomputable section

open Matrix

namespace NHBandPoisson

local notation "X[" k "]" => HermitianMatrixCoordinates k
local notation "P[" n "," k "]" => CrossoverHierarchicalFrameDrivers n k
local notation "D[" k "," n "]" => EuclideanSpace ℝ (((Fin n × Fin k) ⊕ Fin k) × Fin 2)

theorem crossoverFrameDriverShearEntry_readout_currentSplit {n k m : ℕ}
    (K : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
    (p : CrossoverFrameOtherDrivers n k m) (z : D[k,n]) (i : Fin (n + 1)) (b : Fin k) :
    let t := (crossoverFrameCurrentShearSplit n k m).symm (p, z)
    let x := crossoverHierarchicalFrameDriverReadout K (k + 1 + m) t
    let y := crossoverFrameOtherFrozenDriverReadout K p
    let w := ginibreFrameCoupledFreeRow K ((y.2, y.1), z)
    (ginibreFrameCloseCoordinates x.1 i).2 (crossoverFrameDriverShearEntry k b m) =
      ginibreFrameClosedShearRow y.2 y.1 w (i, b) ∧
    (x.2 i).2 (crossoverFrameDriverShearEntry k b m) = crossoverUnrestrictedShear z i b := by
  intro t x y w
  let base := crossoverFrameOtherDriverBase n k m p
  let u := crossoverHierarchicalFrameDriverReadout K k base.1
  let v := crossoverHierarchicalFrameCoupledStep K (u, (base.2, z))
  have hPrefix := crossoverFrameDriverShearEntry_readout_prefix k K i b m t
  have hT : crossoverHierarchicalFrameDriverPrefix n (k + 1) m t = (base.1, (base.2, z)) :=
    crossoverHierarchicalFrameDriverPrefix_currentShearSplit_symm n k m p z
  change (ginibreFrameCloseCoordinates x.1 i).2 (crossoverFrameDriverShearEntry k b m) =
      (ginibreFrameCloseCoordinates
        (crossoverHierarchicalFrameDriverReadout K (k + 1)
          (crossoverHierarchicalFrameDriverPrefix n (k + 1) m t)).1 i).2 (hermitianLastUpperEntry b) ∧
    (x.2 i).2 (crossoverFrameDriverShearEntry k b m) =
      ((crossoverHierarchicalFrameDriverReadout K (k + 1)
        (crossoverHierarchicalFrameDriverPrefix n (k + 1) m t)).2 i).2 (hermitianLastUpperEntry b) at hPrefix
  rw [hT] at hPrefix
  have hClosed := hermitianLastCoordinateSplitEquiv_ginibreFrameCloseCoordinates_assemble y.1 y.2 w i
  have hFree : hermitianLastCoordinateSplitEquiv k (v.2 i) = (base.2 i, (crossoverUnrestrictedShear z i, u.2 i)) := by
    change hermitianLastCoordinateSplitEquiv k ((hermitianLastCoordinateSplitEquiv k).symm _) = _
    rw [MeasurableEquiv.apply_symm_apply]
  let E := fun y : ℝ × ((Fin k → ℂ) × X[k]) ↦ y.2.1 b
  have hc := congrArg E hClosed
  have hf := congrArg E hFree
  unfold E at hc hf
  rw [hermitianLastCoordinateSplitEquiv_apply k] at hc hf
  exact ⟨hPrefix.1.trans hc, hPrefix.2.trans hf⟩

theorem crossoverFreeShearComponent_realPart {n k : ℕ}
    (z : D[k,n]) (i : Fin (n + 1)) (b : Fin k) (d : Fin 2) :
    crossoverComplexRealPart d (crossoverUnrestrictedShear z i b) =
      crossoverUnrestrictedShearComponents z (b, d) i := by
  fin_cases d <;> rfl

theorem crossoverClosedShearComponent_realPart {n k : ℕ}
    (a : Fin n → ℝ) (x : Fin n → X[k]) (w : Fin n → Fin k → ℂ)
    (i : Fin (n + 1)) (b : Fin k) (d : Fin 2) :
    crossoverComplexRealPart d (ginibreFrameClosedShearRow a x w (i, b)) =
      ginibreFrameFullConditionedRowSiteReadout a x w (i, b, d) := by
  rw [ginibreFrameFullConditionedRowSiteReadout_closedShearRow]
  rfl

theorem crossoverScaledShearRealPart_sub_eq_siteCorrection {n k : ℕ}
    (K : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
    (a : Fin n → ℝ) (x : Fin n → X[k]) (s : ℝ) (z : D[k,n])
    (i : Fin (n + 1)) (b : Fin k) (d : Fin 2) :
    let w := ginibreFrameCoupledFreeRow K ((a, x), z)
    s * (crossoverComplexRealPart d (crossoverUnrestrictedShear z i b) -
      crossoverComplexRealPart d (ginibreFrameClosedShearRow a x w (i, b))) =
      crossoverCoupledShearSiteCorrection K a x s z i (b, d) := by
  intro w
  rw [crossoverFreeShearComponent_realPart, crossoverClosedShearComponent_realPart]
  rfl

end NHBandPoisson
