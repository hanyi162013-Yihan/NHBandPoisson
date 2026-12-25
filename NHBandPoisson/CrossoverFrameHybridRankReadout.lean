module

public import NHBandPoisson.CrossoverFrameCurrentShearSplit
public import NHBandPoisson.CrossoverFrameCubicShearHybrid
public import NHBandPoisson.CrossoverFrameSitePowerSum

/-! Suppressing the row being switched gives a mixed frame whose
coordinates are readable from the other drivers alone. -/

@[expose] public noncomputable section

open Matrix

namespace NHBandPoisson

variable {n r : ℕ}
local notation "X[" k "]" => HermitianMatrixCoordinates k
local notation "F[" k "," n "]" => Fin n → X[k]
local notation "P[" n "," k "]" => CrossoverHierarchicalFrameDrivers n k
local notation "D[" k "," n "]" => EuclideanSpace ℝ (((Fin n × Fin k) ⊕ Fin k) × Fin 2)

def crossoverFrameCubicOutsideShearRow (row : ℕ) (x y : X[r]) : X[r] :=
  (x.1, fun p ↦ if p.2.val.val < row then x.2 p else if row < p.2.val.val then y.2 p else 0)

theorem hermitianLastCoordinateSplitEquiv_crossoverFrameCubicOutsideShearRow
    (row : ℕ) (x y : X[r+1]) :
    let C := hermitianLastCoordinateSplitEquiv r x
    let F := hermitianLastCoordinateSplitEquiv r y
    hermitianLastCoordinateSplitEquiv r (crossoverFrameCubicOutsideShearRow row x y) =
      (C.1, ((fun b ↦ if r < row then C.2.1 b else if row < r then F.2.1 b else 0),
        crossoverFrameCubicOutsideShearRow row C.2.2 F.2.2)) := by
  intro C F
  unfold C F
  rw [hermitianLastCoordinateSplitEquiv_apply, hermitianLastCoordinateSplitEquiv_apply r x,
    hermitianLastCoordinateSplitEquiv_apply r y]
  rfl

theorem crossoverFrameComplexComponent_outsideShearRow
    (row : Fin r) (x y : X[r]) (a : GinibreHermitianComponent r)
    (ha : crossoverFrameComplexComponentShearRow a ≠ some row) :
    crossoverFrameComplexComponent (crossoverFrameCubicOutsideShearRow row.val x y) a =
      crossoverFrameComplexComponent (crossoverFrameCubicShearHybrid row.val x y) a := by
  rcases a with i | (p | p)
  · rfl
  all_goals
    change some p.2.val ≠ some row at ha
    have hNe : p.2.val ≠ row := fun h ↦ ha (congrArg some h)
    by_cases hLt : p.2.val < row
    · simp [crossoverFrameComplexComponent, crossoverFrameCubicOutsideShearRow,
        crossoverFrameCubicShearHybrid, hLt]
    · have hGt : row < p.2.val := lt_of_le_of_ne (le_of_not_gt hLt) hNe.symm
      simp [crossoverFrameComplexComponent, crossoverFrameCubicOutsideShearRow,
        crossoverFrameCubicShearHybrid, hLt, hGt]

def crossoverFrameCubicOutsideDriverReadout {k m : ℕ} (K : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
    (p : P[n,k+1+m]) (i : Fin (n + 1)) : X[k+1+m] :=
  let x := crossoverHierarchicalFrameDriverReadout K (k + 1 + m) p
  crossoverFrameCubicOutsideShearRow k (ginibreFrameCloseCoordinates x.1 i) (x.2 i)

private theorem crossoverFrameCubicOutsideShearRow_coupledStep
    {k : ℕ} (K : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
    (x : F[r,n] × F[r,n+1]) (z : EuclideanSpace ℝ (Fin (n + 1)) × D[r,n])
    (i : Fin (n + 1)) (hkr : k ≤ r) :
    let p := crossoverHierarchicalFrameCoupledStep K (x, z)
    hermitianLastCoordinateSplitEquiv r
        (crossoverFrameCubicOutsideShearRow k (ginibreFrameCloseCoordinates p.1 i) (p.2 i)) =
      (crossoverScalarFullIncrements (crossoverCoupledFreeDiagonal z.1) i,
        ((fun b ↦ if k < r then crossoverUnrestrictedShear z.2 i b else 0),
          crossoverFrameCubicOutsideShearRow k (ginibreFrameCloseCoordinates x.1 i) (x.2 i))) := by
  intro p
  let a := crossoverCoupledFreeDiagonal z.1
  let w := ginibreFrameCoupledFreeRow K ((a, x.1), z.2)
  rw [hermitianLastCoordinateSplitEquiv_crossoverFrameCubicOutsideShearRow]
  have hClosed : hermitianLastCoordinateSplitEquiv r (ginibreFrameCloseCoordinates p.1 i) =
      (crossoverScalarFullIncrements a i,
        ((fun b ↦ ginibreFrameClosedShearRow a x.1 w (i, b)), ginibreFrameCloseCoordinates x.1 i)) :=
    hermitianLastCoordinateSplitEquiv_ginibreFrameCloseCoordinates_assemble x.1 a w i
  have hFree : hermitianLastCoordinateSplitEquiv r (p.2 i) =
      (z.1 i, (crossoverUnrestrictedShear z.2 i, x.2 i)) := by
    change hermitianLastCoordinateSplitEquiv r ((hermitianLastCoordinateSplitEquiv r).symm _) = _
    rw [MeasurableEquiv.apply_symm_apply]
  simp only [hClosed, hFree, ite_eq_right (not_lt.mpr hkr), a]

set_option maxHeartbeats 5500000 in
theorem crossoverFrameCubicOutsideDriverReadout_split_eq
    (k : ℕ) (K : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :
    ∀ (m : ℕ) (p : CrossoverFrameOtherDrivers n k m) (z z' : D[k,n]) (i : Fin (n + 1)),
      crossoverFrameCubicOutsideDriverReadout (k := k) (m := m) K
          ((crossoverFrameCurrentShearSplit n k m).symm (p, z)) i =
        crossoverFrameCubicOutsideDriverReadout (k := k) (m := m) K
          ((crossoverFrameCurrentShearSplit n k m).symm (p, z')) i := by
  intro m
  induction m with
  | zero =>
    intro p z z' i
    let x := crossoverHierarchicalFrameDriverReadout K k p.1
    apply (hermitianLastCoordinateSplitEquiv k).injective
    unfold crossoverFrameCubicOutsideDriverReadout
    change hermitianLastCoordinateSplitEquiv k
      (crossoverFrameCubicOutsideShearRow k
        (ginibreFrameCloseCoordinates (crossoverHierarchicalFrameCoupledStep K (x, (p.2, z))).1 i)
        ((crossoverHierarchicalFrameCoupledStep K (x, (p.2, z))).2 i)) = _
    have h₁ := crossoverFrameCubicOutsideShearRow_coupledStep K x (p.2, z) i (le_refl k)
    have h₂ := crossoverFrameCubicOutsideShearRow_coupledStep K x (p.2, z') i (le_refl k)
    simp only [lt_irrefl, ite_false] at h₁ h₂
    exact h₁.trans h₂.symm
  | succ m ih =>
    intro p z z' i
    let r := k + 1 + m
    let x (z : D[k,n]) := crossoverHierarchicalFrameDriverReadout K r
      ((crossoverFrameCurrentShearSplit n k m).symm (p.1, z))
    have hkr : k ≤ r := by dsimp [r]; omega
    apply (hermitianLastCoordinateSplitEquiv r).injective
    unfold crossoverFrameCubicOutsideDriverReadout
    have h₁ := crossoverFrameCubicOutsideShearRow_coupledStep K (x z) p.2 i hkr
    have h₂ := crossoverFrameCubicOutsideShearRow_coupledStep K (x z') p.2 i hkr
    have hMid := congrArg (fun a : X[r] ↦ (crossoverScalarFullIncrements (crossoverCoupledFreeDiagonal p.2.1) i,
      ((fun b ↦ if k < r then crossoverUnrestrictedShear p.2.2 i b else 0), a))) (ih p.1 z z' i)
    exact h₁.trans (hMid.trans h₂.symm)

end NHBandPoisson
