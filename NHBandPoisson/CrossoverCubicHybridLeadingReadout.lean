module

public import NHBandPoisson.CrossoverCubicHybridStandardizedReadout

/-! Extending a hybrid by further ranks preserves all factors from
its leading frame. -/

@[expose] public noncomputable section

open Matrix

namespace NHBandPoisson

local notation "X[" k "]" => HermitianMatrixCoordinates k
local notation "C[" k "]" => GinibreHermitianComponent k
local notation "P[" n "," k "]" => CrossoverHierarchicalFrameDrivers n k

def crossoverFrameLeadingComplexComponent {r : ℕ} : C[r] → C[r+1]
  | .inl i => .inl i.castSucc
  | .inr (.inl p) => .inr (.inl (hermitianLeadingUpperEntry p))
  | .inr (.inr p) => .inr (.inr (hermitianLeadingUpperEntry p))

theorem crossoverFrameComplexComponent_leading {r : ℕ} (x : X[r+1]) (a : C[r]) :
    crossoverFrameComplexComponent x (crossoverFrameLeadingComplexComponent a) =
      crossoverFrameComplexComponent (hermitianLastCoordinateSplitEquiv r x).2.2 a := by
  rw [hermitianLastCoordinateSplitEquiv_apply]
  rcases a with i | (p | p) <;> rfl

theorem hermitianLastCoordinateSplitEquiv_shearHybrid_leading {r : ℕ}
    (cutoff : ℕ) (x y : X[r+1]) :
    (hermitianLastCoordinateSplitEquiv r (crossoverFrameCubicShearHybrid cutoff x y)).2.2 =
      crossoverFrameCubicShearHybrid cutoff (hermitianLastCoordinateSplitEquiv r x).2.2
        (hermitianLastCoordinateSplitEquiv r y).2.2 := by
  rw [hermitianLastCoordinateSplitEquiv_apply, hermitianLastCoordinateSplitEquiv_apply r x,
    hermitianLastCoordinateSplitEquiv_apply r y]
  rfl

theorem crossoverStandardizedDriverHybridComponent_leading {n r : ℕ}
    (K : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (s : ℝ) (cutoff : ℕ)
    (p : P[n,r+1]) (i : Fin (n + 1)) (a : C[r]) :
    crossoverStandardizedDriverHybridComponent K s cutoff p i (crossoverFrameLeadingComplexComponent a) =
      crossoverStandardizedDriverHybridComponent K s cutoff p.1 i a := by
  let x := crossoverHierarchicalFrameDriverReadout K r p.1
  let y := crossoverHierarchicalFrameDriverReadout K (r + 1) p
  let A := crossoverCoupledFreeDiagonal p.2.1
  let W := ginibreFrameCoupledFreeRow K ((A, x.1), p.2.2)
  have hC : (hermitianLastCoordinateSplitEquiv r (ginibreFrameCloseCoordinates y.1 i)).2.2 =
      ginibreFrameCloseCoordinates x.1 i :=
    congrArg (fun q : ℝ × ((Fin r → ℂ) × X[r]) ↦ q.2.2)
      (hermitianLastCoordinateSplitEquiv_ginibreFrameCloseCoordinates_assemble x.1 A W i)
  have hU : (hermitianLastCoordinateSplitEquiv r (y.2 i)).2.2 = x.2 i := by
    change (hermitianLastCoordinateSplitEquiv r ((hermitianLastCoordinateSplitEquiv r).symm _)).2.2 = _
    rw [MeasurableEquiv.apply_symm_apply]
  unfold crossoverStandardizedDriverHybridComponent crossoverFrameDriverShearHybrid
  change (s : ℂ) * crossoverFrameComplexComponent
    (crossoverFrameCubicShearHybrid cutoff (ginibreFrameCloseCoordinates y.1 i) (y.2 i))
      (crossoverFrameLeadingComplexComponent a) = _
  rw [crossoverFrameComplexComponent_leading, hermitianLastCoordinateSplitEquiv_shearHybrid_leading, hC, hU]

def crossoverFrameLiftComplexComponent {r : ℕ} (a : C[r]) : (m : ℕ) → C[r+m]
  | 0 => a
  | m + 1 => crossoverFrameLeadingComplexComponent (crossoverFrameLiftComplexComponent a m)

theorem crossoverStandardizedDriverHybridComponent_lift {n r : ℕ}
    (K : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (s : ℝ) (cutoff : ℕ)
    (i : Fin (n + 1)) (a : C[r]) :
    ∀ (m : ℕ) (p : P[n,r+m]),
      crossoverStandardizedDriverHybridComponent K s cutoff p i (crossoverFrameLiftComplexComponent a m) =
        crossoverStandardizedDriverHybridComponent K s cutoff (crossoverHierarchicalFrameDriverPrefix n r m p) i a
  | 0 => fun _ ↦ rfl
  | m + 1 => fun p ↦
    (crossoverStandardizedDriverHybridComponent_leading K s cutoff p i (crossoverFrameLiftComplexComponent a m)).trans
      (crossoverStandardizedDriverHybridComponent_lift K s cutoff i a m p.1)

end NHBandPoisson
