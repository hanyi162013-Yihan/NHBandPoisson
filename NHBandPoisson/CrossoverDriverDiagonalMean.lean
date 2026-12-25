module

public import NHBandPoisson.CrossoverDriverCubicShearReplacement
public import NHBandPoisson.CrossoverFrameSitePowerSum

/-! After shear replacement the mixed frame is obtained from the
unrestricted frame by subtracting only its diagonal site averages. -/

@[expose] public noncomputable section

open Matrix

namespace NHBandPoisson

local notation "X[" k "]" => HermitianMatrixCoordinates k
local notation "F[" k "," n "]" => Fin n → X[k]
local notation "P[" n "," k "]" => CrossoverHierarchicalFrameDrivers n k

def crossoverFrameSubtractDiagonalMean {k L : ℕ} (y : F[k,L]) : F[k,L] :=
  fun i ↦ (fun b ↦ (y i).1 b - (∑ j, (y j).1 b) / (L : ℝ), (y i).2)

set_option maxHeartbeats 6000000 in
theorem crossoverDriverClosedDiagonal_eq_sub_mean {n : ℕ}
    (K : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :
    ∀ (k : ℕ) (p : P[n,k]) (i : Fin (n + 1)) (b : Fin k),
      let x := crossoverHierarchicalFrameDriverReadout K k p
      (ginibreFrameCloseCoordinates x.1 i).1 b =
        (crossoverFrameSubtractDiagonalMean x.2 i).1 b := by
  intro k
  induction k with
  | zero => exact fun _ _ b ↦ Fin.elim0 b
  | succ k ih =>
    intro p i b x
    let y := crossoverHierarchicalFrameDriverReadout K k p.1
    let v := p.2.1
    let z := p.2.2
    let a := crossoverCoupledFreeDiagonal v
    let w := ginibreFrameCoupledFreeRow K ((a, y.1), z)
    have hC (j : Fin (n + 1)) : hermitianLastCoordinateSplitEquiv k (ginibreFrameCloseCoordinates x.1 j) =
        (crossoverScalarFullIncrements a j,
          ((fun b ↦ ginibreFrameClosedShearRow a y.1 w (j,b)), ginibreFrameCloseCoordinates y.1 j)) :=
      hermitianLastCoordinateSplitEquiv_ginibreFrameCloseCoordinates_assemble y.1 a w j
    have hF (j : Fin (n + 1)) : hermitianLastCoordinateSplitEquiv k (x.2 j) =
        (v j, (crossoverUnrestrictedShear z j, y.2 j)) := by
      change hermitianLastCoordinateSplitEquiv k ((hermitianLastCoordinateSplitEquiv k).symm _) = _
      rw [MeasurableEquiv.apply_symm_apply]
    have hLastC : (ginibreFrameCloseCoordinates x.1 i).1 (Fin.last k) =
        crossoverScalarFullIncrements a i := congrArg Prod.fst (hC i)
    have hLastF (j : Fin (n + 1)) : (x.2 j).1 (Fin.last k) = v j := congrArg Prod.fst (hF j)
    have hLowC (b : Fin k) : (ginibreFrameCloseCoordinates x.1 i).1 b.castSucc =
        (ginibreFrameCloseCoordinates y.1 i).1 b := by
      have h := congrArg (fun t : ℝ × ((Fin k → ℂ) × X[k]) ↦ t.2.2.1 b) (hC i)
      rw [hermitianLastCoordinateSplitEquiv_apply k] at h
      exact h
    have hLowF (j : Fin (n + 1)) (b : Fin k) : (x.2 j).1 b.castSucc = (y.2 j).1 b := by
      have h := congrArg (fun t : ℝ × ((Fin k → ℂ) × X[k]) ↦ t.2.2.1 b) (hF j)
      rw [hermitianLastCoordinateSplitEquiv_apply k] at h
      exact h
    unfold crossoverFrameSubtractDiagonalMean
    refine Fin.lastCases ?_ (fun j ↦ ?_) b
    · simp only [hLastC, hLastF, Nat.cast_succ]
      have h := crossoverCoupledFreeDiagonal_sub n v i
      rw [quadraticOpenEndpointSum_apply] at h
      change v i - crossoverScalarFullIncrements a i = (∑ j, v j) / (n + 1 : ℝ) at h
      linarith only [h]
    · simp only [hLowC, hLowF]
      exact ih p.1 i j

theorem crossoverDriverCubicShearDifference_eq_diagonal_projection {n k : ℕ}
    (K : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (q s : ℝ) (p : P[n,k+1]) :
    let x := crossoverHierarchicalFrameDriverReadout K (k + 1) p
    crossoverDriverCubicShearDifference K q s p =
      (crossoverCyclicFrameTaylorCoefficient q 3 (fun i ↦ s • ginibreFrameCloseCoordinates x.1 i) -
        crossoverCyclicFrameTaylorCoefficient q 3 (fun i ↦ s • crossoverFrameSubtractDiagonalMean x.2 i)) / s := by
  intro x
  have h (i : Fin (n + 1)) :
      ((ginibreFrameCloseCoordinates x.1 i).1, (x.2 i).2) = crossoverFrameSubtractDiagonalMean x.2 i :=
    Prod.ext (funext (crossoverDriverClosedDiagonal_eq_sub_mean K (k + 1) p i)) rfl
  let f (i : Fin (n + 1)) := s • ((ginibreFrameCloseCoordinates x.1 i).1, (x.2 i).2)
  have hf : f = fun i ↦ s • crossoverFrameSubtractDiagonalMean x.2 i :=
    funext fun i ↦ congrArg (fun y : X[k+1] ↦ s • y) (h i)
  change ((crossoverCyclicFrameTaylorCoefficient q 3 (fun i ↦ s • ginibreFrameCloseCoordinates x.1 i) -
    crossoverCyclicFrameTaylorCoefficient q 3 f) / s) = _
  rw [hf]

end NHBandPoisson
