module

public import NHBandPoisson.CrossoverPositiveShearPathWeight
public import NHBandPoisson.CrossoverCompactBridgeGaugePath
public import NHBandPoisson.GinibreFrameDiagonalPathMoments
public import NHBandPoisson.GinibreFrameFreeDiagonalPrefix
public import NHBandPoisson.GinibreFramePrefixShearBounds

/-! The interpolated logarithmic row weights are controlled by the
normalized additive diagonal paths of the Gaussian reference. -/

@[expose] public noncomputable section

open Matrix

namespace NHBandPoisson

local notation "U[" k "," l "]" => GinibreHermitianComponent (k+1)→RingIncrements (l+1)
local notation "F[" k "," l "]" => GinibreTangentFrozenComponent k→RingIncrements (l+1)

private theorem norm_crossoverLatticeInterpolatedPath_le_of_grid {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (l : ℕ) (x : Fin (l+2)→E)
    {d : ℝ} (hd : 0≤d) (hGrid : ∀ i,‖x i‖≤d) : ‖crossoverLatticeInterpolatedPath l x‖≤d := by
  have hZero : crossoverLatticeInterpolatedPath l (fun _ : Fin (l+2) ↦ (0:E))=0 := by
    ext t
    let j := crossoverLatticeCell l t
    have h := (crossoverLatticeCell_bounds l t).2
    rw [crossoverLatticeInterpolatedPath_in_cell l _ j t h.1 h.2]
    simp
  have h := dist_crossoverLatticeInterpolatedPath_le_of_grid l x (fun _ ↦ (0:E)) hd (by
    intro i
    simpa only [dist_zero_right] using hGrid i)
  rwa [hZero,dist_zero_right] at h

set_option maxHeartbeats 7100000 in
theorem norm_crossoverPositiveShearFrozenLogPath_le {k l : ℕ} {W : ℝ} (hW : 0<W)
    (x : U[k,l]) :
    let f := (ginibreTangentRowSplit k l x).1
    ‖(crossoverPositiveShearFrozenPaths k l f).1‖≤
      Real.sqrt ((l+1:ℝ)/W)*ginibreFrameDiagonalPathSize W x := by
  intro f
  let a (i : Fin l) := ginibreTangentFrozenDiagonal f i.castSucc
  let X := ginibreFrameTangentFreeCoordinates (ginibreTangentFrozenLeadingComponents f)
  let Y := (ginibreFrameSuccessiveClosure l k X).1
  let H := ginibreFrameDiagonalPathSize W x
  let s := Real.sqrt ((l+1:ℝ)/W)
  have hH : 0≤H := ginibreFrameDiagonalPathSize_nonneg W x
  have hs : 0≤s := Real.sqrt_nonneg _
  have hRead (b : Fin (k+1)) : f (Sum.inl b)=x (Sum.inl b) := by
    have h := ginibreTangentRowSplit_read x (.inl b)
    simpa only [ginibreTangentRowIndexSplit_diag,Sum.elim_inl] using h
  have hPrefix (b : Fin (k+1)) (i : Fin (l+1)) :
      |∑ t∈prefixBonds i,(f (.inl b)).val t/2|≤s/2*H := by
    rw [hRead]
    exact abs_ginibreFrameDiagonalPrefix_le W hW x b i
  have hA (i : Fin (l+1)) :
      |∑ j : Fin i.val,a ⟨j.val,j.isLt.trans_le (Nat.le_of_lt_succ i.isLt)⟩/2|≤s/2*H := by
    let g (t : Fin (l+1)) := (f (.inl (Fin.last k))).val t/2
    have hEq (j : Fin i.val) :
        a ⟨j.val,j.isLt.trans_le (Nat.le_of_lt_succ i.isLt)⟩/2=ginibreFramePrefix g i j := rfl
    simp_rw [hEq]
    rw [sum_ginibreFramePrefix_eq_sum_prefixBonds]
    exact hPrefix (Fin.last k) i
  have hB (i : Fin (l+1)) (b : Fin k) : |ginibreFrameFreeDiagonalPrefix Y b i|≤s/2*H := by
    rw [show ginibreFrameFreeDiagonalPrefix Y b i=ginibreFrameFreeDiagonalPrefix X b i from
        ginibreFrameFreeDiagonalPrefix_successiveClosure X b i,
      ginibreFrameFreeDiagonalPrefix_eq_prefixBonds]
    unfold X
    rw [ginibreFrameAdditiveCloseCoordinates_tangent]
    exact hPrefix b.castSucc i
  have hWeight (i : Fin (l+1)) (b : Fin k) :
      |Real.log ((ginibreTangentFrozenClosingWeight f i b b).re)|≤s*H := by
    change |Real.log ((ginibreFrameClosingRowWeight a Y i b b).re)|≤s*H
    rw [(ginibreFrameClosingRowWeight_lower_and_diag a Y i).2 b,Complex.ofReal_re,Real.log_exp,
      ginibreFrameClosingRowWeightExponent_eq_free]
    exact (abs_sub _ _).trans ((add_le_add (hA i) (hB i b)).trans_eq (by ring))
  unfold crossoverPositiveShearFrozenPaths
  dsimp only
  apply norm_crossoverLatticeInterpolatedPath_le_of_grid l _ (mul_nonneg hs hH)
  intro j
  induction j using Fin.lastCases with
  | last =>
    rw [Fin.snoc_last]
    exact (norm_zero (E:=Fin k→ℝ)).le.trans (mul_nonneg hs hH)
  | cast i =>
    rw [Fin.snoc_castSucc]
    exact (pi_norm_le_iff_of_nonneg (mul_nonneg hs hH)).mpr fun b ↦ by
      rw [Real.norm_eq_abs]
      exact hWeight i b

end NHBandPoisson
