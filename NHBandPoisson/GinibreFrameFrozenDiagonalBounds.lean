module

public import NHBandPoisson.GinibreFrameFrozenDiagonalMoments
public import NHBandPoisson.GinibreFrameActualPrefix

/-! Every logarithmic diagonal prefix in the row recursion is bounded
by the common normalized Gaussian diagonal maximum. -/

@[expose] public noncomputable section

namespace NHBandPoisson

open GinibreFrameBulkParameters

variable {δ : ℝ} {k : ℕ}

theorem abs_ginibreFrameFrozenDiagonalPrefix_le (p : GinibreFrameBulkParameters δ)
    (f : FrozenSamples k p) (j : Fin (k+1)) (i : Fin (p.sitesMinusOne+1)) :
    |∑ t ∈ prefixBonds i, (f (.inl j)).val t/2| ≤
      (p.scale/2)*ginibreFrameFrozenDiagonalPathSize p f := by
  let e := ginibreTangentRowSplit k p.sitesMinusOne
  let x := e.symm (f,0)
  have hEq : e x=(f,0) := e.apply_symm_apply _
  have hD := ginibreTangentRowSplit_read x (.inl j)
  rw [ginibreTangentRowIndexSplit_diag,Sum.elim_inl] at hD
  change (e x).1 (.inl j)=x (.inl j) at hD
  rw [hEq] at hD
  change f (.inl j)=x (.inl j) at hD
  have hPath := ginibreFrameFrozenDiagonalPathSize_split p x
  change ginibreFrameFrozenDiagonalPathSize p (e x).1=ginibreFrameDiagonalPathSize p.width x at hPath
  rw [hEq] at hPath
  change ginibreFrameFrozenDiagonalPathSize p f=ginibreFrameDiagonalPathSize p.width x at hPath
  rw [hD,hPath]
  exact abs_ginibreFrameDiagonalPrefix_le p.width p.width_pos x j i

theorem abs_ginibreFrameFrozenLastLogPrefix_le (p : GinibreFrameBulkParameters δ)
    (f : FrozenSamples k p) (i : Fin (p.sitesMinusOne+1)) :
    let a := fun j : Fin p.sitesMinusOne ↦ ginibreTangentFrozenDiagonal f j.castSucc
    |∑ j, ginibreFramePrefix (ginibreFrameClosingRowLogDiagonal a) i j|≤
      (p.scale/2)*ginibreFrameFrozenDiagonalPathSize p f := by
  intro a
  let h (j : Fin (p.sitesMinusOne+1)) := (f (.inl (Fin.last k))).val j/2
  have hEq (j : Fin i.val) :
      ginibreFramePrefix (ginibreFrameClosingRowLogDiagonal a) i j=ginibreFramePrefix h i j := by
    let t : Fin p.sitesMinusOne := ⟨j.val,j.isLt.trans_le (Nat.le_of_lt_succ i.isLt)⟩
    show (ginibreFrameClosingRowLogDiagonal a) t.castSucc=h t.castSucc
    unfold ginibreFrameClosingRowLogDiagonal
    rw [Fin.snoc_castSucc]
    rfl
  simp_rw [hEq]
  rw [sum_ginibreFramePrefix_eq_sum_prefixBonds]
  exact abs_ginibreFrameFrozenDiagonalPrefix_le p f (Fin.last k) i

theorem abs_ginibreFrameFrozenRowWeightExponent_le (p : GinibreFrameBulkParameters δ)
    (f : FrozenSamples k p) (i : Fin (p.sitesMinusOne+1)) (b : Fin k) :
    let a := fun j : Fin p.sitesMinusOne ↦ ginibreTangentFrozenDiagonal f j.castSucc
    let X := ginibreFrameTangentFreeCoordinates (ginibreTangentFrozenLeadingComponents f)
    let Y := (ginibreFrameSuccessiveClosure p.sitesMinusOne k X).1
    |ginibreFrameClosingRowWeightExponent a Y i b|≤p.scale*ginibreFrameFrozenDiagonalPathSize p f := by
  intro a X Y
  let d := ginibreFrameFrozenDiagonalPathSize p f
  have hA : |∑ j : Fin i.val, a ⟨j.val,j.isLt.trans_le (Nat.le_of_lt_succ i.isLt)⟩/2|≤
      p.scale/2*d := by
    have hc := abs_ginibreFrameFrozenLastLogPrefix_le p f i
    change |∑ j, ginibreFramePrefix (ginibreFrameClosingRowLogDiagonal a) i j|≤p.scale/2*d at hc
    have he : (∑ j, ginibreFramePrefix (ginibreFrameClosingRowLogDiagonal a) i j) =
        ∑ j : Fin i.val, a ⟨j.val,j.isLt.trans_le (Nat.le_of_lt_succ i.isLt)⟩/2 := by
      apply Finset.sum_congr rfl
      intro j _
      let t : Fin p.sitesMinusOne := ⟨j.val,j.isLt.trans_le (Nat.le_of_lt_succ i.isLt)⟩
      show ginibreFrameClosingRowLogDiagonal a t.castSucc=a t/2
      simp only [ginibreFrameClosingRowLogDiagonal,Fin.snoc_castSucc]
    rwa [he] at hc
  have hFree : ginibreFrameFreeDiagonalPrefix Y b i=ginibreFrameFreeDiagonalPrefix X b i := by
    unfold ginibreFrameFreeDiagonalPrefix Y
    simp_rw [ginibreFrameSuccessiveClosure_diag]
  have hB : |ginibreFrameFreeDiagonalPrefix Y b i|≤p.scale/2*d := by
    rw [hFree,ginibreFrameFreeDiagonalPrefix_eq_prefixBonds]
    unfold X
    rw [ginibreFrameAdditiveCloseCoordinates_tangent]
    exact abs_ginibreFrameFrozenDiagonalPrefix_le p f b.castSucc i
  rw [ginibreFrameClosingRowWeightExponent_eq_free]
  exact (abs_sub _ _).trans ((add_le_add hA hB).trans_eq (by unfold d; ring))

end NHBandPoisson
