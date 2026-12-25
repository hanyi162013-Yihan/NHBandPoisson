module

public import NHBandPoisson.GinibreFrameSmoothShiftSize
public import NHBandPoisson.GinibreFrameActualPrefix
public import NHBandPoisson.GinibreFrameShiftMomentDisintegration

/-! The constant shear's squared Frobenius norm splits into its
leading block and the squared complex entries of the new row. -/

@[expose] public noncomputable section

namespace NHBandPoisson

variable {k n : ℕ}

theorem ginibreHermitianFrobeniusSq_lastSplit (x : HermitianMatrixCoordinates (k+1)) :
    let y := hermitianLastCoordinateSplitEquiv k x
    ginibreComplexFrobeniusSq (hermitianMatrixOfCoordinates x) =
      ginibreComplexFrobeniusSq (hermitianMatrixOfCoordinates y.2.2)+y.1^2+
        2*∑ j, ‖y.2.1 j‖^2 := by
  intro y
  have hy := hermitianLastCoordinateSplitEquiv_apply k x
  change y=_ at hy
  rw [hy,ginibreHermitianFrobeniusSq_eq_component,ginibreHermitianFrobeniusSq_eq_component]
  simp only [Fintype.sum_sum_type,ginibreHermitianTangentComponent]
  rw [Fin.sum_univ_castSucc]
  let e := hermitianLastUpperEntrySplit k
  let f (p : FlagLowerEntry (k+1)) := (Real.sqrt 2*(x.2 p).re)^2
  let g (p : FlagLowerEntry (k+1)) := (Real.sqrt 2*(x.2 p).im)^2
  rw [← e.sum_comp f,← e.sum_comp g]
  simp only [Fintype.sum_sum_type]
  change (∑ j : Fin k, (x.1 j.castSucc)^2)+(x.1 (Fin.last k))^2+
      (((∑ j : Fin k, f (hermitianLastUpperEntry j))+(∑ p : FlagLowerEntry k, f (hermitianLeadingUpperEntry p)))+
        ((∑ j : Fin k, g (hermitianLastUpperEntry j))+(∑ p : FlagLowerEntry k, g (hermitianLeadingUpperEntry p)))) =
    ((∑ j : Fin k, (x.1 j.castSucc)^2)+
      ((∑ p : FlagLowerEntry k, f (hermitianLeadingUpperEntry p))+(∑ p : FlagLowerEntry k, g (hermitianLeadingUpperEntry p))))+
    (x.1 (Fin.last k))^2+2*∑ j : Fin k, ‖x.2 (hermitianLastUpperEntry j)‖^2
  have h : (∑ j : Fin k, f (hermitianLastUpperEntry j))+(∑ j : Fin k, g (hermitianLastUpperEntry j)) =
      2*∑ j : Fin k, ‖x.2 (hermitianLastUpperEntry j)‖^2 := by
    rw [← Finset.sum_add_distrib,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    unfold f g
    rw [mul_pow,mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ)≤2),Complex.sq_norm,Complex.normSq_apply]
    ring
  rw [← h]
  ring

def ginibreFrameConstantClosureShift {rank : ℕ}
    (x : GinibreHermitianComponent rank → RingIncrements (n+1)) : HermitianMatrixCoordinates rank :=
  ginibreFrameCloseCoordinates (ginibreFrameSuccessiveClosure n rank (ginibreFrameTangentFreeCoordinates x)).1 0 -
    ginibrePositiveFrameTangentField x 0

theorem ginibreFrameConstantClosureShift_diag_zero {rank : ℕ}
    (x : GinibreHermitianComponent rank → RingIncrements (n+1)) :
    (ginibreFrameConstantClosureShift x).1 = 0 := by
  obtain ⟨c,hc,h⟩ := exists_ginibreFrameSuccessiveClosure_eq_add_constant n rank
    (ginibreFrameTangentFreeCoordinates x)
  rw [ginibreFrameAdditiveCloseCoordinates_tangent] at h
  unfold ginibreFrameConstantClosureShift
  rw [h 0,add_sub_cancel_left,hc]

set_option maxHeartbeats 4700000 in
theorem ginibreFrameConstantClosureShift_split
    (x : GinibreHermitianComponent (k+1) → RingIncrements (n+1)) :
    let y := ginibreTangentRowSplit k n x
    hermitianLastCoordinateSplitEquiv k (ginibreFrameConstantClosureShift x) =
      (0,(star (ginibreFrameTangentRowShift x),ginibreFrameConstantClosureShift
        (ginibreTangentFrozenLeadingComponents y.1))) := by
  intro y
  let E := hermitianLastCoordinateSplitAddEquiv k
  let z := ginibreTangentFrozenLeadingComponents y.1
  let c := ginibreFrameTangentRowShift x
  let a (i : Fin n) := ginibreTangentFrozenDiagonal y.1 i.castSucc
  let u := (ginibreFrameSuccessiveClosure n k (ginibreFrameTangentFreeCoordinates z)).1
  let v (i : Fin n) := star (ginibreTangentConjugateShearRow y.2 i.castSucc)
  let η := ginibreTangentConjugateShearRow y.2
  have hClose : ginibreFrameClosedTangentField x=ginibreFrameExtendClosedRow a u v :=
    ginibreFrameClosedTangentField_eq_extendFrozenRow x
  have hη : (Fin.snoc (α:=fun _ ↦ Fin k → ℂ) (fun j ↦ star (v j)) (-∑ j, star (v j)))=η := by
    simp only [v,star_star]
    exact ginibreTangentConjugateShearRow_snoc y.2
  have hC :
      E (ginibreFrameClosedTangentField x 0) =
        (2*ginibreFrameClosingRowLogDiagonal a 0,(star (η 0+c),ginibreFrameCloseCoordinates u 0)) := by
    rw [hClose,hermitianLastCoordinateSplitAddEquiv_apply]
    unfold ginibreFrameExtendClosedRow
    rw [MeasurableEquiv.apply_symm_apply,hη]
    rfl
  have hT :
      E (ginibrePositiveFrameTangentField x 0) =
        (ginibreTangentFrozenDiagonal y.1 0,(star (η 0),ginibrePositiveFrameTangentField z 0)) :=
    ginibreFrameTangentField_split_row x 0
  apply Prod.ext
  · rw [hermitianLastCoordinateSplitEquiv_apply,ginibreFrameConstantClosureShift_diag_zero]
    rfl
  · change (E (ginibreFrameConstantClosureShift x)).2 = _
    change (E (ginibreFrameClosedTangentField x 0-ginibrePositiveFrameTangentField x 0)).2=_
    rw [map_sub,hC,hT]
    apply Prod.ext
    · change star (η 0+c)-star (η 0)=star c
      rw [star_add,add_sub_cancel_left]
    · rfl

theorem ginibreFrameConstantClosureShift_frobeniusSq
    (x : GinibreHermitianComponent (k+1) → RingIncrements (n+1)) :
    let y := ginibreTangentRowSplit k n x
    ginibreComplexFrobeniusSq (hermitianMatrixOfCoordinates (ginibreFrameConstantClosureShift x)) =
      ginibreComplexFrobeniusSq (hermitianMatrixOfCoordinates
        (ginibreFrameConstantClosureShift (ginibreTangentFrozenLeadingComponents y.1)))+
      2*∑ j, ‖ginibreFrameTangentRowShift x j‖^2 := by
  intro y
  rw [ginibreHermitianFrobeniusSq_lastSplit]
  rw [ginibreFrameConstantClosureShift_split]
  simp [y]

end NHBandPoisson
