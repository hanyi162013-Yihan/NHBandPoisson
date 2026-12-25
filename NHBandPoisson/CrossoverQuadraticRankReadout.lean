module

public import NHBandPoisson.CrossoverFrozenFrameCoordinates
public import NHBandPoisson.CrossoverQuadraticStateExtend

/-! The closed coordinate array and its additive representative read
the same enlarged path, row by row. -/

@[expose] public noncomputable section

open Matrix
open scoped Matrix.Norms.Elementwise

namespace NHBandPoisson

local notation "I[" l "]" => RingIncrements (l+1)
local notation "U[" k "," l "]" => GinibreHermitianComponent k→I[l]
local notation "Y[" k "," l "]" => Fin l→HermitianMatrixCoordinates k

theorem injective_ringFreeIncrements (l : ℕ) : Function.Injective (ringFreeIncrements (n:=l)) := by
  intro x y h
  apply Subtype.ext
  funext i
  induction i using Fin.lastCases with
  | cast j => exact congrFun h j
  | last =>
    have hx : (∑ i,(x.val i))=0 := x.property
    have hy : (∑ i,(y.val i))=0 := y.property
    rw [Fin.sum_univ_castSucc] at hx hy
    have hS : (∑ i : Fin l,x.val i.castSucc)=∑ i : Fin l,y.val i.castSucc :=
      Finset.sum_congr rfl (fun j _ ↦ congrFun h j)
    rw [eq_neg_of_add_eq_zero_right hx,eq_neg_of_add_eq_zero_right hy,hS]

set_option maxHeartbeats 6300000 in
theorem ginibreFrameQuadraticReadoutEquiv_rankAssemble (k l : ℕ) (x : U[k+1,l]) :
    let f := (ginibreTangentRowSplit k l x).1
    let u := ginibreTangentFrozenLeadingComponents f
    let r := f (.inl (Fin.last k))
    let a := ringFreeIncrements r
    let y := ginibreFrameQuadraticReadoutEquiv k l u
    let η := ginibreTangentConjugateShearRow (ginibreTangentRowSplit k l x).2
    let z (i : Fin l) := star (η i.castSucc)
    ginibreFrameQuadraticReadoutEquiv (k+1) l x=ginibreFrameRankAssemble y a (ginibreFrameClosingUpperRowShift a y z) := by
  intro f u r a y η z
  let A := ginibreFrameTangentFreeCoordinates u
  have hr : ginibreFrameRankReadout (ginibreFrameTangentFreeCoordinates x)=(A,(a,z)) :=
    ginibreTangentFreeCoordinates_rankReadout_frozen x
  have hF : ginibreFrameRankAssemble A a z=ginibreFrameTangentFreeCoordinates x := by
    have h := congrArg (fun t : Y[k,l]×(Fin l→ℝ)×(Fin l→Fin k→ℂ) ↦
      ginibreFrameRankAssemble t.1 t.2.1 t.2.2) hr.symm
    exact h.trans (ginibreFrameRankAssemble_readout _)
  change (ginibreFrameSuccessiveClosure l (k+1) (ginibreFrameTangentFreeCoordinates x)).1=_
  rw [← hF,ginibreFrameSuccessiveClosure_assemble]
  rfl

set_option maxHeartbeats 7600000 in
theorem crossoverQuadraticClosedArrayState_eq_row (k l : ℕ) (u : U[k,l]) (b : I[l])
    (w : Fin l→Fin k→ℂ) :
    let x := ginibreFrameQuadraticReadoutEquiv k l u
    let a := ringFreeIncrements b
    let y := (ginibreFrameQuadraticReadoutEquiv (k+1) l).symm (ginibreFrameRankAssemble x a w)
    let E := ginibreFrameClosingRowWeight a x
    let T := crossoverGaussianBlockPrefixPath (fun i ↦ gaussianComplexMatrixRealification (E i)ᴴ)
    let p := ((crossoverClosedTangentStatePath k l u,ringIncrementPathReadout (l+1) (1/2) b),
      T (ginibreFrameFullConditionedRowSiteReadout a x w))
    let R := crossoverQuadraticStateExtend k p
    crossoverClosedTangentStatePath (k+1) l y=(R.1,crossoverPathResample l R.2) := by
  intro x a y E T p R
  let f := (ginibreTangentRowSplit k l y).1
  let u₀ := ginibreTangentFrozenLeadingComponents f
  let b₀ := f (.inl (Fin.last k))
  let x₀ := ginibreFrameQuadraticReadoutEquiv k l u₀
  let a₀ := ringFreeIncrements b₀
  let η := ginibreTangentConjugateShearRow (ginibreTangentRowSplit k l y).2
  let z (i : Fin l) := star (η i.castSucc)
  let c := ginibreFrameRowMeanShift (ginibreTangentFrozenClosingWeight f) η
  have hA : ginibreFrameRankAssemble x₀ a₀ (ginibreFrameClosingUpperRowShift a₀ x₀ z)=ginibreFrameRankAssemble x a w :=
    (ginibreFrameQuadraticReadoutEquiv_rankAssemble k l y).symm.trans
      ((ginibreFrameQuadraticReadoutEquiv (k+1) l).apply_symm_apply _)
  have hFit := congrArg (ginibreFrameRankReadout (k:=k) (n:=l)) hA
  simp only [ginibreFrameRankReadout_assemble] at hFit
  injection hFit with hX hTail
  injection hTail with hDiag hW
  have hu : u₀=u := (ginibreFrameQuadraticReadoutEquiv k l).injective hX
  have hb : b₀=b := injective_ringFreeIncrements l hDiag
  have he : ginibreTangentFrozenClosingWeight f=E := by
    change ginibreFrameClosingRowWeight a₀ x₀=ginibreFrameClosingRowWeight a x
    rw [hDiag,hX]
  have hField := ginibreFrameClosedTangentField_eq_extendFrozenRow y
  change ginibreFrameCloseCoordinates (ginibreFrameQuadraticReadoutEquiv (k+1) l y)=
    ginibreFrameExtendClosedRow a₀ x₀ z at hField
  rw [(ginibreFrameQuadraticReadoutEquiv (k+1) l).apply_symm_apply] at hField
  have hRow (i : Fin (l+1)) (j : Fin k) :
      star ((η i+c) j)=ginibreFrameClosedShearRow a x w (i,j) := by
    let e := hermitianLastCoordinateSplitEquiv k
    have h := congrArg (fun v : Fin (l+1)→HermitianMatrixCoordinates (k+1) ↦ (e (v i)).2.1 j) hField
    change ginibreFrameClosedShearRow a x w (i,j)=(e (ginibreFrameExtendClosedRow a₀ x₀ z i)).2.1 j at h
    unfold ginibreFrameExtendClosedRow at h
    rw [e.apply_symm_apply] at h
    refine Eq.trans ?_ h.symm
    let ζ := Fin.snoc (α:=fun _ ↦ Fin k→ℂ) (fun t : Fin l ↦ star (z t)) (-∑ t : Fin l,star (z t))
    have hZ : ζ=η := by
      have hFree (t : Fin l) : star (z t)=η t.castSucc := star_star _
      funext s
      induction s using Fin.lastCases with
      | cast t => exact (Fin.snoc_castSucc (α:=fun _ ↦ Fin k→ℂ) _ _ _).trans (hFree t)
      | last =>
        have hSum := sum_ginibreTangentConjugateShearRow ((ginibreTangentRowSplit k l y).2)
        rw [Fin.sum_univ_castSucc] at hSum
        unfold ζ
        rw [Fin.snoc_last]
        simp_rw [hFree]
        exact (eq_neg_of_add_eq_zero_right hSum).symm
    change _=star ((ζ i+ginibreFrameRowMeanShift (ginibreFrameClosingRowWeight a₀ x₀) ζ) j)
    rw [hZ]
    rfl
  have hRead : ginibreSiteComplexRealification (fun i j ↦ star ((η i+c) j))=
      ginibreFrameFullConditionedRowSiteReadout a x w := by
    rw [ginibreFrameFullConditionedRowSiteReadout_closedShearRow]
    congr 1
    funext i j
    exact hRow i j
  have h := crossoverClosedTangentStatePath_succ_eq_resample k l y
  dsimp only at h
  change crossoverClosedTangentStatePath (k+1) l y=(
    (crossoverQuadraticStateExtend k ((crossoverClosedTangentStatePath k l u₀,
      ringIncrementPathReadout (l+1) (1/2) b₀),
      crossoverGaussianBlockPrefixPath (fun i ↦ gaussianComplexMatrixRealification (ginibreTangentFrozenClosingWeight f i)ᴴ)
        (ginibreSiteComplexRealification (fun i j ↦ star ((η i+c) j))))).1,
    crossoverPathResample l (crossoverQuadraticStateExtend k ((crossoverClosedTangentStatePath k l u₀,
      ringIncrementPathReadout (l+1) (1/2) b₀),
      crossoverGaussianBlockPrefixPath (fun i ↦ gaussianComplexMatrixRealification (ginibreTangentFrozenClosingWeight f i)ᴴ)
        (ginibreSiteComplexRealification (fun i j ↦ star ((η i+c) j))))).2) at h
  rwa [hu,hb,he,hRead] at h

end NHBandPoisson
