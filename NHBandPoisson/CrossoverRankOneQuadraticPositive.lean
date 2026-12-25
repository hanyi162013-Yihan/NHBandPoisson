module

public import NHBandPoisson.CrossoverQuadraticFrameMeasure
public import NHBandPoisson.CrossoverRankOneHaarWeight

/-! In rank one the positive quadratic frame is just the pinned
additive bridge. There is no triangular closure correction. -/

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal

namespace NHBandPoisson

variable {l : ℕ}
local notation "X" => Fin l→HermitianMatrixCoordinates 1
local notation "U" => GinibreHermitianComponent 1→RingIncrements (l+1)

theorem ginibreFrameSuccessiveClosure_rankOne (x : X) :
    (ginibreFrameSuccessiveClosure l 1 x).1=x := by
  let p := ginibreFrameRankReadout (k:=0) x
  change ginibreFrameRankAssemble p.1 p.2.1 (ginibreFrameClosingUpperRowShift p.2.1 p.1 p.2.2)=x
  have h : ginibreFrameClosingUpperRowShift p.2.1 p.1 p.2.2=p.2.2 := Subsingleton.elim _ _
  rw [h]
  exact ginibreFrameRankAssemble_readout x

theorem ginibreFrameCloseCoordinates_rankOne_eq_additive (x : X) :
    ginibreFrameCloseCoordinates x=ginibreFrameAdditiveCloseCoordinates x := by
  let _ := isEmpty_flagLowerEntry_one
  have hDiag (j : Fin 1) : (∑ i : Fin (l+1),(ginibreFrameCloseCoordinates x i).1 j)=0 :=
    ginibreFrameCloseCoordinates_diag_sum_zero x j
  funext i
  induction i using Fin.lastCases with
  | cast i => simp only [ginibreFrameCloseCoordinates,ginibreFrameAdditiveCloseCoordinates,Fin.snoc_castSucc]
  | last =>
    apply Prod.ext
    · funext j
      have h := hDiag j
      rw [Fin.sum_univ_castSucc] at h
      have hCast (i : Fin l) : ginibreFrameCloseCoordinates x i.castSucc=x i := by
        simp only [ginibreFrameCloseCoordinates,Fin.snoc_castSucc]
      simp_rw [hCast] at h
      rw [ginibreFrameAdditiveCloseCoordinates,Fin.snoc_last]
      change (ginibreFrameCloseCoordinates x (Fin.last l)).1 j=-((∑ i,x i).1 j)
      have hSum : (∑ i,x i).1=∑ i,(x i).1 :=
        map_sum (LinearMap.fst ℝ (Fin 1→ℝ) (FlagLowerEntry 1→ℂ)) _ _
      rw [hSum,Finset.sum_apply]
      exact eq_neg_of_add_eq_zero_right h
    · exact Subsingleton.elim _ _

theorem ginibreFrameQuadraticTangentMeasure_rankOne (q W : ℝ) :
    ginibreFrameQuadraticTangentMeasure 0 l q W=ginibrePositiveFrameTangentGaussian 1 l q W := by
  let _ := isEmpty_flagLowerEntry_one
  have hField (x : U) : ginibreFrameClosedTangentField x=ginibrePositiveFrameTangentField x := by
    unfold ginibreFrameClosedTangentField
    rw [ginibreFrameSuccessiveClosure_rankOne,ginibreFrameCloseCoordinates_rankOne_eq_additive,
      ginibreFrameAdditiveCloseCoordinates_tangent]
  have hQ (x : U) : ginibreFrameQuadraticLikelihood q W x=1 := by
    unfold ginibreFrameQuadraticLikelihood ginibreFrameDiagonalJacobian
    rw [ginibreFrameQuadraticClosureCost_eq,hField]
    simp
  have hD : (fun x : U ↦ ENNReal.ofReal (ginibreFrameQuadraticLikelihood q W x))=fun _ ↦ 1 := by
    funext x
    rw [hQ,ENNReal.ofReal_one]
  rw [ginibreFrameQuadraticTangentMeasure,hD]
  exact withDensity_one

end NHBandPoisson
