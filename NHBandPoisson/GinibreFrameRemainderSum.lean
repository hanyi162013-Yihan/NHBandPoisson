module

public import NHBandPoisson.GinibreFrameLocalRemainder

/-! The uncut local remainders sum to the exact cyclic action difference. -/

@[expose] public noncomputable section

open Matrix

namespace NHBandPoisson

variable {k L : ℕ}
local notation "M" => Matrix (Fin (k+1)) (Fin (k+1)) ℂ
local notation "X" => HermitianMatrixCoordinates (k+1)

theorem frameMassMarkedAction_eq_tangentQuadratic_add_remainders
    (H : Fin L → Mˣ) (x : Fin L → X)
    (hInc : ∀ i, (frameMassIncrement (finRotate L) H i).val=ginibreFrameTriangular (x i)) (q : ℝ) :
    frameMassMarkedAction (frameMassGram ∘ H)
        (frameMassThreePointAverage (finRotate L) (frameMassGram ∘ H)) q =
      ginibrePositiveFrameQuadratic q x +
        ∑ i, ginibreFramePairRemainder q (x i,x ((finRotate L).symm i)) := by
  let e := finRotate L
  let l (i : Fin L) := ginibreFramePairLeftDeviation (x i)
  let r (i : Fin L) := ginibreFramePairRightDeviation (x i)
  let y (i : Fin L) := hermitianMatrixOfCoordinates (x i)
  let F (i : Fin L) := ginibreFramePairAction q (x i,x (e.symm i))
  let Q (i : Fin L) := ginibreFramePairTangentModel q (x i,x (e.symm i))
  have hl (i : Fin L) : ginibrePositiveLeftGramDeviation (frameMassIncrement e H i)=l i := by
    unfold l ginibrePositiveLeftGramDeviation ginibreFramePairLeftDeviation frameMassGram
    rw [hInc i]
  have hr (i : Fin L) : ginibrePositiveRightGramDeviation (frameMassIncrement e H i)=r i := by
    unfold r ginibrePositiveRightGramDeviation ginibreFramePairRightDeviation
    rw [hInc i]
  have hLocal (i : Fin L) : F i = Real.log (frameMassIncrementAverage e H i).det.re +
      q*((frameMassIncrementAverage e H i)⁻¹.trace.re-Fintype.card (Fin (k+1))) := by
    have h := ginibrePositiveLocalAction_eq_frameMassTerm e H i q
    rw [hl,hr] at h
    exact h
  have hAction : frameMassMarkedAction (frameMassGram ∘ H)
      (frameMassThreePointAverage e (frameMassGram ∘ H)) q = ∑ i, F i := by
    rw [frameMassMarkedAction_eq_increments]
    simp only [hLocal]
  have hTrace (i : Fin L) : (l i).trace.re=(r i).trace.re := by
    rw [← hl,← hr,trace_ginibrePositiveGramDeviations]
  have hCancel : (∑ i, (l i).trace.re)-(∑ i, (r (e.symm i)).trace.re)=0 := by
    rw [Equiv.sum_comp e.symm (fun i ↦ (r i).trace.re)]
    simp only [hTrace,sub_self]
  have hY (i : Fin L) : (y i).IsHermitian := isHermitian_hermitianMatrixOfCoordinates _
  have hSq {A : M} (hA : A.IsHermitian) : (A*A).trace.re=ginibreComplexFrobeniusSq A := by
    rw [ginibreComplexFrobeniusSq_eq_trace_re,hA.eq]
  have hDiff (i : Fin L) : y i-y (e.symm i)=hermitianMatrixOfCoordinates (x i-x (e.symm i)) :=
    ((hermitianMatrixOfCoordinatesLinear (k+1)).map_sub _ _).symm
  have hModel : (∑ i, Q i) = ginibrePositiveFrameQuadratic q x := by
    have hQ (i : Fin L) : Q i =
        ((1-q)/3)*((l i).trace.re-(r (e.symm i)).trace.re+ginibreComplexFrobeniusSq (y (e.symm i))) +
          ((2*q-1)/18)*ginibreComplexFrobeniusSq (y i-y (e.symm i)) := by
      change ((1-q)/3)*((l i).trace.re-(r (e.symm i)).trace.re+
          ((y (e.symm i))*(y (e.symm i))).trace.re)+
          ((2*q-1)/18)*(((y i-y (e.symm i))*(y i-y (e.symm i))).trace.re)=_
      rw [hSq (hY _),hSq ((hY _).sub (hY _))]
    simp_rw [hQ]
    rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,
      Finset.sum_add_distrib,Finset.sum_sub_distrib,hCancel,zero_add,
      Equiv.sum_comp e.symm (fun i ↦ ginibreComplexFrobeniusSq (y i))]
    simp only [hDiff]
    rfl
  rw [hAction,← hModel]
  change (∑ i, F i) = (∑ i, Q i)+∑ i, (F i-Q i)
  rw [Finset.sum_sub_distrib]
  ring

end NHBandPoisson
