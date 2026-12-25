module

public import NHBandPoisson.GinibreTensorVolterra
public import NHBandPoisson.GinibreFramePrefixDeviation
public import NHBandPoisson.GinibreFrameQuadraticTransferTail

/-! The one-interval transfer maximum controls both the actual frame
prefix and its inverse, uniformly in the number of sites. -/

@[expose] public noncomputable section

open Matrix
open scoped Matrix.Norms.Elementwise BigOperators

namespace NHBandPoisson

local notation "U[" k "," n "]" => (GinibreHermitianComponent (k+1) → RingIncrements (n+1))

theorem ginibreFrameActualPrefixDeviation_le_exp_transfer {k n : ℕ} (x : U[k,n]) :
    ginibreFrameActualPrefixDeviation x≤2*Real.exp (ginibreFrameTangentDisjointTransferLog 1 x) := by
  let d := ginibreFrameTangentDisjointTransferLog 1 x
  let g (i : Fin (n+1)) := ginibreFrameTriangularUnit (ginibreFrameClosedTangentField x i)
  have hd : 0≤d := ginibreFrameClosedDisjointTransferLog_nonneg _ _
  have hSize (i : Fin (n+1)) :
      ginibreMatrixTransferSize (ginibreFrameActualTangentPrefix x i).val≤Real.exp d := by
    by_cases hi : i.val=0
    · have e : i=0 := Fin.ext hi
      subst i
      rw [← ginibreTransferPrefix_eq_actualTangentPrefix x,ginibreTransferPrefix,
        show (0:Fin (n+1)).castSucc=0 by rfl,ginibreTransferBetweenCuts_self,Units.val_one]
      apply (show ginibreMatrixTransferSize (1:Matrix (Fin (k+1)) (Fin (k+1)) ℂ)≤1 from ?_).trans
        (Real.one_le_exp_iff.mpr hd)
      unfold ginibreMatrixTransferSize
      simp only [inv_one,max_le_iff,le_refl,true_and,and_self]
      exact norm_matrix_one_entrywise_le
    · let s : GinibreLineInterval (n+1) := ⟨(0,i.castSucc),Nat.pos_of_ne_zero hi⟩
      have hs : ({s}:Finset (GinibreLineInterval (n+1)))∈ginibreDisjointLineIntervalFamilies (n+1) 1 :=
        mem_ginibreDisjointLineIntervalFamilies.mpr ⟨by simp,by simp⟩
      have h := sum_le_ginibreDisjointIntervalSumMaximum (ginibreFrameTangentIntervalTransferLog x) {s} hs
      rw [Finset.sum_singleton] at h
      apply (Real.log_le_iff_le_exp (ginibreMatrixTransferSize_pos _)).mp
      rw [← ginibreTransferPrefix_eq_actualTangentPrefix x]
      exact h
  have hOne : 1≤Real.exp d := Real.one_le_exp_iff.mpr hd
  apply ginibreFrameActualPrefixDeviation_le x (by positivity)
  · intro i a b
    rw [Matrix.sub_apply]
    have hE := (Matrix.norm_entry_le_entrywise_sup_norm (ginibreFrameActualTangentPrefix x i).val (i:=a) (j:=b))
    have hBound := hE.trans (((le_max_left _ _).trans (le_max_right _ _)).trans (hSize i))
    have hDiag : ‖(1:Matrix (Fin (k+1)) (Fin (k+1)) ℂ) a b‖≤1 := by
      by_cases h : a=b <;> simp [Matrix.one_apply,h]
    exact (norm_sub_le _ _).trans (by linarith only [hBound,hDiag,hOne])
  · intro i a b
    rw [Matrix.sub_apply,ginibreFrameMatrixUnits_inv_val]
    have hE := Matrix.norm_entry_le_entrywise_sup_norm (ginibreFrameActualTangentPrefix x i).val⁻¹
      (i:=a) (j:=b)
    have hBound := hE.trans (((le_max_right _ _).trans (le_max_right _ _)).trans (hSize i))
    have hDiag : ‖(1:Matrix (Fin (k+1)) (Fin (k+1)) ℂ) a b‖≤1 := by
      by_cases h : a=b <;> simp [Matrix.one_apply,h]
    exact (norm_sub_le _ _).trans (by linarith only [hBound,hDiag,hOne])

end NHBandPoisson
