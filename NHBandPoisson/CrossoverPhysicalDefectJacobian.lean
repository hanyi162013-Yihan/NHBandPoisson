module

public import NHBandPoisson.CrossoverDefectIntervalTransfer
public import NHBandPoisson.CrossoverPositiveDefectRetainedField
public import NHBandPoisson.GinibreFrameMassJacobian

/-! The physical frame Jacobian on a defect sector is controlled by
disjoint transfers of the retained chain and the sum of deleted-site costs. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators Matrix.Norms.L2Operator

namespace NHBandPoisson

variable {l k : ℕ}
local notation "J" => Fin (l+1)
local notation "X" => HermitianMatrixCoordinates (k+1)
local notation "M" => Matrix (Fin (k+1)) (Fin (k+1)) ℂ

open scoped Matrix.Norms.Elementwise in
private theorem ginibreMatrixTransferSize_le_of_entrywise {A : M} {v : ℝ} (hv : 1 ≤ v)
    (h : ∀ i j, ‖A i j‖ ≤ v) (hi : ∀ i j, ‖A⁻¹ i j‖ ≤ v) :
    ginibreMatrixTransferSize A ≤ v := by
  have hv₀ : 0 ≤ v := zero_le_one.trans hv
  exact max_le hv (max_le ((Matrix.norm_le_iff hv₀).mpr h) ((Matrix.norm_le_iff hv₀).mpr hi))

open scoped Matrix.Norms.Elementwise in
private theorem norm_entry_le_ginibreMatrixTransferSize (A : M) (i j : Fin (k+1)) :
    ‖A i j‖ ≤ ginibreMatrixTransferSize A ∧
      ‖A⁻¹ i j‖ ≤ ginibreMatrixTransferSize A := by
  exact ⟨(Matrix.norm_entry_le_entrywise_sup_norm _).trans
    ((le_max_left _ _).trans (le_max_right _ _)),
    (Matrix.norm_entry_le_entrywise_sup_norm _).trans
      ((le_max_right _ _).trans (le_max_right _ _))⟩

theorem ginibreFrameTriangularPrefix_eq_cutTransfer
    (x : J → X) (i : J) :
    ginibreFrameTriangularPrefix x i =
      ginibreTransferBetweenCuts (fun j => ginibreFrameTriangularUnit (x j)) 0 i.castSucc := by
  unfold ginibreFrameTriangularPrefix ginibreTransferBetweenCuts
  exact congrArg (fun y => (List.ofFn y).prod) (ginibreIntervalSlice_zero_eq_prefix _ i).symm

set_option maxHeartbeats 4200000 in
theorem norm_ginibreFramePhysicalJacobian_le_positive_defect_transfer
    (x : GinibreHermitianComponent (k+1) → RingIncrements (l+1)) (D : Finset J) :
    let Y := ginibreFrameClosedTangentField x
    let R := crossoverPositiveClippedCoordinates Y D
    let H := crossoverOpenFrameDisjointTransferLog (D.card+1) R
    let c := ∑ i ∈ D, (1+crossoverPositiveDefectSiteCost (Y i)/schurScalarCoercivityConstant)
    let v := (k+1:ℝ)*Real.exp (2*D.card*Real.log (k+1:ℝ)+c/2+H)
    ‖ginibreFramePhysicalJacobian x‖ ≤ ((k+1).factorial:ℝ)*(v^4)^(k+1) := by
  intro Y R H c v
  let g (i : J) := ginibreFrameTriangularUnit (Y i)
  let h (i : J) := ginibreFrameTriangularUnit (R i)
  let cost (i : J) := (1+crossoverPositiveDefectSiteCost (Y i)/schurScalarCoercivityConstant)/2
  have hc (i : J) : 0 ≤ cost i := by
    unfold cost
    exact div_nonneg (add_nonneg zero_le_one (div_nonneg (crossoverPositiveDefectSiteCost_nonneg _)
      schurScalarCoercivityConstant_pos.le)) (by norm_num)
  have hSame (i : J) (hi : i ∉ D) : g i = h i := by
    simp only [g,h,R,crossoverPositiveClippedCoordinates,ite_eq_right hi]
  have hSite (i : J) (_hi : i ∈ D) :
      Real.log (ginibreMatrixTransferSize (g i).val) ≤ cost i := by
    apply (Real.log_le_iff_le_exp (ginibreMatrixTransferSize_pos _)).mpr
    have hp := ginibreFrameTriangular_norms_le_exp_positiveDefectSiteCost (Y i)
    apply ginibreMatrixTransferSize_le_of_entrywise (Real.one_le_exp_iff.mpr (hc i))
    · intro a b
      exact (norm_entry_le_ginibreL2OperatorNorm _ a b).trans hp.1
    · intro a b
      exact (norm_entry_le_ginibreL2OperatorNorm _ a b).trans hp.2
  have hPrefix (i : J) : ginibreMatrixTransferSize (ginibreFrameAnchoredPrefix x i) ≤
      Real.exp (2*D.card*Real.log (k+1:ℝ)+c/2+H) := by
    have hi : (0 : Fin (l+2)) ≤ i.castSucc := Fin.zero_le _
    obtain ⟨S,hSC,hSD,_,hBound⟩ := crossoverDefectIntervalTransfer_exists_disjoint
      g h D cost hSame hSite hi
    let B := D ∩ ginibreCutInterval (l+1) 0 i.val
    have hSub : B ⊆ D := Finset.inter_subset_left
    have hCard : B.card ≤ D.card := Finset.card_le_card hSub
    have hLog := Real.log_nonneg (show (1:ℝ) ≤ k+1 by linarith only [Nat.cast_nonneg (α:=ℝ) k])
    have hL : 2*(B.card:ℝ)*Real.log (k+1:ℝ) ≤ 2*(D.card:ℝ)*Real.log (k+1:ℝ) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by exact_mod_cast hCard) (by norm_num)) hLog
    have hC : (∑ j ∈ B,cost j) ≤ c/2 := by
      refine (Finset.sum_le_sum_of_subset_of_nonneg hSub (fun j _ _ => hc j)).trans_eq ?_
      unfold cost c
      rw [Finset.sum_div]
    have hF : ∑ s ∈ S, ginibreFrameIntervalTransferLog h s ≤ H := by
      exact sum_le_ginibreDisjointIntervalSumMaximum (crossoverOpenFrameIntervalTransferLog R) S
        (mem_ginibreDisjointLineIntervalFamilies.mpr
          ⟨hSC.trans (Nat.add_le_add_right hCard _),hSD⟩)
    have he : ginibreFrameAnchoredPrefix x i = (ginibreTransferBetweenCuts g 0 i.castSucc).val := by
      change (ginibreFrameTriangularPrefix Y i).val = _
      rw [ginibreFrameTriangularPrefix_eq_cutTransfer]
    rw [he]
    apply (Real.log_le_iff_le_exp (ginibreMatrixTransferSize_pos _)).mp
    exact hBound.trans (add_le_add (add_le_add hL hC) hF)
  have hNorm (i : J) : ‖ginibreFrameAnchoredPrefix x i‖ ≤ v ∧
      ‖(ginibreFrameAnchoredPrefix x i)⁻¹‖ ≤ v := by
    constructor
    · have hn := norm_ginibreL2Operator_le_card_mul_entry (ginibreFrameAnchoredPrefix x i)
        (Real.exp_nonneg _) (fun a b => (norm_entry_le_ginibreMatrixTransferSize _ a b).1.trans (hPrefix i))
      simpa only [v,Nat.cast_succ] using hn
    · have hn := norm_ginibreL2Operator_le_card_mul_entry (ginibreFrameAnchoredPrefix x i)⁻¹
        (Real.exp_nonneg _) (fun a b => (norm_entry_le_ginibreMatrixTransferSize _ a b).2.trans (hPrefix i))
      simpa only [v,Nat.cast_succ] using hn
  have hv : 0 ≤ v := by unfold v; positivity
  have h := norm_det_ginibreMassNormalizedFrame_inverseMean_le l (ginibreFrameAnchoredPrefix x)
    (fun i => (ginibreFrameActualTangentPrefix x i).isUnit) hv
    (fun i => (hNorm i).1) (fun i => (hNorm i).2)
  simpa only [Fintype.card_fin,ginibreFramePhysicalJacobian,ginibreFramePhysicalPrefix] using h

end NHBandPoisson
