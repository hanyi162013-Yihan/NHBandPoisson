module

public import NHBandPoisson.GinibreFrameClosedTransfer
public import NHBandPoisson.GinibreFrameTransferRankRecursion

/-! The actual closed transfer over disjoint intervals satisfies a rank
recursion in the two Gaussian observables of the hierarchical law. -/

@[expose] public noncomputable section

open Matrix
open scoped InnerProductSpace Matrix.Norms.Elementwise

namespace NHBandPoisson

variable {n k : ℕ}
local notation "I" => Fin k
local notation "J" => Fin (n+1)
local notation "X" => HermitianMatrixCoordinates k
local notation "T" => GinibreLineInterval (n+1)

private theorem ginibreMatrixTransferSize_rankZero (A : Matrix (Fin 0) (Fin 0) ℂ) :
    ginibreMatrixTransferSize A=1 := by
  have hA : A=0 := Subsingleton.elim _ _
  simp [ginibreMatrixTransferSize,hA]

@[simp] theorem ginibreFrameClosedDisjointTransferLog_rankZero (j : ℕ)
    (x : Fin n → HermitianMatrixCoordinates 0) : ginibreFrameClosedDisjointTransferLog j x=0 := by
  unfold ginibreFrameClosedDisjointTransferLog ginibreDisjointIntervalSumMaximum
  refine Finset.sup'_eq_of_forall _ _ (fun s _ ↦ ?_)
  simp only [ginibreFrameClosedIntervalTransferLog,ginibreFrameIntervalTransferLog,
    ginibreMatrixTransferSize_rankZero,Real.log_one,Finset.sum_const_zero]

theorem ginibreLineIntervalScalarCoordinates_logDiag (a : Fin n → ℝ) :
    ginibreLineIntervalScalarCoordinates (ginibreFrameClosingRowLogDiagonal a) =
      (1/2:ℝ) • ginibreScalarDiagonalSiteReadout a := by
  ext ⟨i,j⟩
  change ginibreFrameClosingRowLogDiagonal a i =
    (1/2:ℝ)*Fin.snoc (α:=fun _ ↦ ℝ) a (-∑ l, a l) i
  unfold ginibreFrameClosingRowLogDiagonal
  refine Fin.lastCases ?_ (fun b ↦ ?_) i
  · rw [Fin.snoc_last,Fin.snoc_last,mul_neg,Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl (fun l _ ↦ by ring)
  · rw [Fin.snoc_castSucc,Fin.snoc_castSucc]
    ring

private theorem two_mul_logDiagSupport_le (a : Fin n → ℝ) (j : ℕ) :
    2*ginibreLinearSupport (ginibreDisjointIntervalVectors
      (fun _ : J ↦ ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))) (ginibreCutIntervals (n+1)) j)
      (ginibreLineIntervalScalarCoordinates (ginibreFrameClosingRowLogDiagonal a))≤
      ginibreScalarDiagonalIntervalSupport j a := by
  let B (_ : J) := ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))
  let A := ginibreDisjointIntervalVectors B (ginibreCutIntervals (n+1)) j
  let y := ginibreScalarDiagonalSiteReadout a
  have hA := ginibreDisjointIntervalVectors_nonempty B (ginibreCutIntervals (n+1)) j
  rw [ginibreLineIntervalScalarCoordinates_logDiag]
  change 2*ginibreLinearSupport A ((1/2:ℝ) • y)≤ginibreLinearSupport A y
  suffices ginibreLinearSupport A ((1/2:ℝ) • y)≤(1/2:ℝ)*ginibreLinearSupport A y by linarith
  apply csSup_le (hA.image _)
  rintro _ ⟨z,hz,rfl⟩
  change ⟪(1/2:ℝ) • y,z⟫_ℝ≤_
  rw [real_inner_smul_left]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact le_csSup (bddAbove_ginibreLinearSupport_values (fun z hz ↦
    norm_le_of_mem_ginibreDisjointIntervalVectors B (ginibreCutIntervals (n+1)) j hz) y)
      (Set.mem_image_of_mem _ hz)

private theorem ginibreScalarDiagonalIntervalSupport_nonneg (a : Fin n → ℝ) (j : ℕ) :
    0≤ginibreScalarDiagonalIntervalSupport j a := by
  simpa only [ginibreScalarDiagonalIntervalSupport,Finset.sum_empty] using sum_abs_ginibreScalarCutIntervalSum_le_support
    (ginibreScalarDiagonalSiteReadout a) ∅ j (by simp) (by simp) (by simp)

theorem ginibreFrameClosedDisjointTransferLog_assemble_le (x : Fin n → X)
    (a : Fin n → ℝ) (w : Fin n → I → ℂ) (j : ℕ) :
    ginibreFrameClosedDisjointTransferLog j (ginibreFrameRankAssemble x a w)≤
      2*ginibreFrameClosedDisjointTransferLog j x+ginibreScalarDiagonalIntervalSupport j a+
        ((k+1:ℝ)*Real.sqrt (k:ℝ))*
          ginibreFrameFrozenIntervalSupport a x j (ginibreFrameFullConditionedRowSiteReadout a x w) := by
  let B (i : J) := ginibreFrameTriangularUnit (ginibreFrameCloseCoordinates x i)
  let d := ginibreFrameClosingRowLogDiagonal a
  let η (i : J) (b : I) := star (ginibreFrameClosedShearRow a x w (i,b))
  have hEq : ginibreFrameClosedIntervalTransferLog (ginibreFrameRankAssemble x a w) =
      ginibreFrameRowIntervalTransferLog B d η := funext (ginibreFrameClosedIntervalTransferLog_assemble a x w)
  by_cases hk : 0<k
  · have h := ginibreFrameDisjointIntervalTransferRankRecursion hk B d η j
    dsimp only at h
    have hZ : (fun i ↦ star (η i))=(fun i b ↦ ginibreFrameClosedShearRow a x w (i,b)) := by
      funext i b
      exact star_star _
    rw [hZ,← ginibreFrameFullConditionedRowSiteReadout_closedShearRow] at h
    unfold ginibreFrameClosedDisjointTransferLog
    rw [hEq]
    refine h.trans ?_
    exact add_le_add (add_le_add le_rfl (two_mul_logDiagSupport_le a j)) le_rfl
  · obtain rfl : k=0 := Nat.eq_zero_of_not_pos hk
    simp only [ginibreFrameClosedDisjointTransferLog_rankZero,mul_zero,zero_mul,zero_add,
      Nat.cast_zero,Real.sqrt_zero,add_zero]
    unfold ginibreFrameClosedDisjointTransferLog
    rw [hEq]
    apply Finset.sup'_le
    intro ss hss
    let Y := ginibreLineIntervalScalarCoordinates d
    have h (s : T) :
        ginibreFrameRowIntervalTransferLog B d η s≤ginibreCutIntervalExcursion Y (ginibreLineIntervalSites s) := by
      unfold ginibreFrameRowIntervalTransferLog
      rw [ginibreFrameRow_lineIntervalProduct]
      let u : Fin 0 → ℂ := (∑ i∈ginibreLineIntervalSites s, η i ᵥ* ginibreFrameRowPrefixWeight B d i) ᵥ*
        ginibreFrameRowPrefixWeightInverse B d (ginibreLineIntervalLeftSite s)
      let m := ∑ i, ginibreIntervalSlice d s.val.1.val s.val.2.val (Nat.le_of_lt_succ s.val.2.isLt) i
      have hu : u=0 := Subsingleton.elim _ _
      have hBound := ginibreFrameRow_transferSize_le (ginibreLineIntervalProduct B s) m u
      rw [ginibreMatrixTransferSize_rankZero,hu,norm_zero,mul_zero,add_zero,mul_one,one_mul] at hBound
      refine (Real.log_le_log (ginibreMatrixTransferSize_pos _) hBound).trans ?_
      rw [Real.log_exp]
      exact abs_sum_ginibreLineIntervalSlice_le_excursion d s le_rfl
    obtain ⟨hInj,hCard,hMem,hDisj⟩ := ginibreDisjointLineIntervalFamilies_sites hss
    have hSum := sum_ginibreCutIntervalExcursion_le_support Y (ss.image ginibreLineIntervalSites)
      j hCard hMem hDisj
    rw [Finset.sum_image hInj] at hSum
    refine (Finset.sum_le_sum (fun s _ ↦ h s)).trans (hSum.trans ?_)
    have hDiag := two_mul_logDiagSupport_le a j
    have hn := ginibreScalarDiagonalIntervalSupport_nonneg a j
    change _≤ginibreScalarDiagonalIntervalSupport j a
    linarith only [hDiag,hn]

end NHBandPoisson
