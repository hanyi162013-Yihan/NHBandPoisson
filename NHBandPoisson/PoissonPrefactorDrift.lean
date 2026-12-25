module

public import NHBandPoisson.PoissonPrefactorAll

/-! Appendix B.4, the derivative along a whole segment in one branch.
With a fixed depth R, at most 2(R+1) bonds require the coarse bound.
The derivative here is taken before any factor 1/W enters the translation. -/

@[expose] public noncomputable section

open MeasureTheory Metric Set Filter
open scoped ENNReal Matrix

namespace NHBandPoisson

variable {W n : ℕ}


/-- A local log-score bound beyond R implies an unscaled drift estimate.
The two possible orientations of the segment have the same drift. -/
theorem probe_branch_drift_sum (k R : ℕ) (r j : Fin (n+2)) (b : Bool) {q δ : ℝ}
    (hδ : 0 < δ) (hq : q ∈ Icc 0 (1-δ)) (hw : 12 ≤ δ*((k:ℝ)+2)) (y : Fin (n+1) → ℝ)
    (hs : ∀ e, R ≤ growingDensityPinBondDepth r e →
      |growingDensityPinnedBranchLogScore (k+2) r b q y e| ≤ 1/32) :
    |(∑ e, probeRatioDirection r j e * growingDensityPinnedBranchPrefactorScore k r b q e y) -
      (openBlockDistance r j:ℝ)/2| ≤ (openBlockDistance r j:ℝ)/32 + 42*((R:ℝ)+1) := by
  let d := openBlockDistance r j
  let e : Fin d → Fin (n+1) := probeSegment r j rfl
  let σ := probeSegmentSign r j
  let S (i : Fin d) := growingDensityPinnedBranchPrefactorScore k r b q (e i) y
  have hσ : |σ|=1 := by unfold σ probeSegmentSign; split <;> simp
  have hσ' : σ*σ=1 := by unfold σ probeSegmentSign; split <;> simp
  have hpoint (i : Fin d) :
      |S i - σ/2| ≤ 1/32 + (if pathBondDepth i < R+1 then 21 else 0) := by
    by_cases h : pathBondDepth i < R+1
    · rw [ite_eq_left h]
      have h1 : |S i| ≤ 20 := abs_growingDensityPartialDeriv_log_pinnedBranchPrefactor_le
        (by omega : 2≤k+2) r b hq.1 hδ hq.2 (by exact_mod_cast hw) y (e i)
      apply (abs_sub _ _).trans
      rw [abs_div,hσ]
      norm_num
      linarith only [h1]
    have hdep : R+1 ≤ growingDensityPinBondDepth r (e i) :=
      (le_of_not_gt h).trans (probeSegment_depth r j rfl i)
    have hl : (e i).succ ≠ r := by
      intro h'
      have hv := congrArg Fin.val h'
      simp only [Fin.val_succ] at hv
      unfold growingDensityPinBondDepth at hdep
      omega
    have hr : (e i).castSucc ≠ r := by
      intro h'
      have hv := congrArg Fin.val h'
      simp only [Fin.val_castSucc] at hv
      unfold growingDensityPinBondDepth at hdep
      omega
    rw [ite_eq_right h,add_zero]
    change |growingDensityPinnedBranchPrefactorScore k r b q (e i) y - probeSegmentSign r j/2| ≤ _
    rw [← probe_massSlope_segment r j rfl i,probe_branch_score_off k r b hδ hq hw _ hl hr y]
    unfold e
    rw [add_sub_cancel_left]
    exact hs (e i) (Nat.le_of_succ_le hdep)
  rw [probeSegment_sum r j rfl]
  have he : σ*(∑ i,S i) - (d:ℝ)/2 = σ * ∑ i, (S i - σ/2) := by
    rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    linear_combination (d:ℝ)/2 * hσ'
  change |σ*(∑ i,S i) - (d:ℝ)/2| ≤ _
  rw [he,abs_mul,hσ,one_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ ↦ hpoint i).trans ?_)
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  have h1 := probe_shallow_sum d (R+1) (by norm_num : (0:ℝ)≤21)
  push_cast at h1
  change _ ≤ (d:ℝ)/32 + 42*((R:ℝ)+1)
  linarith only [h1]

/-- The actual log derivative, including the mass factor at the pin. -/
theorem probe_branch_drift (k R : ℕ) (r j : Fin (n+2)) (b : Bool) {q δ : ℝ}
    (hδ : 0 < δ) (hq : q ∈ Icc 0 (1-δ)) (hw : 12 ≤ δ*((k:ℝ)+2)) (y : Fin (n+1) → ℝ)
    (hs : ∀ e, R ≤ growingDensityPinBondDepth r e →
      |growingDensityPinnedBranchLogScore (k+2) r b q y e| ≤ 1/32) :
    ∃ a : ℝ, HasDerivAt (fun t : ℝ ↦ Real.log
      (growingDensityPinnedBranchPrefactor (k+2) r b q (y + t • probeRatioDirection r j))) a 0 ∧
      |a - (openBlockDistance r j:ℝ)/2| ≤ (openBlockDistance r j:ℝ)/32 + 42*((R:ℝ)+1) := by
  have hF (v) : DifferentiableAt ℝ
      (fun x ↦ Real.log (growingDensityPinnedBranchPrefactor (k+2) r b q x)) v :=
    (probe_branch_diff r b q v).log
      (growingDensityPinnedBranchPrefactor_pos (by omega : 2≤k+2) r b hq.1 hδ hq.2
        (by exact_mod_cast hw) v).ne'
  refine ⟨_,?_,probe_branch_drift_sum k R r j b hδ hq hw y hs⟩
  simpa only [zero_smul,add_zero,growingDensityPinnedBranchPrefactorScore] using
    probe_line_deriv y (probeRatioDirection r j) 0 (hF _)


end NHBandPoisson

