module

public import NHBandPoisson.PoissonPrefactorBranchMix

/-! Appendix B.4. An arbitrary bulk accuracy for the branch score
contributes the same accuracy per bond. The two short end layers add
a constant independent of the displacement and bandwidth. -/

@[expose] public noncomputable section

open MeasureTheory Metric Set Filter
open scoped ENNReal Matrix

namespace NHBandPoisson

variable {W n : ℕ}


/-- A local log-score bound beyond R implies an unscaled drift estimate.
The two possible orientations of the segment have the same drift. -/
theorem probe_branch_drift_sum_tolerance (k R : ℕ) (r j : Fin (n+2)) (b : Bool) {q δ ε : ℝ}
    (hδ : 0 < δ) (hε : 0 < ε) (hq : q ∈ Icc 0 (1-δ)) (hw : 12 ≤ δ*((k:ℝ)+2)) (y : Fin (n+1) → ℝ)
    (hs : ∀ e, R ≤ growingDensityPinBondDepth r e →
      |growingDensityPinnedBranchLogScore (k+2) r b q y e| ≤ ε) :
    |(∑ e, probeRatioDirection r j e * growingDensityPinnedBranchPrefactorScore k r b q e y) -
      (openBlockDistance r j:ℝ)/2| ≤ ε * (openBlockDistance r j:ℝ) + 42*((R:ℝ)+1) := by
  let d := openBlockDistance r j
  let e : Fin d → Fin (n+1) := probeSegment r j rfl
  let σ := probeSegmentSign r j
  let S (i : Fin d) := growingDensityPinnedBranchPrefactorScore k r b q (e i) y
  have hσ : |σ|=1 := by unfold σ probeSegmentSign; split <;> simp
  have hσ' : σ*σ=1 := by unfold σ probeSegmentSign; split <;> simp
  have hpoint (i : Fin d) :
      |S i - σ/2| ≤ ε + (if pathBondDepth i < R+1 then 21 else 0) := by
    by_cases h : pathBondDepth i < R+1
    · rw [ite_eq_left h]
      have h1 : |S i| ≤ 20 := abs_growingDensityPartialDeriv_log_pinnedBranchPrefactor_le
        (by omega : 2≤k+2) r b hq.1 hδ hq.2 (by exact_mod_cast hw) y (e i)
      apply (abs_sub _ _).trans
      rw [abs_div,hσ]
      norm_num
      linarith only [h1,hε]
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
  change _ ≤ ε * (d:ℝ) + 42*((R:ℝ)+1)
  linarith only [h1]

/-- The actual log derivative, including the mass factor at the pin. -/
theorem probe_branch_drift_tolerance (k R : ℕ) (r j : Fin (n+2)) (b : Bool) {q δ ε : ℝ}
    (hδ : 0 < δ) (hε : 0 < ε) (hq : q ∈ Icc 0 (1-δ)) (hw : 12 ≤ δ*((k:ℝ)+2)) (y : Fin (n+1) → ℝ)
    (hs : ∀ e, R ≤ growingDensityPinBondDepth r e →
      |growingDensityPinnedBranchLogScore (k+2) r b q y e| ≤ ε) :
    ∃ a : ℝ, HasDerivAt (fun t : ℝ ↦ Real.log
      (growingDensityPinnedBranchPrefactor (k+2) r b q (y + t • probeRatioDirection r j))) a 0 ∧
      |a - (openBlockDistance r j:ℝ)/2| ≤ ε * (openBlockDistance r j:ℝ) + 42*((R:ℝ)+1) := by
  have hF (v) : DifferentiableAt ℝ
      (fun x ↦ Real.log (growingDensityPinnedBranchPrefactor (k+2) r b q x)) v :=
    (probe_branch_diff r b q v).log
      (growingDensityPinnedBranchPrefactor_pos (by omega : 2≤k+2) r b hq.1 hδ hq.2
        (by exact_mod_cast hw) v).ne'
  refine ⟨_,?_,probe_branch_drift_sum_tolerance k R r j b hδ hε hq hw y hs⟩
  simpa only [zero_smul,add_zero,growingDensityPinnedBranchPrefactorScore] using
    probe_line_deriv y (probeRatioDirection r j) 0 (hF _)


theorem probe_branch_mixture_drift_tolerance (k R : ℕ) (r j : Fin (n+2)) {q δ ε : ℝ}
    (hδ : 0 < δ) (hε : 0 < ε) (hq : q ∈ Icc 0 (1-δ)) (hw : 12 ≤ δ*((k:ℝ)+2)) (y : Fin (n+1) → ℝ)
    (hs : ∀ e, R ≤ growingDensityPinBondDepth r e → ∀ b,
      |growingDensityPinnedBranchLogScore (k+2) r b q y e| ≤ ε)
    {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (huv : 0 < u+v) :
    let F := fun b (t : ℝ) ↦ growingDensityPinnedBranchPrefactor (k+2) r b q
      (y + t • probeRatioDirection r j)
    ∃ s : ℝ, HasDerivAt (fun t : ℝ ↦ Real.log (u*F false t + v*F true t)) s 0 ∧
      |s - (openBlockDistance r j:ℝ)/2| ≤ ε * (openBlockDistance r j:ℝ) + 42*((R:ℝ)+1) := by
  intro F
  have hp (b : Bool) (t : ℝ) : 0 < F b t :=
    growingDensityPinnedBranchPrefactor_pos (by omega : 2≤k+2) r b hq.1 hδ hq.2
      (by exact_mod_cast hw) _
  obtain ⟨a,ha,ha'⟩ := probe_branch_drift_tolerance k R r j false hδ hε hq hw y (fun i hi ↦ hs i hi _)
  obtain ⟨b,hb,hb'⟩ := probe_branch_drift_tolerance k R r j true hδ hε hq hw y (fun i hi ↦ hs i hi _)
  exact log_drift_mix (hp false) (hp true) ha hb ha' hb' hu hv huv


end NHBandPoisson


