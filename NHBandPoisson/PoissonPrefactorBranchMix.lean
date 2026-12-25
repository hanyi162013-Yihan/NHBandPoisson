module

public import NHBandPoisson.PoissonPrefactorDrift

/-! The final assertion following (B.7). Positive mass-independent
mixtures inherit exactly the branchwise error, including when one
coefficient vanishes. -/

@[expose] public noncomputable section

open MeasureTheory Metric Set Filter
open scoped ENNReal Matrix

namespace NHBandPoisson

variable {W n : ℕ}


theorem log_drift_mix {F G : ℝ → ℝ} (hF : ∀ t, 0 < F t) (hG : ∀ t, 0 < G t)
    {d R a b : ℝ} (ha : HasDerivAt (fun t ↦ Real.log (F t)) a 0)
    (hb : HasDerivAt (fun t ↦ Real.log (G t)) b 0)
    (ha' : |a-d| ≤ R) (hb' : |b-d| ≤ R)
    {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (huv : 0 < u+v) :
    ∃ s, HasDerivAt (fun t ↦ Real.log (u*F t + v*G t)) s 0 ∧ |s-d| ≤ R := by
  have hp : 0 < u*F 0 + v*G 0 := by
    rcases hu.eq_or_lt with h|h
    · subst u
      simpa using mul_pos (show 0 < v by simpa using huv) (hG 0)
    · exact add_pos_of_pos_of_nonneg (mul_pos h (hF 0)) (mul_nonneg hv (hG 0).le)
  have hf : HasDerivAt F (F 0*a) 0 := by simpa only [Real.exp_log (hF _)] using ha.exp
  have hg : HasDerivAt G (G 0*b) 0 := by simpa only [Real.exp_log (hG _)] using hb.exp
  refine ⟨_,((hf.const_mul u).add (hg.const_mul v)).log hp.ne',?_⟩
  change |(u*(F 0*a)+v*(G 0*b))/(u*F 0+v*G 0)-d| ≤ R
  rw [div_sub' hp.ne',abs_div,abs_of_pos hp,div_le_iff₀ hp]
  have h₁ := mul_le_mul_of_nonneg_left ha' (mul_nonneg hu (hF 0).le)
  have h₂ := mul_le_mul_of_nonneg_left hb' (mul_nonneg hv (hG 0).le)
  rw [show u*(F 0*a)+v*(G 0*b) - (u*F 0+v*G 0)*d =
    u*F 0*(a-d)+v*G 0*(b-d) by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul (v*G 0),abs_of_nonneg (mul_nonneg hu (hF 0).le),
    abs_of_nonneg (mul_nonneg hv (hG 0).le)]
  linarith only [h₁,h₂]

theorem probe_branch_mixture_drift (k R : ℕ) (r j : Fin (n+2)) {q δ : ℝ}
    (hδ : 0 < δ) (hq : q ∈ Icc 0 (1-δ)) (hw : 12 ≤ δ*((k:ℝ)+2)) (y : Fin (n+1) → ℝ)
    (hs : ∀ e, R ≤ growingDensityPinBondDepth r e → ∀ b,
      |growingDensityPinnedBranchLogScore (k+2) r b q y e| ≤ 1/32)
    {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (huv : 0 < u+v) :
    let F := fun b (t : ℝ) ↦ growingDensityPinnedBranchPrefactor (k+2) r b q
      (y + t • probeRatioDirection r j)
    ∃ s : ℝ, HasDerivAt (fun t : ℝ ↦ Real.log (u*F false t + v*F true t)) s 0 ∧
      |s - (openBlockDistance r j:ℝ)/2| ≤ (openBlockDistance r j:ℝ)/32 + 42*((R:ℝ)+1) := by
  intro F
  have hp (b : Bool) (t : ℝ) : 0 < F b t :=
    growingDensityPinnedBranchPrefactor_pos (by omega : 2≤k+2) r b hq.1 hδ hq.2
      (by exact_mod_cast hw) _
  obtain ⟨a,ha,ha'⟩ := probe_branch_drift k R r j false hδ hq hw y (fun i hi ↦ hs i hi _)
  obtain ⟨b,hb,hb'⟩ := probe_branch_drift k R r j true hδ hq hw y (fun i hi ↦ hs i hi _)
  exact log_drift_mix (hp false) (hp true) ha hb ha' hb' hu hv huv


end NHBandPoisson

