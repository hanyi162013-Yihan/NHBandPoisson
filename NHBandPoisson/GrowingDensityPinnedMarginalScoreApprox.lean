module

public import NHBandPoisson.GrowingDensityPinnedMarginalScoreFormula
public import NHBandPoisson.GrowingDensityBetaScoreWeights

/-! In the bulk, the Beta-weighted score differs from the transverse
score plus the analytic tilt contribution by order the inverse width. -/

@[expose] public noncomputable section

open Set

namespace NHBandPoisson

theorem exists_growingDensityPinnedMarginalScore_sub_transverse_le
    {δ ε M : ℝ} (hδ : 0 < δ) (hε : 0 < ε) (hM : 0 ≤ M) :
    ∃ C > 0, ∀ (k : ℕ) {n : ℕ} (r : Fin (n+2)) (q : ℝ), q ∈ Icc 0 (1-δ) →
      12 ≤ δ*((k:ℝ)+2) → 2 ≤ ε*((k:ℝ)+2) →
      ∀ (i : Fin (n+1)) (y : Fin (n+1) → ℝ),
        |growingDensityPinnedBranchRatio k r q y| ≤ M →
        let t := growingDensityIncrementTilt r q y
        t ∈ Icc 0 (1-ε) →
        |growingDensityPinnedMarginalScore k r q i y-
          (growingDensityPinnedBranchPrefactorScore k r true q i y+
            growingDensityPinnedTiltScore r q i y/(1-t))| ≤ C/((k:ℝ)+2) := by
  obtain ⟨C,hC,hCoeff⟩ := exists_growingDensityBetaScoreWeights_le hε hM
  refine ⟨43*C,by positivity,?_⟩
  intro k n r q hq hWide hWidth i y hRatio t ht
  let w := (k:ℝ)+2
  let v := growingDensityPinnedBranchRatio k r q y
  let I (a : ℕ) := growingDensityPinBetaMoment k a t
  let Z := I 0+v*I 1
  let T := growingDensityPinnedBranchPrefactorScore k r true q i y
  let D := growingDensityPinnedBranchPrefactorScore k r false q i y
  let s := growingDensityPinnedTiltScore r q i y
  have hTwo : 2 ≤ k+2 := by omega
  have hw : 0 < w := by unfold w; positivity
  have hW : 12 ≤ δ*((k+2:ℕ):ℝ) := by exact_mod_cast hWide
  have hv : -1 ≤ v := growingDensityPinnedBranchRatio_ge_neg_one k r hδ hq hWide y
  obtain ⟨hA,hB⟩ := hCoeff k v t hv hRatio ht hWidth
  have hScore (b : Bool) : |growingDensityPinnedBranchPrefactorScore k r b q i y| ≤ 20 :=
    abs_growingDensityPartialDeriv_log_pinnedBranchPrefactor_le hTwo r b hq.1 hδ hq.2 hW y i
  have hDT : |D-T| ≤ 40 := (abs_sub _ _).trans (by
    have h₁ : |D| ≤ 20 := hScore false
    have h₂ : |T| ≤ 20 := hScore true
    linarith)
  have hs : |s| ≤ 3 := by
    unfold s growingDensityPinnedTiltScore
    rw [growingDensityPartialDeriv_eq_coordinate_deriv i _ y
      (differentiableAt_growingDensityIncrementTilt_coordinate r q y i 0)]
    exact (abs_deriv_growingDensityIncrementTilt_coordinate_le r hq.1 y i).trans (by linarith [hq.2])
  let a := (1+v)*I 1/Z
  let b := w*(I 1+v*I 2)/Z
  change |growingDensityPinnedMarginalScore k r q i y-(T+s/(1-t))| ≤ 43*C/w
  rw [growingDensityPinnedMarginalScore_eq k r hδ hq hWide i y]
  change |T+a*(D-T)+b*s-(T+s/(1-t))| ≤ _
  rw [show T+a*(D-T)+b*s-(T+s/(1-t))=a*(D-T)+(b-1/(1-t))*s by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  have h₁ : |a| * |D-T| ≤ (C/w)*40 := mul_le_mul hA hDT (abs_nonneg _) (by positivity)
  have h₂ : |b-1/(1-t)| * |s| ≤ (C/w)*3 := mul_le_mul hB hs (abs_nonneg _) (by positivity)
  exact (add_le_add h₁ h₂).trans_eq (by ring)

end NHBandPoisson
