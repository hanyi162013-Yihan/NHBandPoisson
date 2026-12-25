module

public import NHBandPoisson.GrowingDensityReferenceDiskOfScore
public import NHBandPoisson.GrowingDensityReferenceMarginalScore

/-! The vanishing transverse table score completes the reference
marginal score approximation. -/

@[expose] public noncomputable section

open Filter Set

namespace NHBandPoisson

theorem growingDensityReferencePinnedScoreEstimate_of_transverse
    (hTransverse : ∀ δ : ℝ, 0<δ → δ<1 → ∀ κ>0, ∀ K≥0,
      ∃ L≥0, ∀ᶠ k : ℕ in atTop, ∀ q∈Icc (0:ℝ) (1-δ/2),
        let W := k+2
        let r := (growingDensityReferencePin κ (0:Fin W)).1
        let p := growingDensityMomentPadding (δ/2) W
        ∀ y∈growingDensityPinnedGoodEvent (δ/2) (growingDensityDiskGoodRadius K W),
          ∀ i, (growingDensityPathOffset r.val i).natAbs≤2*p+2 →
            |growingDensityPinnedBranchLogScore W r true q y i|≤L*growingDensityDiskMomentRate W) :
    GrowingDensityReferencePinnedScoreEstimate := by
  intro δ hδ hδ₁ κ hκ K hK
  obtain ⟨M,hM,hV,_,_,_⟩ := exists_growingDensityFrozenDiskProfiles_bounds (show 1-δ/2<1 by linarith)
  obtain ⟨A,hA,hRatio⟩ := eventually_growingDensityReferencePinned_branchRatio hδ hδ₁.le hκ hK
  obtain ⟨B,hB,hAnalytic⟩ := eventually_growingDensityReferenceMarginalScore_sub_transverse
    hδ hκ hK (M:=A+M) (by positivity)
  obtain ⟨D,hD,hTrans⟩ := hTransverse δ hδ hδ₁ κ hκ K hK
  refine ⟨B+D,by positivity,?_⟩
  filter_upwards [hRatio,hAnalytic,hTrans] with k hRatio hAnalytic hTrans
  intro q hq W r p y hy i hi
  have hW : 1≤(W:ℝ) := by unfold W; push_cast; linarith [Nat.cast_nonneg (α:=ℝ) k]
  let E := growingDensityDiskMomentRate W
  have hE : E≤1 := by
    unfold E growingDensityDiskMomentRate
    simpa only [Real.rpow_zero] using
      (Real.rpow_le_rpow_of_exponent_le hW (by norm_num : (-(1/40:ℝ))≤0))
  have h := (hRatio q hq y hy).trans (mul_le_of_le_one_right hA hE)
  have hBound : |growingDensityPinnedBranchRatio k r q y|≤A+M := by
    calc
      _ = |(growingDensityPinnedBranchRatio k r q y-growingDensityFrozenPinRatioLimit q)+
          growingDensityFrozenPinRatioLimit q| := by rw [sub_add_cancel]
      _ ≤ _ := (abs_add_le _ _).trans (add_le_add h (hV q hq))
  let F := deriv (fun t ↦ Real.log (growingDensityPinnedMarginalPrefactor k r q
    (openPathCoordinateShift y i t))) 0
  let P := growingDensityFrozenPinScoreCoefficient (growingDensityPathOffset r.val i) q
  let T := growingDensityPinnedBranchLogScore W r true q y i
  have hFirst : |F-(P+T)| ≤ B*E := hAnalytic q hq y hy hBound i
  have hSecond : |T| ≤ D*E := hTrans q hq y hy i hi
  change |F-P|≤(B+D)*E
  rw [show F-P=(F-(P+T))+T by ring,add_mul]
  exact (abs_add_le _ _).trans (add_le_add hFirst hSecond)

end NHBandPoisson
