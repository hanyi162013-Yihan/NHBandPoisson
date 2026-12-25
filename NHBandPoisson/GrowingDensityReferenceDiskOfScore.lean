module

public import NHBandPoisson.GrowingDensityReferenceBranchRatio
public import NHBandPoisson.GrowingDensityFrozenDiskProfiles

/-! The remaining model estimate for the bulk density rate is the
uniform local score approximation on the reference path. -/

@[expose] public noncomputable section

open Filter Set

namespace NHBandPoisson

def GrowingDensityReferencePinnedScoreEstimate : Prop :=
  ∀ δ : ℝ, 0<δ → δ<1 → ∀ κ>0, ∀ K≥0,
    ∃ L≥0, ∀ᶠ k : ℕ in atTop, ∀ q∈Icc (0:ℝ) (1-δ/2),
      let W := k+2
      let r := (growingDensityReferencePin κ (0:Fin W)).1
      let p := growingDensityMomentPadding (δ/2) W
      ∀ y∈growingDensityPinnedGoodEvent (δ/2) (growingDensityDiskGoodRadius K W),
        ∀ i, (growingDensityPathOffset r.val i).natAbs≤2*p+2 →
          |deriv (fun t ↦ Real.log (growingDensityPinnedMarginalPrefactor k r q
            (openPathCoordinateShift y i t))) 0-
              growingDensityFrozenPinScoreCoefficient (growingDensityPathOffset r.val i) q|≤
            L*growingDensityDiskMomentRate W

theorem growingWidthRingDiskLocalProfiles_of_scoreEstimate
    (h : GrowingDensityReferencePinnedScoreEstimate) : GrowingWidthRingDiskLocalProfiles := by
  apply growingWidthRingDiskLocalProfiles_of_frozen
  intro δ hδ hδ₁ κ hκ K hK
  obtain ⟨A,hA,hRatio⟩ := eventually_growingDensityReferencePinned_branchRatio hδ hδ₁.le hκ hK
  obtain ⟨B,hB,hScore⟩ := h δ hδ hδ₁ κ hκ K hK
  refine ⟨max A B,hA.trans (le_max_left _ _),?_⟩
  filter_upwards [hRatio,hScore] with k hRatio hScore
  intro q hq y hy
  have hW : 0≤growingDensityDiskMomentRate (k+2) := by unfold growingDensityDiskMomentRate; positivity
  exact ⟨(hRatio q hq y hy).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hW),
    fun i hi ↦ (hScore q hq y hy i hi).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hW)⟩

theorem growingWidthBulkDensityRate_of_scoreEstimate
    (h : GrowingDensityReferencePinnedScoreEstimate) :
    GrowingWidthBulkDensityRate bulkMeanDensityLimit :=
  growingWidthBulkDensityRate_of_localProfiles (growingWidthRingDiskLocalProfiles_of_scoreEstimate h)

end NHBandPoisson
