module

public import NHBandPoisson.GrowingDensityReferenceScoreFromTransverse
public import NHBandPoisson.GrowingDensityReferenceTransverseScore

/-! The reference disk expansion and the v64 growing-width density estimate. -/

@[expose] public noncomputable section

open Filter Set

namespace NHBandPoisson

theorem growingDensityReferencePinnedScoreEstimate : GrowingDensityReferencePinnedScoreEstimate := by
  apply growingDensityReferencePinnedScoreEstimate_of_transverse
  intro δ hδ hδ₁ κ hκ K hK
  have hδ₂ : 0<δ/2 := by positivity
  have hδ₂' : δ/2≤1 := by linarith
  obtain ⟨C,hC,hScore⟩ := eventually_growingDensityReferenceTransverseScore_widthRate hδ₂ hδ₂' hκ hK
  refine ⟨C,hC,?_⟩
  have hScale : Tendsto (fun k : ℕ ↦ k+2) atTop atTop := tendsto_add_atTop_nat 2
  filter_upwards [hScale.eventually hScore] with k hScore
  intro q hq W r p y hy i hi
  let R := ⌈κ*(W:ℝ)*Real.log (2*(W:ℝ))⌉₊
  have hR : r.val=R := rfl
  have hPack : ∀ {m : ℕ} (r₀ : Fin (m+1)), m=2*R → r₀.val=R →
      ∀ y₀∈growingDensityPinnedGoodEvent (δ/2) (growingDensityDiskGoodRadius K W),
      ∀ i₀ : Fin m, (growingDensityPathOffset r₀.val i₀).natAbs≤2*p+2 →
      |growingDensityPinnedBranchLogScore W r₀ true q y₀ i₀|≤C*growingDensityDiskMomentRate W := by
    intro m r₀ hm hr y₀ hy₀ i₀ hi₀
    cases m with
    | zero => exact Fin.elim0 i₀
    | succ n => exact hScore n hm r₀ hr q hq y₀ hy₀ i₀ hi₀
  exact hPack r rfl hR y hy i hi

theorem growingWidthRingDiskLocalProfiles : GrowingWidthRingDiskLocalProfiles :=
  growingWidthRingDiskLocalProfiles_of_scoreEstimate growingDensityReferencePinnedScoreEstimate

theorem growingWidthRingDiskPrecursors : GrowingWidthRingDiskPrecursors :=
  growingWidthRingDiskPrecursors_of_localProfiles growingWidthRingDiskLocalProfiles

theorem growingWidthRingDiskExpansion : GrowingWidthRingDiskExpansion :=
  growingWidthRingDiskExpansion_of_precursors growingWidthRingDiskPrecursors

/-- Uniform bulk density convergence at rate W⁻¹⁄²⁰⁰ for the periodic band law. -/
theorem growingWidthBulkDensityRate : GrowingWidthBulkDensityRate bulkMeanDensityLimit :=
  growingWidthBulkDensityRate_of_ringDiskExpansion growingWidthRingDiskExpansion

end NHBandPoisson
