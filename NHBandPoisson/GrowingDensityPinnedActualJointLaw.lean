module

public import NHBandPoisson.GrowingDensityPinnedJointDensity
public import NHBandPoisson.GrowingDensityRootBranchSum

/-! The actual deleted-row law in the independent log increments and
pinned coordinate share, at every bulk or nonbulk spectral parameter. -/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace NHBandPoisson

theorem lintegral_growingDensityOpenPinnedKernel_jointWeight (k : ℕ) {n : ℕ}
    (z : ℂ) (r : Fin (n+1)) {F : (Fin n → ℝ) × ℝ → ℝ≥0∞} (hF : Measurable F) :
    let i : Site (k+2) (n+1) := (r,0)
    gaussianProjectiveChartConstant (Fintype.card (DeletedSite i))*
      (∫⁻ A, F (openKernelLogMassIncrements (pinnedRowCandidate A z i),
        growingDensityPinShare (pinnedRowCandidate A z i) i) ∂openMatrixLaw (k+2) (n+1)) =
      ∫⁻ y, growingDensityPinnedJointConstant k r z*
        ∫⁻ u in Ioo (0:ℝ) 1, growingDensityPinnedJointWeight k r (‖z‖^2) y u*F (y,u) := by
  refine lintegral_growingDensityOpenPinnedKernel_jointWeight_of_rawBranch k z r hF ?_
  intro y d
  let μ := pinnedProfileMass (openPathCumulativeLog y)
  have hμ (b : Fin (n+1)) : 0 < μ b := pinnedProfileMass_pos_of_log (openPathCumulativeLog y) b
  have h := lintegral_growingDensityRootNormalizedCofactor_eq_rawBranch (by omega) r
    (0 : Fin (k+2)) d z μ hμ
  simpa only [alignedPathVector, μ, pathLogMassIncrements_pinnedProfileMass, ne_comm] using h

end NHBandPoisson
