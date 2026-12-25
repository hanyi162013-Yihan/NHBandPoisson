module

public import NHBandPoisson.PoissonRatioRates

/-! The good-set input in Steps 2 and 3 of Section 4.1. The inequality
is relative to the tilted mass. It does not require a uniform lower
bound on the normalizing constant. -/

@[expose] public noncomputable section

open MeasureTheory Metric Set Filter
open scoped ENNReal Matrix

namespace NHBandPoisson

variable {W n : ℕ}

def probeTiltTest (r j : Fin (n+1)) (p : ℝ) (y : Fin n → ℝ) :=
  ENNReal.ofReal (Real.exp (-p * probeLogRatio r j y))

theorem measurable_probeTiltTest (r j : Fin (n+1)) (p : ℝ) : Measurable (probeTiltTest r j p) :=
  (Real.continuous_exp.measurable.comp ((continuous_probeLogRatio r j).measurable.const_mul
    (-p))).ennreal_ofReal

def ProbeRatioGoodSet (k : ℕ) (r j : Fin (n+1)) (q p C : ℝ) : Prop :=
  ∃ G : Set (Fin n → ℝ),MeasurableSet G ∧
    (∫⁻ y,probeTiltTest r j p y ∂growingDensityPinnedMarginalBase k r q) ≤
      2 * (∫⁻ y in G,probeTiltTest r j p y ∂growingDensityPinnedMarginalBase k r q) ∧
    ∀ y ∈ G, ProbeRatioSlopes k r j q p C y

theorem probeTiltTest_mean (k : ℕ) (r j : Fin (n+1)) (a : Fin (k+2)) (z : ℂ)
    {δ p C : ℝ} (hδ : 0<δ) (hq : ‖z‖^2 ∈ Icc 0 (1-δ)) (hWide : 12≤δ*((k:ℝ)+2))
    (h : ProbeRatioGoodSet k r j (‖z‖^2) p C) :
    (∫⁻ A,probeTiltTest r j p (openKernelLogMassIncrements (pinnedRowCandidate A z (r,a)))
      ∂openMatrixLaw (k+2) (n+1)) ≤ ENNReal.ofReal
        (2 * Real.exp (-probeRatioGain ((k:ℝ)+2) (‖z‖^2) p C (openBlockDistance r j))) := by
  obtain ⟨G,hG,hg,ht⟩ := h
  rw [probeKernelIncrement_law k z r a hδ hq hWide (measurable_probeTiltTest r j p)]
  exact probeTranslate_marginal k z r hδ hq hWide
    (show Measurable (fun y ↦ -p * probeLogRatio r j y) from
      (continuous_probeLogRatio r j).measurable.const_mul _)
    (probeRatioShift r j ((k:ℝ)+2) (‖z‖^2) p) G hG hg
    (fun y hy ↦ probeRatioShift_lower k r j hδ hq hWide y (ht y hy))

theorem probeTiltTest_forward (hW : 0<W) (i : Site W (n+1)) (j : Fin (n+1)) (z : ℂ) :
    (∫⁻ A,ENNReal.ofReal (probeMassRatio i j (pinnedRowCandidate A z i)) ∂openMatrixLaw W (n+1)) =
      ∫⁻ A,probeTiltTest i.1 j (1/2) (openKernelLogMassIncrements (pinnedRowCandidate A z i))
        ∂openMatrixLaw W (n+1) := by
  apply lintegral_congr_ae
  filter_upwards [ae_growingDensityOpenPinnedRowCandidate_coords_ne_zero hW z i] with A hA
  have hm (b : Fin (n+1)) : 0 < blockMass (pinnedRowCandidate A z i) b :=
    blockMass_pos_of_coords_ne_zero hW _ hA b
  rw [probeMassRatio,probeRatio_exp_half (hm j) (hm i.1),probeTiltTest,probeLogRatio_kernel hm]
  congr 2
  ring

theorem probeTiltTest_inverse (hW : 0<W) (i : Site W (n+1)) (j : Fin (n+1)) (z : ℂ) :
    (∫⁻ A,ENNReal.ofReal (Real.sqrt (blockMass (pinnedRowCandidate A z i) i.1 /
        blockMass (pinnedRowCandidate A z i) j)) ∂openMatrixLaw W (n+1)) =
      ∫⁻ A,probeTiltTest i.1 j (-1/2) (openKernelLogMassIncrements (pinnedRowCandidate A z i))
        ∂openMatrixLaw W (n+1) := by
  apply lintegral_congr_ae
  filter_upwards [ae_growingDensityOpenPinnedRowCandidate_coords_ne_zero hW z i] with A hA
  have hm (b : Fin (n+1)) : 0 < blockMass (pinnedRowCandidate A z i) b :=
    blockMass_pos_of_coords_ne_zero hW _ hA b
  rw [probeRatio_exp_half (hm i.1) (hm j),probeTiltTest,probeLogRatio_kernel hm]
  congr 2
  ring

/-- Only the signs of the two half moments are needed here. The negative
sign is restricted to windows of radius W. -/
def PoissonRatioTypical : Prop :=
  ∀ δ : ℝ,0 < δ → δ < 1 → ∃ C > 0, ∃ W₀ : ℕ,
    ∀ k n : ℕ, W₀ ≤ k+2 → k+2 ≤ n+1 → n+1 ≤ (k+2)^2 →
    ∀ q ∈ Icc (0:ℝ) (1-δ), ∀ r j : Fin (n+1),
      ProbeRatioGoodSet k r j q (1/2) C ∧
      (openBlockDistance r j ≤ k+2 → ProbeRatioGoodSet k r j q (-1/2) C)

end NHBandPoisson

