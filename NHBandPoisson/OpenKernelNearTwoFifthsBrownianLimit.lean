module

public import NHBandPoisson.OpenKernelNearTwoFifthsTailLimit
public import NHBandPoisson.OpenPathFlatLinearTiltedCubeTail
public import NHBandPoisson.OpenPathCenteredLocalWeightedLimit
public import NHBandPoisson.OpenPathGaussianWeightedQuadraticEnvelope
public import NHBandPoisson.OpenKernelNearTwoFifthsThreeFifthsWidth

/-! A spectral radius varying on the inverse-square-root width scale
tilts the endpoint increments without changing the Brownian path limit. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators Matrix Topology

namespace NHBandPoisson

open PlanarPoissonSample

private theorem tendsto_length_div_threeFifthsWidth_of_sqrtWidth
    (m w : ℕ → ℕ)
    (hScale : Tendsto (fun n ↦ ((m n + 1 : ℕ) : ℝ) / Real.sqrt ((w n + 2 : ℕ) : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ((m n + 1 : ℕ) : ℝ) / (((w n + 2 : ℕ) : ℝ) ^ (3 / 5 : ℝ))) atTop (𝓝 0) := by
  let W (n : ℕ) : ℝ := (w n + 2 : ℕ)
  have hW (n : ℕ) : 1 ≤ W n := by unfold W; push_cast; linarith only [Nat.cast_nonneg (α := ℝ) (w n)]
  have hp (n : ℕ) : 0 < W n := zero_lt_one.trans_le (hW n)
  refine squeeze_zero (fun _ ↦ by positivity) (fun n ↦ ?_) hScale
  have h := Real.rpow_le_rpow_of_exponent_le (hW n) (by norm_num : (1 / 2 : ℝ) ≤ 3 / 5)
  rw [← Real.sqrt_eq_rpow] at h
  exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (Real.sqrt_pos.mpr (hp n)) h

theorem tendsto_tvDist_openPinnedKernelIncrementLaw_nearTwoFifths_of_sqrtWidth
    (m w : ℕ → ℕ) (hw : Tendsto w atTop atTop) (z : ℕ → ℂ)
    (hScale : Tendsto (fun n ↦ ((m n + 1 : ℕ) : ℝ) / Real.sqrt ((w n + 2 : ℕ) : ℝ)) atTop (𝓝 0))
    {B : ℝ} (hB : 0 ≤ B)
    (hRadius : ∀ᶠ n in atTop, Real.sqrt ((w n + 2 : ℕ) : ℝ) * |‖z n‖ ^ 2 - 2 / 5| ≤ B) :
    let W (n : ℕ) : ℝ := (w n + 2 : ℕ)
    let v (n : ℕ) := openKernelBoundaryTiltVector (m n) (W n) (‖z n‖ ^ 2)
    Tendsto (fun n ↦ tvDist (scaledOpenPinnedKernelIncrementLaw (w n) (m n) (z n) : Measure (Fin (m n + 1) → ℝ))
      (openPathFlatLinearTiltedIncrementLaw (q := 2 / 5) (by norm_num) (by norm_num) (v n))) atTop (𝓝 0) :=
  tendsto_tvDist_openPinnedKernelIncrementLaw_nearTwoFifths_of_threeFifthsWidth m w hw z
    (tendsto_length_div_threeFifthsWidth_of_sqrtWidth m w hScale) hB hRadius

theorem tendsto_openPinnedKernelLogMassPathLaw_nearTwoFifths_of_sqrtWidth
    (m w : ℕ → ℕ) (hm : Tendsto m atTop atTop) (hw : Tendsto w atTop atTop) (z : ℕ → ℂ)
    (hScale : Tendsto (fun n ↦ ((m n + 1 : ℕ) : ℝ) / Real.sqrt ((w n + 2 : ℕ) : ℝ)) atTop (𝓝 0))
    {B : ℝ} (hB : 0 ≤ B)
    (hRadius : ∀ᶠ n in atTop, Real.sqrt ((w n + 2 : ℕ) : ℝ) * |‖z n‖ ^ 2 - 2 / 5| ≤ B) :
    Tendsto (fun n ↦ openPinnedKernelLogMassPathLaw (w n) (m n) (z n)) atTop
      (𝓝 (poissonSwitchBrownianPathLaw.map (fun f ↦ Real.sqrt ((5 / 2 : ℝ) / poissonSwitchVarianceRate) • f))) :=
  tendsto_openPinnedKernelLogMassPathLaw_nearTwoFifths_of_threeFifthsWidth m w hm hw z
    (tendsto_length_div_threeFifthsWidth_of_sqrtWidth m w hScale) hB hRadius

theorem tendsto_tvDist_openPinnedKernelIncrementLaw_nearTwoFifths
    (m w : ℕ → ℕ) (hw : Tendsto w atTop atTop) (z : ℕ → ℂ)
    (hScale : Tendsto (fun n ↦ ((m n + 1 : ℕ) : ℝ) * Real.log ((w n + 2 : ℕ) : ℝ) /
      Real.sqrt ((w n + 2 : ℕ) : ℝ)) atTop (𝓝 0))
    {B : ℝ} (hB : 0 ≤ B)
    (hRadius : ∀ᶠ n in atTop, Real.sqrt ((w n + 2 : ℕ) : ℝ) * |‖z n‖ ^ 2 - 2 / 5| ≤ B) :
    let W (n : ℕ) : ℝ := (w n + 2 : ℕ)
    let v (n : ℕ) := openKernelBoundaryTiltVector (m n) (W n) (‖z n‖ ^ 2)
    Tendsto (fun n ↦ tvDist (scaledOpenPinnedKernelIncrementLaw (w n) (m n) (z n) : Measure (Fin (m n + 1) → ℝ))
      (openPathFlatLinearTiltedIncrementLaw (q := 2 / 5) (by norm_num) (by norm_num) (v n))) atTop (𝓝 0) := by
  let W (n : ℕ) : ℝ := (w n + 2 : ℕ)
  let δ (n : ℕ) := |‖z n‖ ^ 2 - (2 / 5 : ℝ)|
  have hW (n : ℕ) : 2 ≤ W n := by unfold W; push_cast; linarith only [Nat.cast_nonneg (α := ℝ) (w n)]
  have hWidth : Tendsto W atTop atTop := tendsto_natCast_atTop_atTop.comp
    (tendsto_atTop_mono (fun n ↦ Nat.le_add_right (w n) 2) hw)
  obtain ⟨_, _, _, _, _, _, _, hMS, _, _, _, _⟩ :=
    openKernelNearTwoFifths_widthCutoff_limits m W hW hWidth hScale δ (fun _ ↦ abs_nonneg _) hRadius
  exact tendsto_tvDist_openPinnedKernelIncrementLaw_nearTwoFifths_of_sqrtWidth m w hw z hMS hB hRadius

theorem tendsto_openPinnedKernelLogMassPathLaw_nearTwoFifths
    (m w : ℕ → ℕ) (hm : Tendsto m atTop atTop) (hw : Tendsto w atTop atTop) (z : ℕ → ℂ)
    (hScale : Tendsto (fun n ↦ ((m n + 1 : ℕ) : ℝ) * Real.log ((w n + 2 : ℕ) : ℝ) /
      Real.sqrt ((w n + 2 : ℕ) : ℝ)) atTop (𝓝 0))
    {B : ℝ} (hB : 0 ≤ B)
    (hRadius : ∀ᶠ n in atTop, Real.sqrt ((w n + 2 : ℕ) : ℝ) * |‖z n‖ ^ 2 - 2 / 5| ≤ B) :
    Tendsto (fun n ↦ openPinnedKernelLogMassPathLaw (w n) (m n) (z n)) atTop
      (𝓝 (poissonSwitchBrownianPathLaw.map (fun f ↦ Real.sqrt ((5 / 2 : ℝ) / poissonSwitchVarianceRate) • f))) := by
  let W (n : ℕ) : ℝ := (w n + 2 : ℕ)
  let δ (n : ℕ) := |‖z n‖ ^ 2 - (2 / 5 : ℝ)|
  have hW (n : ℕ) : 2 ≤ W n := by unfold W; push_cast; linarith only [Nat.cast_nonneg (α := ℝ) (w n)]
  have hWidth : Tendsto W atTop atTop := tendsto_natCast_atTop_atTop.comp
    (tendsto_atTop_mono (fun n ↦ Nat.le_add_right (w n) 2) hw)
  obtain ⟨_, _, _, _, _, _, _, hMS, _, _, _, _⟩ :=
    openKernelNearTwoFifths_widthCutoff_limits m W hW hWidth hScale δ (fun _ ↦ abs_nonneg _) hRadius
  exact tendsto_openPinnedKernelLogMassPathLaw_nearTwoFifths_of_sqrtWidth m w hm hw z hMS hB hRadius

end NHBandPoisson
