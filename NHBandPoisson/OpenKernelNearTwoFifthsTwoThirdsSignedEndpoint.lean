module

public import NHBandPoisson.OpenKernelCenteredEndpointTranslation
public import NHBandPoisson.OpenKernelNearTwoFifthsTwoThirdsBoundaryAverage
public import NHBandPoisson.OpenPathPowerCutoff

/-! Signed endpoint exponential deficits and the induced endpoint drift
for the actual kernel when the length is subcritical at the two-thirds scale. -/

@[expose] public noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace NHBandPoisson

theorem tendsto_scaledOpenPinnedKernel_endpointExpDeficit_integrable_nearTwoFifths_of_twoThirdsWidth
    (m w : ℕ → ℕ) (hm : Tendsto m atTop atTop) (hw : Tendsto w atTop atTop) (z : ℕ → ℂ)
    (hScale : Tendsto (fun n ↦ ((m n + 1 : ℕ) : ℝ) / (((w n + 2 : ℕ) : ℝ) ^ (2 / 3 : ℝ)))
      atTop (𝓝 0))
    {B : ℝ} (hB : 0 ≤ B)
    (hRadius : ∀ᶠ n in atTop, Real.sqrt ((w n + 2 : ℕ) : ℝ) * |‖z n‖ ^ 2 - 2 / 5| ≤ B)
    (t : ℝ) :
    let W (n : ℕ) : ℝ := (w n + 2 : ℕ)
    (∀ᶠ n in atTop, Integrable (fun x ↦ Real.exp (-t * scaledOpenPathEndpoint (W n) x))
      (scaledOpenPinnedKernelIncrementLaw (w n) (m n) (z n) : Measure (Fin (m n + 1) → ℝ))) ∧
    Tendsto (fun n ↦ (1 - ∫ x, Real.exp (-t * scaledOpenPathEndpoint (W n) x)
      ∂(scaledOpenPinnedKernelIncrementLaw (w n) (m n) (z n) : Measure (Fin (m n + 1) → ℝ))) /
        (((m n + 1 : ℕ) : ℝ) / W n)) atTop (𝓝 ((5 / 4) * (t - t ^ 2))) := by
  intro W
  let T (n : ℕ) := openPathTwelfthRootCutoff (W n)
  let c (n : ℕ) := openKernelTwoThirdsCenter (m n) (w n) (z n)
  have hW (n : ℕ) : 1 ≤ W n := by unfold W; push_cast; linarith only [Nat.cast_nonneg (α := ℝ) (w n)]
  have hT (n : ℕ) : 1 ≤ T n := one_le_openPathTwelfthRootCutoff (hW n)
  have hWidth : Tendsto W atTop atTop := tendsto_natCast_atTop_atTop.comp
    (tendsto_atTop_mono (fun n ↦ Nat.le_add_right (w n) 2) hw)
  have hTL : Tendsto T atTop atTop := tendsto_openPathTwelfthRootCutoff hWidth
  have hPow (n : ℕ) : T n ^ 6 = Real.sqrt (W n) :=
    openPathTwelfthRootCutoff_pow_six (zero_le_one.trans (hW n))
  have hr : Tendsto (fun n ↦ T n / Real.sqrt (W n)) atTop (𝓝 0) := by
    simpa only [pow_one] using tendsto_cutoff_pow_div_of_pow hT hTL hPow (by norm_num : 1 < 6)
  have hC := tendsto_cutoff_pow_div_of_pow hT hTL hPow (by norm_num : 3 < 6)
  have hS := tendsto_cutoff_pow_div_of_pow hT hTL hPow (by norm_num : 2 < 6)
  have hp := tendsto_length_div_width_of_twoThirdsWidth m W hW hScale
  exact tendsto_scaledOpenPinnedKernel_endpointExpDeficit_of_centeredTranslation m w z T c t
    (fun n ↦ zero_le_one.trans (hT n)) (fun _ ↦ Real.exp_pos _) hp
    (tendsto_openKernelNearTwoFifths_centered_difference_of_twoThirdsWidth m w hw z hScale hB hRadius)
    (tendsto_scaledOpenKernelHomogeneousDensity_nearTwoFifths_centered_tail_of_twoThirdsWidth
      m w hw z hScale hB hRadius)
    (integrable_tendsto_scaledOpenKernelHomogeneousDensity_nearTwoFifths_endpointExp_tail_of_twoThirdsWidth
      m w hm hw z hScale hB hRadius (-t))
    (tendsto_integral_openPinnedKernel_nearTwoFifths_tiltedBoundaryWeight_of_twoThirdsWidth
      m w hm hw z hScale hB hRadius (-t))
    (exists_openKernelNearTwoFifths_boundaryLogExpansion_of_cutoff m w hm hw z T hT hr hC hS hp hB hRadius t)

theorem tendsto_actualOpenKernel_endpointExpDeficit_nearTwoFifths_of_twoThirdsWidth
    (m w : ℕ → ℕ) (hm : Tendsto m atTop atTop) (hw : Tendsto w atTop atTop) (z : ℕ → ℂ)
    (hScale : Tendsto (fun n ↦ ((m n + 1 : ℕ) : ℝ) / (((w n + 2 : ℕ) : ℝ) ^ (2 / 3 : ℝ)))
      atTop (𝓝 0))
    {B : ℝ} (hB : 0 ≤ B)
    (hRadius : ∀ᶠ n in atTop, Real.sqrt ((w n + 2 : ℕ) : ℝ) * |‖z n‖ ^ 2 - 2 / 5| ≤ B)
    (t : ℝ) :
    Tendsto (fun n ↦ (1 - ∫ A, Real.exp (-t * openPinnedKernelEndpointLogRatio (w n) (m n) (z n) A)
      ∂openMatrixLaw (w n + 2) (m n + 2)) /
        (((m n + 1 : ℕ) : ℝ) / ((w n + 2 : ℕ) : ℝ))) atTop (𝓝 ((5 / 4) * (t - t ^ 2))) :=
  (tendsto_scaledOpenPinnedKernel_endpointExpDeficit_integrable_nearTwoFifths_of_twoThirdsWidth
    m w hm hw z hScale hB hRadius t).2.congr fun n ↦ by rw [integral_openPinnedKernelEndpointLogRatio_exp_eq]

theorem tendsto_actualOpenKernel_endpointThreeQuartersDeficit_nearTwoFifths_of_twoThirdsWidth
    (m w : ℕ → ℕ) (hm : Tendsto m atTop atTop) (hw : Tendsto w atTop atTop) (z : ℕ → ℂ)
    (hScale : Tendsto (fun n ↦ ((m n + 1 : ℕ) : ℝ) / (((w n + 2 : ℕ) : ℝ) ^ (2 / 3 : ℝ)))
      atTop (𝓝 0))
    {B : ℝ} (hB : 0 ≤ B)
    (hRadius : ∀ᶠ n in atTop, Real.sqrt ((w n + 2 : ℕ) : ℝ) * |‖z n‖ ^ 2 - 2 / 5| ≤ B) :
    Tendsto (fun n ↦ (1 - ∫ A, Real.exp (-(3 / 4) * openPinnedKernelEndpointLogRatio (w n) (m n) (z n) A)
      ∂openMatrixLaw (w n + 2) (m n + 2)) /
        (((m n + 1 : ℕ) : ℝ) / ((w n + 2 : ℕ) : ℝ))) atTop (𝓝 (15 / 64)) := by
  have h := tendsto_actualOpenKernel_endpointExpDeficit_nearTwoFifths_of_twoThirdsWidth
    m w hm hw z hScale hB hRadius (3 / 4)
  rwa [show (5 / 4 : ℝ) * ((3 / 4) - (3 / 4) ^ 2) = 15 / 64 by norm_num] at h

theorem tendsto_integral_actualOpenKernelEndpointLogRatio_div_nearTwoFifths_of_twoThirdsWidth
    (m w : ℕ → ℕ) (hm : Tendsto m atTop atTop) (hw : Tendsto w atTop atTop) (z : ℕ → ℂ)
    (hScale : Tendsto (fun n ↦ ((m n + 1 : ℕ) : ℝ) / (((w n + 2 : ℕ) : ℝ) ^ (2 / 3 : ℝ)))
      atTop (𝓝 0))
    {B : ℝ} (hB : 0 ≤ B)
    (hRadius : ∀ᶠ n in atTop, Real.sqrt ((w n + 2 : ℕ) : ℝ) * |‖z n‖ ^ 2 - 2 / 5| ≤ B) :
    Tendsto (fun n ↦ (∫ A, openPinnedKernelEndpointLogRatio (w n) (m n) (z n) A
      ∂openMatrixLaw (w n + 2) (m n + 2)) /
        (((m n + 1 : ℕ) : ℝ) / ((w n + 2 : ℕ) : ℝ))) atTop (𝓝 (5 / 4)) := by
  let W (n : ℕ) : ℝ := (w n + 2 : ℕ)
  let p (n : ℕ) : ℝ := ((m n + 1 : ℕ) : ℝ) / W n
  let S (n : ℕ) := scaledOpenPathEndpoint (n := m n) (W n)
  let P (n : ℕ) := scaledOpenPinnedKernelIncrementLaw (w n) (m n) (z n)
  have hp (n : ℕ) : 0 < p n := by unfold p W; positivity
  have hS (n : ℕ) : Measurable (S n) := by unfold S scaledOpenPathEndpoint; fun_prop
  have hTilt (t : ℝ) := tendsto_scaledOpenPinnedKernel_endpointExpDeficit_integrable_nearTwoFifths_of_twoThirdsWidth
    m w hm hw z hScale hB hRadius t
  have h := tendsto_endpointMean_of_exponentialDeficits P S hS p hp (fun t ↦ (hTilt t).1) (fun t ↦ (hTilt t).2)
  refine h.congr fun n ↦ ?_
  have he := integral_openPinnedKernelEndpointLogRatio_readout (w n) (m n) (z n) measurable_id
  simpa only [id_eq] using congrArg (fun v : ℝ ↦ v / p n) he.symm

end NHBandPoisson
