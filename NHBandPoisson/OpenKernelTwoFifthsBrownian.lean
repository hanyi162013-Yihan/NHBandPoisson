module

public import NHBandPoisson.OpenKernelTwoFifthsComparisonLimit

/-! The actual terminal-row-deleted open kernel at squared spectral
radius two fifths has the variance-five-halves Brownian log-mass limit. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators Topology

namespace NHBandPoisson

open PlanarPoissonSample

def scaledOpenPinnedKernelIncrementLaw (k n : ℕ) (z : ℂ) : ProbabilityMeasure (Fin (n + 1) → ℝ) :=
  (openPinnedKernelIncrementLaw (k + 1) (n + 1) z).map (fun y i ↦ Real.sqrt ((k + 2 : ℕ) : ℝ) * y i)

theorem tendsto_tvDist_openPinnedKernelIncrementLaw_twoFifths_of_density_comparison
    (m w : ℕ → ℕ) (hw : Tendsto w atTop atTop)
    (z : ℕ → ℂ) (hz : ∀ n, ‖z n‖ ^ 2 = 2 / 5)
    (hRatio : Tendsto (fun n ↦ ((m n + 1 : ℕ) : ℝ) / ((w n + 2 : ℕ) : ℝ)) atTop (𝓝 0))
    (hClipped :
      let q : ℝ := 2 / 5
      let d (n : ℕ) := scaledOpenPathCompensatedDensity q q ((w n + 2 : ℕ) : ℝ)
        (openKernelWideClippedLogPrefactor (n := m n) (w n) (z n))
      let g (n : ℕ) := openPathFlatGaussianWeight (n := m n) q
      Tendsto (fun n ↦ (∫ x, |d n x - g n x|) / ∫ x, g n x) atTop (𝓝 0)) :
    Tendsto (fun n ↦ tvDist (scaledOpenPinnedKernelIncrementLaw (w n) (m n) (z n) : Measure (Fin (m n + 1) → ℝ))
      ((openPathFlatQuadraticIncrementLaw (2 / 5) 1 (m n)).map (fun x ↦ x.ofLp))) atTop (𝓝 0) := by
  let q : ℝ := 2 / 5
  let C := openPathCoercivityConstant q
  let W (n : ℕ) : ℝ := (w n + 2 : ℕ)
  let H (n : ℕ) := openKernelWideClippedLogPrefactor (n := m n) (w n) (z n)
  let f (n : ℕ) := scaledOpenKernelTwoFifthsDensity (n := m n) (w n) (z n)
  let d (n : ℕ) := scaledOpenPathCompensatedDensity q q (W n) (H n)
  let g (n : ℕ) := openPathFlatGaussianWeight (n := m n) q
  let Z (n : ℕ) := ∫ x, g n x
  have hq : 0 ≤ q := by norm_num [q]
  have hq₂ : q < 2 / 3 := by norm_num [q]
  have hq₁ : q < 1 := by norm_num [q]
  have hC : 0 < C := openPathCoercivityConstant_pos hq₂
  have hW₂ (n : ℕ) : 2 ≤ W n := by
    unfold W
    push_cast
    linarith only [Nat.cast_nonneg (α := ℝ) (w n)]
  have hW (n : ℕ) : 1 ≤ W n := by linarith only [hW₂ n]
  have hWidth : Tendsto W atTop atTop := tendsto_natCast_atTop_atTop.comp
    (tendsto_atTop_mono (fun n ↦ Nat.le_add_right (w n) 2) hw)
  have hH (n : ℕ) : Measurable (H n) := measurable_openKernelWideClippedLogPrefactor _ _
  have hLip (n : ℕ) (y : Fin (m n + 1) → ℝ) : |H n y - H n 0| ≤ 76516 * ∑ i, |y i| :=
    abs_openKernelWideClippedLogPrefactor_sub_zero_le _ _ y
  have hZ (n : ℕ) : 0 < Z n := integral_pos_of_measurable_pos volume (measurable_openPathFlatGaussianWeight q (m n))
    (integrable_openPathFlatGaussianWeight hq hq₁ (m n)) (fun _ ↦ Real.exp_pos _)
  have hClip : Tendsto (fun n ↦ (∫ x, |d n x - g n x|) / Z n) atTop (𝓝 0) := hClipped
  have hActual : Tendsto (fun n ↦ (∫ x, |f n x - d n x|) / Z n) atTop (𝓝 0) :=
    tendsto_scaledOpenKernelTwoFifthsDensity_sub_clipped m w hw z hz hRatio
  have hTotal := (hActual.add hClip).const_mul (2 : ℝ)
  simp only [add_zero, mul_zero] at hTotal
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ tvDist_nonneg) ?_ hTotal
  filter_upwards [((Real.tendsto_sqrt_atTop.comp hWidth).const_mul_atTop (half_pos hC)).eventually_ge_atTop 76516]
    with n hL
  have hd := integrable_scaledOpenPathCompensatedDensity hq hq₂ hq hq₂.le (hW n) hL (hH n) (hLip n)
  have hf := integrable_scaledOpenKernelTwoFifthsDensity (n := m n) (w n) (hz n)
  have hg := integrable_openPathFlatGaussianWeight hq hq₁ (m n)
  have hCmb : (∫ x, |f n x - g n x|) ≤
      (∫ x, |f n x - d n x|) + (∫ x, |d n x - g n x|) := by
    have hFD : Integrable (fun x ↦ |f n x - d n x|) := (hf.sub hd).abs
    have hDG : Integrable (fun x ↦ |d n x - g n x|) := (hd.sub hg).abs
    rw [← integral_add hFD hDG]
    exact integral_mono (hf.sub hg).abs (hFD.add hDG) (fun x ↦ abs_sub_le _ _ _)
  unfold scaledOpenPinnedKernelIncrementLaw
  rw [openPinnedKernelIncrementLaw_map_sqrtWidth_eq_twoFifths (hz n),
    openPathFlatQuadraticIncrementLaw_ofLp_eq_normalized_density hq hq₁ (m n) hg]
  have h := tvDist_normalizedPositiveDensityLaw_le volume (measurable_scaledOpenKernelTwoFifthsDensity _ (hz n))
    (measurable_openPathFlatGaussianWeight q (m n)) hf hg (fun _ ↦ openKernelTwoFifthsDensity_pos _ _ _)
    (fun _ ↦ Real.exp_pos _)
  refine h.trans ?_
  change 2 * (∫ x, |f n x - g n x|) / Z n ≤
    2 * ((∫ x, |f n x - d n x|) / Z n + (∫ x, |d n x - g n x|) / Z n)
  rw [← add_div, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hCmb (hZ n).le) (by norm_num)

theorem tendsto_tvDist_openPinnedKernelIncrementLaw_twoFifths
    (m w : ℕ → ℕ) (hw : Tendsto w atTop atTop)
    (z : ℕ → ℂ) (hz : ∀ n, ‖z n‖ ^ 2 = 2 / 5)
    (hScale : Tendsto (fun n ↦ ((m n + 1 : ℕ) : ℝ) *
      Real.sqrt (Real.log ((w n + 2 : ℕ) : ℝ) / ((w n + 2 : ℕ) : ℝ))) atTop (𝓝 0)) :
    Tendsto (fun n ↦ tvDist (scaledOpenPinnedKernelIncrementLaw (w n) (m n) (z n) : Measure (Fin (m n + 1) → ℝ))
      ((openPathFlatQuadraticIncrementLaw (2 / 5) 1 (m n)).map (fun x ↦ x.ofLp))) atTop (𝓝 0) := by
  let q : ℝ := 2 / 5
  let W (n : ℕ) : ℝ := (w n + 2 : ℕ)
  let H (n : ℕ) := openKernelWideClippedLogPrefactor (n := m n) (w n) (z n)
  have hq : 0 ≤ q := by norm_num [q]
  have hq₂ : q < 2 / 3 := by norm_num [q]
  have hW (n : ℕ) : 1 ≤ W n := by unfold W; push_cast; linarith only [Nat.cast_nonneg (α := ℝ) (w n)]
  have hWidth : Tendsto W atTop atTop := tendsto_natCast_atTop_atTop.comp
    (tendsto_atTop_mono (fun n ↦ Nat.le_add_right (w n) 2) hw)
  have hRatio := (openPathGaussianShellCutoff_limits hq (by norm_num [q]) m W hW hWidth hScale).2.2.2.2.2
  exact tendsto_tvDist_openPinnedKernelIncrementLaw_twoFifths_of_density_comparison m w hw z hz hRatio
    (tendsto_openPathCompensatedDensity_integrals_of_sqrtLogWidth hq hq₂ hq hq₂.le
      (by norm_num : (0 : ℝ) ≤ 76516) m W hW hWidth hScale H
      (fun n ↦ measurable_openKernelWideClippedLogPrefactor (w n) (z n))
      (fun n y ↦ abs_openKernelWideClippedLogPrefactor_sub_zero_le (w n) (z n) y)).1

def openPinnedKernelLogMassPathLaw (k n : ℕ) (z : ℂ) : ProbabilityMeasure C(unitInterval, ℝ) :=
  (scaledOpenPinnedKernelIncrementLaw k n z).map
    (quadraticOpenInterpolatedPath n (Real.sqrt (1 / ((n + 1 : ℕ) : ℝ))) ∘ WithLp.toLp 2)

theorem tendsto_openPinnedKernelLogMassPathLaw_twoFifths
    (m w : ℕ → ℕ) (hm : Tendsto m atTop atTop) (hw : Tendsto w atTop atTop)
    (z : ℕ → ℂ) (hz : ∀ n, ‖z n‖ ^ 2 = 2 / 5)
    (hScale : Tendsto (fun n ↦ ((m n + 1 : ℕ) : ℝ) *
      Real.sqrt (Real.log ((w n + 2 : ℕ) : ℝ) / ((w n + 2 : ℕ) : ℝ))) atTop (𝓝 0)) :
    Tendsto (fun n ↦ openPinnedKernelLogMassPathLaw (w n) (m n) (z n))
      atTop (𝓝 (poissonSwitchBrownianPathLaw.map
        (fun f ↦ Real.sqrt ((5 / 2 : ℝ) / poissonSwitchVarianceRate) • f))) := by
  have h := tendsto_openPathInterpolatedLaw_of_tvDist (q := 2 / 5) (by norm_num) (by norm_num) m hm
    (fun n ↦ scaledOpenPinnedKernelIncrementLaw (w n) (m n) (z n))
    (tendsto_tvDist_openPinnedKernelIncrementLaw_twoFifths m w hw z hz hScale)
  have hs : quadraticRingBridgeScale (2 / 5) = Real.sqrt ((5 / 2 : ℝ) / poissonSwitchVarianceRate) := by
    unfold quadraticRingBridgeScale
    congr 1
    field_simp [poissonSwitchVarianceRate_pos.ne']
    norm_num
  rw [hs] at h
  exact h

end NHBandPoisson
