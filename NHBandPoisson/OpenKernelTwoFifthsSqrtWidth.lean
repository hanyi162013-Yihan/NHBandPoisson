module

public import NHBandPoisson.OpenKernelTwoFifthsBrownian
public import NHBandPoisson.OpenPathCompensatedSqrtWidth

/-! The actual row-deleted kernel's Gaussian and Brownian limits under
the square-root width condition. -/

@[expose] public noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace NHBandPoisson

open PlanarPoissonSample

theorem tendsto_openKernelTwoFifths_density_comparison_of_sqrtWidth
    (m w : ℕ → ℕ) (hw : Tendsto w atTop atTop)
    (z : ℕ → ℂ) (_hz : ∀ n, ‖z n‖ ^ 2 = 2 / 5)
    (hScale : Tendsto (fun n ↦ ((m n + 1 : ℕ) : ℝ) / Real.sqrt ((w n + 2 : ℕ) : ℝ)) atTop (𝓝 0)) :
    let q : ℝ := 2 / 5
    let d (n : ℕ) := scaledOpenPathCompensatedDensity (n := m n) q q ((w n + 2 : ℕ) : ℝ)
      (openKernelWideClippedLogPrefactor (w n) (z n))
    let g (n : ℕ) := openPathFlatGaussianWeight (n := m n) q
    Tendsto (fun n ↦ ((m n + 1 : ℕ) : ℝ) / ((w n + 2 : ℕ) : ℝ)) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ (∫ x, |d n x - g n x|) / ∫ x, g n x) atTop (𝓝 0) := by
  let W (n : ℕ) : ℝ := (w n + 2 : ℕ)
  let q : ℝ := 2 / 5
  let H (n : ℕ) := openKernelWideClippedLogPrefactor (n := m n) (w n) (z n)
  have hW (n : ℕ) : 1 ≤ W n := by
    unfold W
    push_cast
    linarith only [Nat.cast_nonneg (α := ℝ) (w n)]
  have hWidth : Tendsto W atTop atTop := tendsto_natCast_atTop_atTop.comp
    (tendsto_atTop_mono (fun n ↦ Nat.le_add_right (w n) 2) hw)
  have hRatio : Tendsto (fun n ↦ ((m n + 1 : ℕ) : ℝ) / W n) atTop (𝓝 0) := by
    have h := hScale.mul (tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp hWidth))
    rw [mul_zero] at h
    refine h.congr fun n ↦ ?_
    have hWp := zero_lt_one.trans_le (hW n)
    have hs := Real.sqrt_pos.mpr hWp
    change (((m n + 1 : ℕ) : ℝ) / Real.sqrt (W n)) * (Real.sqrt (W n))⁻¹ =
      ((m n + 1 : ℕ) : ℝ) / W n
    calc
      _ = ((m n + 1 : ℕ) : ℝ) / (Real.sqrt (W n)) ^ 2 := by field_simp [hs.ne']
      _ = _ := by rw [Real.sq_sqrt hWp.le]
  exact ⟨hRatio, tendsto_openPathCompensatedDensity_integral_abs_sub_of_sqrtWidth (q := q) (r := q)
      (by norm_num [q]) (by norm_num [q]) (by norm_num [q]) (by norm_num [q]) (by norm_num : (0 : ℝ) ≤ 76516)
      m W hW hWidth hScale H (fun n ↦ measurable_openKernelWideClippedLogPrefactor (w n) (z n))
      (fun n y ↦ abs_openKernelWideClippedLogPrefactor_sub_zero_le (w n) (z n) y)⟩

theorem tendsto_tvDist_openPinnedKernelIncrementLaw_twoFifths_of_sqrtWidth
    (m w : ℕ → ℕ) (hw : Tendsto w atTop atTop)
    (z : ℕ → ℂ) (hz : ∀ n, ‖z n‖ ^ 2 = 2 / 5)
    (hScale : Tendsto (fun n ↦ ((m n + 1 : ℕ) : ℝ) / Real.sqrt ((w n + 2 : ℕ) : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ tvDist (scaledOpenPinnedKernelIncrementLaw (w n) (m n) (z n) : Measure (Fin (m n + 1) → ℝ))
      ((openPathFlatQuadraticIncrementLaw (2 / 5) 1 (m n)).map (fun x ↦ x.ofLp))) atTop (𝓝 0) := by
  obtain ⟨hRatio, hClipped⟩ := tendsto_openKernelTwoFifths_density_comparison_of_sqrtWidth m w hw z hz hScale
  exact tendsto_tvDist_openPinnedKernelIncrementLaw_twoFifths_of_density_comparison m w hw z hz hRatio hClipped

theorem tendsto_openPinnedKernelLogMassPathLaw_twoFifths_of_sqrtWidth
    (m w : ℕ → ℕ) (hm : Tendsto m atTop atTop) (hw : Tendsto w atTop atTop)
    (z : ℕ → ℂ) (hz : ∀ n, ‖z n‖ ^ 2 = 2 / 5)
    (hScale : Tendsto (fun n ↦ ((m n + 1 : ℕ) : ℝ) / Real.sqrt ((w n + 2 : ℕ) : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ openPinnedKernelLogMassPathLaw (w n) (m n) (z n))
      atTop (𝓝 (poissonSwitchBrownianPathLaw.map
        (fun f ↦ Real.sqrt ((5 / 2 : ℝ) / poissonSwitchVarianceRate) • f))) := by
  have h := tendsto_openPathInterpolatedLaw_of_tvDist (q := 2 / 5) (by norm_num) (by norm_num) m hm
    (fun n ↦ scaledOpenPinnedKernelIncrementLaw (w n) (m n) (z n))
    (tendsto_tvDist_openPinnedKernelIncrementLaw_twoFifths_of_sqrtWidth m w hw z hz hScale)
  have hs : quadraticRingBridgeScale (2 / 5) = Real.sqrt ((5 / 2 : ℝ) / poissonSwitchVarianceRate) := by
    unfold quadraticRingBridgeScale
    congr 1
    field_simp [poissonSwitchVarianceRate_pos.ne']
    norm_num
  rw [hs] at h
  exact h

end NHBandPoisson
