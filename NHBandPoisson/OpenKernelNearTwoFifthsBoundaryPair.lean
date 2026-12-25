module

public import NHBandPoisson.OpenKernelNearTwoFifthsPathObservations
public import NHBandPoisson.OpenPathTwoFifthsBoundaryPairLimit

/-! The actual boundary increment pair detects the changing radius
through an opposite mean shift at its two ends. -/

@[expose] public noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace NHBandPoisson

theorem tendsto_openPinnedKernelBoundaryPair_nearTwoFifths_of_sqrtWidth
    (m w : ℕ → ℕ) (hm : Tendsto m atTop atTop) (hw : Tendsto w atTop atTop) (z : ℕ → ℂ)
    (hScale : Tendsto (fun n ↦ ((m n + 1 : ℕ) : ℝ) / Real.sqrt ((w n + 2 : ℕ) : ℝ)) atTop (𝓝 0))
    {η : ℝ} (hRadius : Tendsto (fun n ↦ Real.sqrt ((w n + 2 : ℕ) : ℝ) * (‖z n‖ ^ 2 - 2 / 5)) atTop (𝓝 η)) :
    Tendsto (fun n ↦ (scaledOpenPinnedKernelIncrementLaw (w n) (m n) (z n)).map openPathBoundaryPair) atTop
      (𝓝 (multivariateGaussianProbabilityLaw (openPathTwoFifthsBoundaryPairMean ((5 / 12) * η))
        openPathTwoFifthsBoundaryPairCovariance)) := by
  let W (n : ℕ) : ℝ := (w n + 2 : ℕ)
  let a (n : ℕ) := ((5 * ‖z n‖ ^ 2 - 2) / 12) * Real.sqrt (W n)
  let v (n : ℕ) := openKernelBoundaryTiltVector (m n) (W n) (‖z n‖ ^ 2)
  let P (n : ℕ) := scaledOpenPinnedKernelIncrementLaw (w n) (m n) (z n)
  let Q (n : ℕ) := openPathFlatLinearTiltedIncrementLaw (q := 2 / 5) (by norm_num) (by norm_num) (v n)
  have ha : Tendsto a atTop (𝓝 ((5 / 12) * η)) := (hRadius.const_mul (5 / 12 : ℝ)).congr
    fun n ↦ by unfold a W; ring
  have hQ := (tendsto_openPathFlatLinearTiltedIncrementLaw_boundaryPair m hm ha).congr fun n ↦
    (show (openPathFlatLinearTiltedIncrementLaw (q := 2 / 5) (by norm_num) (by norm_num)
      (a n • openPathBoundaryDifference (m n))).map openPathBoundaryPair = (Q n).map openPathBoundaryPair from rfl)
  let B := |η| + 1
  have hB : 0 ≤ B := by unfold B; positivity
  have hRadius' : ∀ᶠ n in atTop, Real.sqrt (W n) * |‖z n‖ ^ 2 - 2 / 5| ≤ B := by
    have hAbs := (continuous_abs.tendsto η).comp hRadius
    filter_upwards [hAbs.eventually (Iio_mem_nhds (lt_add_one |η|))] with n hn
    change |Real.sqrt (W n) * (‖z n‖ ^ 2 - 2 / 5)| < B at hn
    rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)] at hn
    exact hn.le
  exact tendsto_probabilityMeasure_map_of_tvDist_tendsto_zero P Q (fun _ ↦ openPathBoundaryPair)
    (fun n ↦ (continuous_openPathBoundaryPair (m n)).measurable)
    (tendsto_tvDist_openPinnedKernelIncrementLaw_nearTwoFifths_of_sqrtWidth m w hw z hScale hB hRadius') hQ

theorem tendsto_openPinnedKernelBoundaryPair_nearTwoFifths
    (m w : ℕ → ℕ) (hm : Tendsto m atTop atTop) (hw : Tendsto w atTop atTop) (z : ℕ → ℂ)
    (hScale : Tendsto (fun n ↦ ((m n + 1 : ℕ) : ℝ) * Real.log ((w n + 2 : ℕ) : ℝ) /
      Real.sqrt ((w n + 2 : ℕ) : ℝ)) atTop (𝓝 0))
    {η : ℝ} (hRadius : Tendsto (fun n ↦ Real.sqrt ((w n + 2 : ℕ) : ℝ) * (‖z n‖ ^ 2 - 2 / 5)) atTop (𝓝 η)) :
    Tendsto (fun n ↦ (scaledOpenPinnedKernelIncrementLaw (w n) (m n) (z n)).map openPathBoundaryPair) atTop
      (𝓝 (multivariateGaussianProbabilityLaw (openPathTwoFifthsBoundaryPairMean ((5 / 12) * η))
        openPathTwoFifthsBoundaryPairCovariance)) := by
  let W (n : ℕ) : ℝ := (w n + 2 : ℕ)
  have hWidth : Tendsto W atTop atTop := tendsto_natCast_atTop_atTop.comp
    (tendsto_atTop_mono (fun n ↦ Nat.le_add_right (w n) 2) hw)
  have hMS : Tendsto (fun n ↦ ((m n + 1 : ℕ) : ℝ) / Real.sqrt (W n)) atTop (𝓝 0) := by
    have h := hScale.mul (tendsto_inv_atTop_zero.comp (Real.tendsto_log_atTop.comp hWidth))
    simp only [mul_zero] at h
    refine h.congr fun n ↦ ?_
    change (((m n + 1 : ℕ) : ℝ) * Real.log (W n) / Real.sqrt (W n)) * (Real.log (W n))⁻¹ = _
    have hL : 0 < Real.log (W n) := Real.log_pos (by unfold W; push_cast; linarith only [Nat.cast_nonneg (α := ℝ) (w n)])
    field_simp [hL.ne']
  exact tendsto_openPinnedKernelBoundaryPair_nearTwoFifths_of_sqrtWidth m w hm hw z hMS hRadius

end NHBandPoisson
