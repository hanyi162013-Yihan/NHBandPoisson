module

public import NHBandPoisson.OpenKernelNearTwoFifthsThreeFifthsReadout
public import NHBandPoisson.OpenPathBoundaryPathIndependence

/-! The open kernel near squared radius 2/5 has a joint limit of the
whole log-mass path and the two endpoint increments. -/

@[expose] public noncomputable section

open Filter MeasureTheory
open scoped Topology BigOperators

namespace NHBandPoisson

open PlanarPoissonSample

theorem eventually_openKernel_scaledRadius_abs_le_of_tendsto
    (w : ℕ → ℕ) (z : ℕ → ℂ) {η : ℝ}
    (hRadius : Tendsto (fun n ↦ Real.sqrt ((w n + 2 : ℕ) : ℝ) * (‖z n‖ ^ 2 - 2 / 5)) atTop (𝓝 η)) :
    ∀ᶠ n in atTop, Real.sqrt ((w n + 2 : ℕ) : ℝ) * |‖z n‖ ^ 2 - 2 / 5| ≤ |η| + 1 := by
  have hAbs := (continuous_abs.tendsto η).comp hRadius
  filter_upwards [hAbs.eventually (Iio_mem_nhds (lt_add_one |η|))] with n hn
  change |Real.sqrt ((w n + 2 : ℕ) : ℝ) * (‖z n‖ ^ 2 - 2 / 5)| < |η| + 1 at hn
  rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)] at hn
  exact hn.le

theorem tendsto_openPinnedKernelPathAndBoundaryPair_nearTwoFifths_of_tv_limit
    (m w : ℕ → ℕ) (hm : Tendsto m atTop atTop) (z : ℕ → ℂ)
    {η : ℝ} (hRadius : Tendsto (fun n ↦ Real.sqrt ((w n + 2 : ℕ) : ℝ) * (‖z n‖ ^ 2 - 2 / 5))
      atTop (𝓝 η))
    (hTV :
      let W (n : ℕ) : ℝ := (w n + 2 : ℕ)
      let v (n : ℕ) := openKernelBoundaryTiltVector (m n) (W n) (‖z n‖ ^ 2)
      Tendsto (fun n ↦ tvDist
        (scaledOpenPinnedKernelIncrementLaw (w n) (m n) (z n) : Measure (Fin (m n + 1) → ℝ))
        (openPathFlatLinearTiltedIncrementLaw (q := 2 / 5) (by norm_num) (by norm_num) (v n)))
        atTop (𝓝 0)) :
    Tendsto (fun n ↦ (scaledOpenPinnedKernelIncrementLaw (w n) (m n) (z n)).map
        (openPathAndBoundaryPair (m n))) atTop
      (𝓝 ((poissonSwitchBrownianPathLaw.map
          (fun f ↦ Real.sqrt ((5 / 2 : ℝ) / poissonSwitchVarianceRate) • f)).prod
        (multivariateGaussianProbabilityLaw (openPathTwoFifthsBoundaryPairMean ((5 / 12) * η))
          openPathTwoFifthsBoundaryPairCovariance))) := by
  let W (n : ℕ) : ℝ := (w n + 2 : ℕ)
  let a (n : ℕ) := ((5 * ‖z n‖ ^ 2 - 2) / 12) * Real.sqrt (W n)
  let v (n : ℕ) := openKernelBoundaryTiltVector (m n) (W n) (‖z n‖ ^ 2)
  let P (n : ℕ) := scaledOpenPinnedKernelIncrementLaw (w n) (m n) (z n)
  let Q (n : ℕ) := openPathFlatLinearTiltedIncrementLaw (q := 2 / 5) (by norm_num) (by norm_num) (v n)
  have ha : Tendsto a atTop (𝓝 ((5 / 12) * η)) :=
    (hRadius.const_mul (5 / 12 : ℝ)).congr fun n ↦ by unfold a W; ring
  let B := |η| + 1
  have hRadius' : ∀ᶠ n in atTop, Real.sqrt (W n) * |‖z n‖ ^ 2 - 2 / 5| ≤ B :=
    eventually_openKernel_scaledRadius_abs_le_of_tendsto w z hRadius
  have hv : ∀ᶠ n in atTop, (∑ i, |(a n • openPathBoundaryDifference (m n)) i|) ≤ (5 / 6) * B := by
    filter_upwards [hRadius'] with n hn
    exact (sum_abs_openKernelBoundaryTiltVector_le _ _ _).trans
      (mul_le_mul_of_nonneg_left hn (by norm_num))
  have hQ := (tendsto_openPathFlatLinearTiltedIncrementLaw_pathAndBoundaryPair m hm ha hv).congr
    fun n ↦ (show (openPathFlatLinearTiltedIncrementLaw (q := 2 / 5) (by norm_num) (by norm_num)
      (a n • openPathBoundaryDifference (m n))).map (openPathAndBoundaryPair (m n)) =
        (Q n).map (openPathAndBoundaryPair (m n)) from rfl)
  have h := tendsto_probabilityMeasure_map_of_tvDist_tendsto_zero P Q (fun n ↦ openPathAndBoundaryPair (m n))
    (fun n ↦ (continuous_openPathAndBoundaryPair (m n)).measurable)
    hTV hQ
  have hs : quadraticRingBridgeScale (2 / 5) = Real.sqrt ((5 / 2 : ℝ) / poissonSwitchVarianceRate) := by
    unfold quadraticRingBridgeScale
    congr 1
    field_simp [poissonSwitchVarianceRate_pos.ne']
    norm_num
  rw [hs] at h
  exact h

theorem tendsto_openPinnedKernelPathAndBoundaryPair_nearTwoFifths_of_threeFifthsWidth
    (m w : ℕ → ℕ) (hm : Tendsto m atTop atTop) (hw : Tendsto w atTop atTop) (z : ℕ → ℂ)
    (hScale : Tendsto (fun n ↦ ((m n + 1 : ℕ) : ℝ) / (((w n + 2 : ℕ) : ℝ) ^ (3 / 5 : ℝ)))
      atTop (𝓝 0))
    {η : ℝ} (hRadius : Tendsto (fun n ↦ Real.sqrt ((w n + 2 : ℕ) : ℝ) * (‖z n‖ ^ 2 - 2 / 5))
      atTop (𝓝 η)) :
    Tendsto (fun n ↦ (scaledOpenPinnedKernelIncrementLaw (w n) (m n) (z n)).map
        (openPathAndBoundaryPair (m n))) atTop
      (𝓝 ((poissonSwitchBrownianPathLaw.map
          (fun f ↦ Real.sqrt ((5 / 2 : ℝ) / poissonSwitchVarianceRate) • f)).prod
        (multivariateGaussianProbabilityLaw (openPathTwoFifthsBoundaryPairMean ((5 / 12) * η))
          openPathTwoFifthsBoundaryPairCovariance))) := by
  refine tendsto_openPinnedKernelPathAndBoundaryPair_nearTwoFifths_of_tv_limit m w hm z hRadius ?_
  exact tendsto_tvDist_openPinnedKernelIncrementLaw_nearTwoFifths_of_threeFifthsWidth m w hw z hScale
    (by positivity : 0 ≤ |η| + 1) (eventually_openKernel_scaledRadius_abs_le_of_tendsto w z hRadius)

end NHBandPoisson
