module

public import NHBandPoisson.OpenKernelNearTwoFifthsThreeFifthsWidth
public import NHBandPoisson.OpenKernelNearTwoFifthsBoundaryPair
public import NHBandPoisson.OpenKernelTwoFifthsPathObservations

/-! The varying-radius path and boundary readouts in the wider window. -/

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped Topology

namespace NHBandPoisson

theorem tendsto_openPinnedKernelEndpointLogRatio_nearTwoFifths_of_threeFifthsWidth
    (m w : ℕ → ℕ) (hm : Tendsto m atTop atTop) (hw : Tendsto w atTop atTop)
    (z : ℕ → ℂ)
    (hScale : Tendsto (fun n ↦ ((m n + 1 : ℕ) : ℝ) / (((w n + 2 : ℕ) : ℝ) ^ (3 / 5 : ℝ)))
      atTop (𝓝 0))
    {B : ℝ} (hB : 0 ≤ B)
    (hRadius : ∀ᶠ n in atTop, Real.sqrt ((w n + 2 : ℕ) : ℝ) * |‖z n‖ ^ 2 - 2 / 5| ≤ B) :
    Tendsto (fun n ↦ ProbabilityMeasure.map (⟨openMatrixLaw (w n + 2) (m n + 2), inferInstance⟩ :
        ProbabilityMeasure (BandMatrix (w n + 2) (m n + 2))) (scaledOpenPinnedKernelEndpoint (w n) (m n) (z n)))
      atTop (𝓝 (⟨gaussianReal 0 (5 / 2 : ℝ).toNNReal, inferInstance⟩ : ProbabilityMeasure ℝ)) :=
  tendsto_openPinnedKernelEndpointLogRatio_twoFifths_of_path_limit m w z
    (tendsto_openPinnedKernelLogMassPathLaw_nearTwoFifths_of_threeFifthsWidth m w hm hw z hScale hB hRadius)

theorem tendsto_openPinnedKernelLogMassUpperMaximum_nearTwoFifths_of_threeFifthsWidth
    (m w : ℕ → ℕ) (hm : Tendsto m atTop atTop) (hw : Tendsto w atTop atTop)
    (z : ℕ → ℂ)
    (hScale : Tendsto (fun n ↦ ((m n + 1 : ℕ) : ℝ) / (((w n + 2 : ℕ) : ℝ) ^ (3 / 5 : ℝ)))
      atTop (𝓝 0))
    {B : ℝ} (hB : 0 ≤ B)
    (hRadius : ∀ᶠ n in atTop, Real.sqrt ((w n + 2 : ℕ) : ℝ) * |‖z n‖ ^ 2 - 2 / 5| ≤ B) :
    Tendsto (fun n ↦ (openPinnedKernelLogMassPathLaw (w n) (m n) (z n)).map unitIntervalSupremum)
      atTop (𝓝 (ProbabilityMeasure.map (⟨gaussianReal 0 (5 / 2 : ℝ).toNNReal, inferInstance⟩ : ProbabilityMeasure ℝ)
        (fun t ↦ |t|))) :=
  tendsto_openPinnedKernelLogMassUpperMaximum_twoFifths_of_path_limit m w z
    (tendsto_openPinnedKernelLogMassPathLaw_nearTwoFifths_of_threeFifthsWidth m w hm hw z hScale hB hRadius)

theorem tendsto_openPinnedKernelBoundaryPair_nearTwoFifths_of_threeFifthsWidth
    (m w : ℕ → ℕ) (hm : Tendsto m atTop atTop) (hw : Tendsto w atTop atTop) (z : ℕ → ℂ)
    (hScale : Tendsto (fun n ↦ ((m n + 1 : ℕ) : ℝ) / (((w n + 2 : ℕ) : ℝ) ^ (3 / 5 : ℝ)))
      atTop (𝓝 0))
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
    (tendsto_tvDist_openPinnedKernelIncrementLaw_nearTwoFifths_of_threeFifthsWidth m w hw z hScale hB hRadius') hQ

end NHBandPoisson
