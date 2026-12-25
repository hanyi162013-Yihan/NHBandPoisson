module

public import NHBandPoisson.OpenKernelNearTwoFifthsLogSquaredWidth
public import NHBandPoisson.OpenKernelNearTwoFifthsConditionedPath

/-! The Brownian path and its joint boundary limit hold throughout
the logarithmic width range. -/

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped Topology

namespace NHBandPoisson

open PlanarPoissonSample

theorem tendsto_openPinnedKernelEndpointLogRatio_nearTwoFifths_of_logSquaredWidth
    (m w : ℕ → ℕ) (hm : Tendsto m atTop atTop) (hw : Tendsto w atTop atTop)
    (z : ℕ → ℂ)
    (hScale : Tendsto (fun n ↦ ((m n + 1 : ℕ) : ℝ) * Real.log ((w n + 2 : ℕ) : ℝ) ^ 2 /
      ((w n + 2 : ℕ) : ℝ)) atTop (𝓝 0))
    {B : ℝ} (hB : 0 ≤ B)
    (hRadius : ∀ᶠ n in atTop, Real.sqrt ((w n + 2 : ℕ) : ℝ) * |‖z n‖ ^ 2 - 2 / 5| ≤ B) :
    Tendsto (fun n ↦ ProbabilityMeasure.map (⟨openMatrixLaw (w n + 2) (m n + 2), inferInstance⟩ :
        ProbabilityMeasure (BandMatrix (w n + 2) (m n + 2))) (scaledOpenPinnedKernelEndpoint (w n) (m n) (z n)))
      atTop (𝓝 (⟨gaussianReal 0 (5 / 2 : ℝ).toNNReal, inferInstance⟩ : ProbabilityMeasure ℝ)) :=
  tendsto_openPinnedKernelEndpointLogRatio_twoFifths_of_path_limit m w z
    (tendsto_openPinnedKernelLogMassPathLaw_nearTwoFifths_of_logSquaredWidth m w hm hw z hScale hB hRadius)

theorem tendsto_openPinnedKernelLogMassUpperMaximum_nearTwoFifths_of_logSquaredWidth
    (m w : ℕ → ℕ) (hm : Tendsto m atTop atTop) (hw : Tendsto w atTop atTop)
    (z : ℕ → ℂ)
    (hScale : Tendsto (fun n ↦ ((m n + 1 : ℕ) : ℝ) * Real.log ((w n + 2 : ℕ) : ℝ) ^ 2 /
      ((w n + 2 : ℕ) : ℝ)) atTop (𝓝 0))
    {B : ℝ} (hB : 0 ≤ B)
    (hRadius : ∀ᶠ n in atTop, Real.sqrt ((w n + 2 : ℕ) : ℝ) * |‖z n‖ ^ 2 - 2 / 5| ≤ B) :
    Tendsto (fun n ↦ (openPinnedKernelLogMassPathLaw (w n) (m n) (z n)).map unitIntervalSupremum)
      atTop (𝓝 (ProbabilityMeasure.map (⟨gaussianReal 0 (5 / 2 : ℝ).toNNReal, inferInstance⟩ : ProbabilityMeasure ℝ)
        (fun t ↦ |t|))) :=
  tendsto_openPinnedKernelLogMassUpperMaximum_twoFifths_of_path_limit m w z
    (tendsto_openPinnedKernelLogMassPathLaw_nearTwoFifths_of_logSquaredWidth m w hm hw z hScale hB hRadius)

theorem tendsto_openPinnedKernelBoundaryPair_nearTwoFifths_of_logSquaredWidth
    (m w : ℕ → ℕ) (hm : Tendsto m atTop atTop) (hw : Tendsto w atTop atTop) (z : ℕ → ℂ)
    (hScale : Tendsto (fun n ↦ ((m n + 1 : ℕ) : ℝ) * Real.log ((w n + 2 : ℕ) : ℝ) ^ 2 /
      ((w n + 2 : ℕ) : ℝ)) atTop (𝓝 0))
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
  have hRadius' : ∀ᶠ n in atTop, Real.sqrt (W n) * |‖z n‖ ^ 2 - 2 / 5| ≤ B :=
    eventually_openKernel_scaledRadius_abs_le_of_tendsto w z hRadius
  exact tendsto_probabilityMeasure_map_of_tvDist_tendsto_zero P Q (fun _ ↦ openPathBoundaryPair)
    (fun n ↦ (continuous_openPathBoundaryPair (m n)).measurable)
    (tendsto_tvDist_openPinnedKernelIncrementLaw_nearTwoFifths_of_logSquaredWidth m w hm hw z hScale hB hRadius') hQ

theorem tendsto_openPinnedKernelPathAndBoundaryPair_nearTwoFifths_of_logSquaredWidth
    (m w : ℕ → ℕ) (hm : Tendsto m atTop atTop) (hw : Tendsto w atTop atTop) (z : ℕ → ℂ)
    (hScale : Tendsto (fun n ↦ ((m n + 1 : ℕ) : ℝ) * Real.log ((w n + 2 : ℕ) : ℝ) ^ 2 /
      ((w n + 2 : ℕ) : ℝ)) atTop (𝓝 0))
    {η : ℝ} (hRadius : Tendsto (fun n ↦ Real.sqrt ((w n + 2 : ℕ) : ℝ) * (‖z n‖ ^ 2 - 2 / 5))
      atTop (𝓝 η)) :
    Tendsto (fun n ↦ (scaledOpenPinnedKernelIncrementLaw (w n) (m n) (z n)).map
        (openPathAndBoundaryPair (m n))) atTop
      (𝓝 ((poissonSwitchBrownianPathLaw.map
          (fun f ↦ Real.sqrt ((5 / 2 : ℝ) / poissonSwitchVarianceRate) • f)).prod
        (multivariateGaussianProbabilityLaw (openPathTwoFifthsBoundaryPairMean ((5 / 12) * η))
          openPathTwoFifthsBoundaryPairCovariance))) := by
  refine tendsto_openPinnedKernelPathAndBoundaryPair_nearTwoFifths_of_tv_limit m w hm z hRadius ?_
  exact tendsto_tvDist_openPinnedKernelIncrementLaw_nearTwoFifths_of_logSquaredWidth m w hm hw z hScale
    (by positivity : 0 ≤ |η| + 1) (eventually_openKernel_scaledRadius_abs_le_of_tendsto w z hRadius)

theorem tendsto_openPinnedKernelPath_given_boundaryPair_nearTwoFifths_of_logSquaredWidth
    (m w : ℕ → ℕ) (hm : Tendsto m atTop atTop) (hw : Tendsto w atTop atTop) (z : ℕ → ℂ)
    (hScale : Tendsto (fun n ↦ ((m n + 1 : ℕ) : ℝ) * Real.log ((w n + 2 : ℕ) : ℝ) ^ 2 /
      ((w n + 2 : ℕ) : ℝ)) atTop (𝓝 0))
    {η : ℝ} (hRadius : Tendsto (fun n ↦ Real.sqrt ((w n + 2 : ℕ) : ℝ) * (‖z n‖ ^ 2 - 2 / 5))
      atTop (𝓝 η))
    {E : Set (EuclideanSpace ℝ (Fin 2))} (hE : MeasurableSet E)
    (hNull : ProbabilityTheory.multivariateGaussian (openPathTwoFifthsBoundaryPairMean ((5 / 12) * η))
      openPathTwoFifthsBoundaryPairCovariance (frontier E) = 0)
    (hPos : 0 < (ProbabilityTheory.multivariateGaussian (openPathTwoFifthsBoundaryPairMean ((5 / 12) * η))
      openPathTwoFifthsBoundaryPairCovariance).real E) :
    Tendsto (fun n ↦ conditionedObservationLaw (scaledOpenPinnedKernelIncrementLaw (w n) (m n) (z n) :
          Measure (Fin (m n + 1) → ℝ))
        (measurable_fst.comp (continuous_openPathAndBoundaryPair (m n)).measurable)
        (openPathBoundaryPair ⁻¹' E)) atTop
      (𝓝 (poissonSwitchBrownianPathLaw.map
        (fun f ↦ Real.sqrt ((5 / 2 : ℝ) / poissonSwitchVarianceRate) • f))) :=
  tendsto_openPinnedKernelPath_given_boundaryPair_of_joint_limit m w z
    (tendsto_openPinnedKernelPathAndBoundaryPair_nearTwoFifths_of_logSquaredWidth m w hm hw z hScale hRadius)
    hE hNull hPos

theorem tendsto_openPinnedKernelPath_given_boundaryRectangle_nearTwoFifths_of_logSquaredWidth
    (m w : ℕ → ℕ) (hm : Tendsto m atTop atTop) (hw : Tendsto w atTop atTop) (z : ℕ → ℂ)
    (hScale : Tendsto (fun n ↦ ((m n + 1 : ℕ) : ℝ) * Real.log ((w n + 2 : ℕ) : ℝ) ^ 2 /
      ((w n + 2 : ℕ) : ℝ)) atTop (𝓝 0))
    {η : ℝ} (hRadius : Tendsto (fun n ↦ Real.sqrt ((w n + 2 : ℕ) : ℝ) * (‖z n‖ ^ 2 - 2 / 5))
      atTop (𝓝 η))
    {l₀ r₀ l₁ r₁ : ℝ} (h₀ : l₀ < r₀) (h₁ : l₁ < r₁) :
    Tendsto (fun n ↦ conditionedObservationLaw (scaledOpenPinnedKernelIncrementLaw (w n) (m n) (z n) :
          Measure (Fin (m n + 1) → ℝ))
        (measurable_fst.comp (continuous_openPathAndBoundaryPair (m n)).measurable)
        (openPathBoundaryPair ⁻¹' openPathBoundaryPairRectangle l₀ r₀ l₁ r₁)) atTop
      (𝓝 (poissonSwitchBrownianPathLaw.map
        (fun f ↦ Real.sqrt ((5 / 2 : ℝ) / poissonSwitchVarianceRate) • f))) :=
  tendsto_openPinnedKernelPath_given_boundaryPair_nearTwoFifths_of_logSquaredWidth m w hm hw z hScale hRadius
    (measurableSet_openPathBoundaryPairRectangle l₀ r₀ l₁ r₁)
    (openPathTwoFifthsBoundaryPairLaw_rectangle_null_frontier ((5 / 12) * η) h₀ h₁)
    (openPathTwoFifthsBoundaryPairLaw_rectangle_pos ((5 / 12) * η) h₀ h₁)

end NHBandPoisson
