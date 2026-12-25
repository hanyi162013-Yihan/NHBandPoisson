module

public import NHBandPoisson.OpenKernelNearTwoFifthsBrownianLimit
public import NHBandPoisson.OpenKernelTwoFifthsPathObservations

/-! Endpoint and upper maximum readouts at varying spectral radius. -/

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped Topology

namespace NHBandPoisson

theorem tendsto_openPinnedKernelEndpointLogRatio_nearTwoFifths
    (m w : ℕ → ℕ) (hm : Tendsto m atTop atTop) (hw : Tendsto w atTop atTop)
    (z : ℕ → ℂ)
    (hScale : Tendsto (fun n ↦ ((m n + 1 : ℕ) : ℝ) * Real.log ((w n + 2 : ℕ) : ℝ) /
      Real.sqrt ((w n + 2 : ℕ) : ℝ)) atTop (𝓝 0))
    {B : ℝ} (hB : 0 ≤ B)
    (hRadius : ∀ᶠ n in atTop, Real.sqrt ((w n + 2 : ℕ) : ℝ) * |‖z n‖ ^ 2 - 2 / 5| ≤ B) :
    Tendsto (fun n ↦ ProbabilityMeasure.map (⟨openMatrixLaw (w n + 2) (m n + 2), inferInstance⟩ :
        ProbabilityMeasure (BandMatrix (w n + 2) (m n + 2))) (scaledOpenPinnedKernelEndpoint (w n) (m n) (z n)))
      atTop (𝓝 (⟨gaussianReal 0 (5 / 2 : ℝ).toNNReal, inferInstance⟩ : ProbabilityMeasure ℝ)) :=
  tendsto_openPinnedKernelEndpointLogRatio_twoFifths_of_path_limit m w z
    (tendsto_openPinnedKernelLogMassPathLaw_nearTwoFifths m w hm hw z hScale hB hRadius)

theorem tendsto_openPinnedKernelLogMassUpperMaximum_nearTwoFifths
    (m w : ℕ → ℕ) (hm : Tendsto m atTop atTop) (hw : Tendsto w atTop atTop)
    (z : ℕ → ℂ)
    (hScale : Tendsto (fun n ↦ ((m n + 1 : ℕ) : ℝ) * Real.log ((w n + 2 : ℕ) : ℝ) /
      Real.sqrt ((w n + 2 : ℕ) : ℝ)) atTop (𝓝 0))
    {B : ℝ} (hB : 0 ≤ B)
    (hRadius : ∀ᶠ n in atTop, Real.sqrt ((w n + 2 : ℕ) : ℝ) * |‖z n‖ ^ 2 - 2 / 5| ≤ B) :
    Tendsto (fun n ↦ (openPinnedKernelLogMassPathLaw (w n) (m n) (z n)).map unitIntervalSupremum)
      atTop (𝓝 (ProbabilityMeasure.map (⟨gaussianReal 0 (5 / 2 : ℝ).toNNReal, inferInstance⟩ : ProbabilityMeasure ℝ)
        (fun t ↦ |t|))) :=
  tendsto_openPinnedKernelLogMassUpperMaximum_twoFifths_of_path_limit m w z
    (tendsto_openPinnedKernelLogMassPathLaw_nearTwoFifths m w hm hw z hScale hB hRadius)

theorem tendsto_openPinnedKernelEndpointLogRatio_nearTwoFifths_of_sqrtWidth
    (m w : ℕ → ℕ) (hm : Tendsto m atTop atTop) (hw : Tendsto w atTop atTop)
    (z : ℕ → ℂ)
    (hScale : Tendsto (fun n ↦ ((m n + 1 : ℕ) : ℝ) / Real.sqrt ((w n + 2 : ℕ) : ℝ)) atTop (𝓝 0))
    {B : ℝ} (hB : 0 ≤ B)
    (hRadius : ∀ᶠ n in atTop, Real.sqrt ((w n + 2 : ℕ) : ℝ) * |‖z n‖ ^ 2 - 2 / 5| ≤ B) :
    Tendsto (fun n ↦ ProbabilityMeasure.map (⟨openMatrixLaw (w n + 2) (m n + 2), inferInstance⟩ :
        ProbabilityMeasure (BandMatrix (w n + 2) (m n + 2))) (scaledOpenPinnedKernelEndpoint (w n) (m n) (z n)))
      atTop (𝓝 (⟨gaussianReal 0 (5 / 2 : ℝ).toNNReal, inferInstance⟩ : ProbabilityMeasure ℝ)) :=
  tendsto_openPinnedKernelEndpointLogRatio_twoFifths_of_path_limit m w z
    (tendsto_openPinnedKernelLogMassPathLaw_nearTwoFifths_of_sqrtWidth m w hm hw z hScale hB hRadius)

theorem tendsto_openPinnedKernelLogMassUpperMaximum_nearTwoFifths_of_sqrtWidth
    (m w : ℕ → ℕ) (hm : Tendsto m atTop atTop) (hw : Tendsto w atTop atTop)
    (z : ℕ → ℂ)
    (hScale : Tendsto (fun n ↦ ((m n + 1 : ℕ) : ℝ) / Real.sqrt ((w n + 2 : ℕ) : ℝ)) atTop (𝓝 0))
    {B : ℝ} (hB : 0 ≤ B)
    (hRadius : ∀ᶠ n in atTop, Real.sqrt ((w n + 2 : ℕ) : ℝ) * |‖z n‖ ^ 2 - 2 / 5| ≤ B) :
    Tendsto (fun n ↦ (openPinnedKernelLogMassPathLaw (w n) (m n) (z n)).map unitIntervalSupremum)
      atTop (𝓝 (ProbabilityMeasure.map (⟨gaussianReal 0 (5 / 2 : ℝ).toNNReal, inferInstance⟩ : ProbabilityMeasure ℝ)
        (fun t ↦ |t|))) :=
  tendsto_openPinnedKernelLogMassUpperMaximum_twoFifths_of_path_limit m w z
    (tendsto_openPinnedKernelLogMassPathLaw_nearTwoFifths_of_sqrtWidth m w hm hw z hScale hB hRadius)

end NHBandPoisson
