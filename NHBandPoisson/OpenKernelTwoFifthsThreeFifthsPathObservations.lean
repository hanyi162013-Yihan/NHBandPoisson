module

public import NHBandPoisson.OpenKernelTwoFifthsThreeFifthsWidth
public import NHBandPoisson.OpenKernelTwoFifthsPathObservations

/-! The endpoint and upper maximum readouts in the longer open window. -/

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped Topology

namespace NHBandPoisson

theorem tendsto_openPinnedKernelEndpointLogRatio_twoFifths_of_threeFifthsWidth
    (m w : ℕ → ℕ) (hm : Tendsto m atTop atTop) (hw : Tendsto w atTop atTop)
    (z : ℕ → ℂ) (hz : ∀ n, ‖z n‖ ^ 2 = 2 / 5)
    (hScale : Tendsto (fun n ↦ ((m n + 1 : ℕ) : ℝ) / (((w n + 2 : ℕ) : ℝ) ^ (3 / 5 : ℝ)))
      atTop (𝓝 0)) :
    Tendsto (fun n ↦ ProbabilityMeasure.map (⟨openMatrixLaw (w n + 2) (m n + 2), inferInstance⟩ :
        ProbabilityMeasure (BandMatrix (w n + 2) (m n + 2))) (scaledOpenPinnedKernelEndpoint (w n) (m n) (z n)))
      atTop (𝓝 (⟨gaussianReal 0 (5 / 2 : ℝ).toNNReal, inferInstance⟩ : ProbabilityMeasure ℝ)) :=
  tendsto_openPinnedKernelEndpointLogRatio_twoFifths_of_path_limit m w z
    (tendsto_openPinnedKernelLogMassPathLaw_twoFifths_of_threeFifthsWidth m w hm hw z hz hScale)

theorem tendsto_openPinnedKernelLogMassUpperMaximum_twoFifths_of_threeFifthsWidth
    (m w : ℕ → ℕ) (hm : Tendsto m atTop atTop) (hw : Tendsto w atTop atTop)
    (z : ℕ → ℂ) (hz : ∀ n, ‖z n‖ ^ 2 = 2 / 5)
    (hScale : Tendsto (fun n ↦ ((m n + 1 : ℕ) : ℝ) / (((w n + 2 : ℕ) : ℝ) ^ (3 / 5 : ℝ)))
      atTop (𝓝 0)) :
    Tendsto (fun n ↦ (openPinnedKernelLogMassPathLaw (w n) (m n) (z n)).map unitIntervalSupremum)
      atTop (𝓝 (ProbabilityMeasure.map (⟨gaussianReal 0 (5 / 2 : ℝ).toNNReal, inferInstance⟩ : ProbabilityMeasure ℝ)
        (fun t ↦ |t|))) :=
  tendsto_openPinnedKernelLogMassUpperMaximum_twoFifths_of_path_limit m w z
    (tendsto_openPinnedKernelLogMassPathLaw_twoFifths_of_threeFifthsWidth m w hm hw z hz hScale)

end NHBandPoisson
