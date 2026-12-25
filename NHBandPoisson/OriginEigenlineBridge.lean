module

public import NHBandPoisson.OriginProfileObservations
public import NHBandPoisson.LemmaTwoThree

/-! The bridge and block-mass limits for the actual pointwise eigenline kernels. -/

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped Topology ENNReal

namespace NHBandPoisson

/-- Cyclic increments read from the right pointwise eigenline law. -/
def rightEigenlineIncrementLaw (m n : ℕ) (hn : 4 ≤ n + 1) (z : ℂ) :
    ProbabilityMeasure (RingIncrements (n + 1)) := by
  letI := isMarkovKernel_rightPointwiseEigenlineKernel (m + 1) n hn
  exact ProbabilityMeasure.map ⟨rightPointwiseEigenlineKernel (m + 1) n z, inferInstance⟩
    (pinnedIncrementEquiv n ∘ markedLogMassProfile)

theorem rightEigenlineIncrementLaw_eq_profile (m n : ℕ) (hn : 4 ≤ n + 1) (z : ℂ) (hz : ‖z‖ ≤ 1) :
    rightEigenlineIncrementLaw m n hn z = pointwisePinnedIncrementProbabilityLaw m n hn z := by
  apply ProbabilityMeasure.toMeasure_injective
  change (rightPointwiseEigenlineKernel (m + 1) n z).map
      (pinnedIncrementEquiv n ∘ markedLogMassProfile) =
    (pinnedLogProfileLaw (m + 1) n z).map (pinnedIncrementEquiv n)
  rw [← Measure.map_map (pinnedIncrementEquiv n).continuous.measurable measurable_markedLogMassProfile,
    map_rightPointwiseEigenlineKernel_markedLogMassProfile (m + 1) n hn z hz]

/-- Cyclic increments read from the left pointwise eigenline law. -/
def leftEigenlineIncrementLaw (m n : ℕ) (hn : 4 ≤ n + 1) (z : ℂ) :
    ProbabilityMeasure (RingIncrements (n + 1)) := by
  letI := isMarkovKernel_leftPointwiseEigenlineKernel (m + 1) n hn
  exact ProbabilityMeasure.map ⟨leftPointwiseEigenlineKernel (m + 1) n z, inferInstance⟩
    (pinnedIncrementEquiv n ∘ markedLogMassProfile)

theorem leftEigenlineIncrementLaw_eq_right_conj (m n : ℕ) (hn : 4 ≤ n + 1) (z : ℂ) :
    leftEigenlineIncrementLaw m n hn z = rightEigenlineIncrementLaw m n hn (Complex.conjCLE z) := by
  apply ProbabilityMeasure.toMeasure_injective
  change (leftPointwiseEigenlineKernel (m + 1) n z).map _ =
    (rightPointwiseEigenlineKernel (m + 1) n (Complex.conjCLE z)).map _
  simp only [leftPointwiseEigenlineKernel, Kernel.comap_apply]

/-- The actual conditional eigenline on either side has a Brownian bridge
limit for its interpolated log-mass profile at the origin. -/
theorem tendsto_originEigenlineInterpolatedLogMassPathLaw
    (m k : ℕ → ℕ) (hk : ∀ n, 4 ≤ k n + 1) (hK : Tendsto k atTop atTop)
    (hW : ∀ n, 65 ≤ m n + 2)
    (hWidth : Tendsto (fun n ↦ ((m n + 2 : ℕ) : ℝ)) atTop atTop)
    (hScale : Tendsto (fun n ↦ ((k n + 1 : ℕ) : ℝ) *
      (Real.log ((m n + 2 : ℕ) : ℝ)) ^ 2 / ((m n + 2 : ℕ) : ℝ)) atTop (𝓝 0))
    (left : Bool) :
    Tendsto (fun n ↦ (if left then leftEigenlineIncrementLaw (m n) (k n) (hk n) 0
        else rightEigenlineIncrementLaw (m n) (k n) (hk n) 0).map
      (ringIncrementPathReadout (k n + 1) (Real.sqrt (((m n + 2 : ℕ) : ℝ) / ((k n + 1 : ℕ) : ℝ)))))
      atTop (𝓝 (quadraticRingBrownianBridgePathLaw 0 le_rfl zero_lt_one)) := by
  simp only [leftEigenlineIncrementLaw_eq_right_conj, map_zero, ite_self,
    rightEigenlineIncrementLaw_eq_profile _ _ _ 0 (by simp)]
  exact tendsto_originPinnedIncrementInterpolatedPathLaw m k hk hK hW hWidth hScale

end NHBandPoisson
