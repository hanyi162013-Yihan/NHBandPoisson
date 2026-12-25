module

public import NHBandPoisson.CrossoverConeRadialHeatExtension

/-! The candidate cone return divided by the Hermitian tangent return
matches the drifted diagonal Gaussian return ratio. -/

@[expose] public noncomputable section

open ProbabilityTheory

namespace NHBandPoisson

theorem crossoverConeContinuousRadialHeatKernel_return_ratio {k : ℕ} {T : ℝ} (hT : 0 < T) :
    (crossoverConeContinuousRadialHeatKernel T (0 : Fin k → ℝ) 0 /
        crossoverConeRadialVolumeScale k) / (Real.sqrt (2 * Real.pi * T))⁻¹ ^ (k * k) =
      (∏ i : Fin k, gaussianPDFReal
          (T * ((i.val : ℝ) - ginibreWeylFrequencyCenter k) / 2) (T / 4).toNNReal 0) /
        ∏ _ : Fin k, gaussianPDFReal 0 (T / 4).toNNReal 0 := by
  rw [crossoverConeContinuousRadialHeatKernel_zero_frobenius hT,
    crossoverCholeskyDiagonalGaussian_returnDensity_ratio hT]
  have h : (Real.sqrt (2 * Real.pi * T))⁻¹ ^ (k * k) ≠ 0 := by positivity
  exact mul_div_cancel_left₀ _ h

end NHBandPoisson
