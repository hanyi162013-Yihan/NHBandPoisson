module

public import NHBandPoisson.SpectralRotation
public import NHBandPoisson.BoundedDensityRatio
public import NHBandPoisson.FiniteDensityRegularity

/-! Apply the radial identity to a Gaussian row action and to the spectral law. -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace NHBandPoisson

private theorem circularGaussianDensity_le_at_zero {σ : ℝ≥0} (hσ : 0 < σ) (z : ℂ) :
    circularGaussianDensity σ z ≤ ENNReal.ofReal (circularGaussianDensityReal σ 0) := by
  rw [circularGaussianDensity_eq_ofReal hσ]
  exact ENNReal.ofReal_le_ofReal (circularGaussianDensityReal_le_at_zero σ z)

theorem integrable_inverse_sub_circularGaussian {σ : ℝ≥0} (hσ : 0 < σ) (z : ℂ) :
    Integrable (fun w : ℂ ↦ (w - z)⁻¹) (circularGaussian σ) :=
  integrable_inverse_sub_of_boundedDensity (circularGaussian_eq_withDensity hσ.ne')
    (measurable_circularGaussianDensity σ) ENNReal.ofReal_ne_top
    (circularGaussianDensity_le_at_zero hσ) z

theorem integral_circularGaussian_ratio {σ : ℝ≥0} (hσ : 0 < σ) (z : ℂ) :
    (∫ w, w / (w - z) ∂circularGaussian σ) =
      (Real.exp (-‖z‖ ^ 2 / (2 * (σ : ℝ))) : ℂ) := by
  rw [integral_ratio_boundedDensity_circular (circularGaussian_eq_withDensity hσ.ne')
    (measurable_circularGaussianDensity σ) ENNReal.ofReal_ne_top
    (circularGaussianDensity_le_at_zero hσ) (circularGaussian_map_rotateComplex σ) z]
  congr 1
  let r : ℝ := (2 * (σ : ℝ))⁻¹
  have hr : 0 < r := by dsimp [r]; positivity
  let : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
  have hM : Measurable (fun w : ℂ ↦ ‖w‖ ^ 2) := (continuous_norm.pow 2).measurable
  have he : {w : ℂ | ‖z‖ < ‖w‖} =
      (fun w : ℂ ↦ ‖w‖ ^ 2) ⁻¹' Set.Ioi (‖z‖ ^ 2) := by
    ext w
    exact (sq_lt_sq₀ (norm_nonneg z) (norm_nonneg w)).symm
  rw [he, measureReal_def, ← Measure.map_apply hM measurableSet_Ioi,
    circularGaussian_map_norm_sq hσ, ← measureReal_def, ← Set.compl_Iic,
    measureReal_compl measurableSet_Iic, probReal_univ, ← cdf_eq_real,
    cdf_expMeasure_eq hr, ite_eq_left (by positivity : 0 ≤ ‖z‖ ^ 2)]
  rw [sub_sub_cancel]
  congr 1
  unfold r
  ring

variable {W ℓ : ℕ}

instance (ν : Measure (BandMatrix W ℓ)) [IsFiniteMeasure ν] : IsFiniteMeasure (expectedSpectrum ν) := by
  unfold expectedSpectrum
  infer_instance

theorem integrable_ratio_expectedSpectrum_scalarShift (ν : Measure (BandMatrix W ℓ))
    [IsProbabilityMeasure ν] {σ : ℝ≥0} (hσ : 0 < σ) (z : ℂ) :
    Integrable (fun w : ℂ ↦ w / (w - z))
      (expectedSpectrum (((circularGaussian σ).prod ν).map addScalarMatrix)) :=
  integrable_ratio_of_boundedDensity (expectedSpectrum_scalarShift_eq_withDensity ν hσ)
    (measurable_gaussianSpectrumDensity ν σ) ENNReal.ofReal_ne_top
    (gaussianSpectrumDensity_le ν hσ) z

theorem integrable_ratio_expectedSpectrum_ring (hW : 0 < W) (hℓ : 0 < ℓ) (z : ℂ) :
    Integrable (fun w : ℂ ↦ w / (w - z)) (expectedSpectrum (matrixLaw W ℓ)) := by
  rw [matrixLaw_eq_map_independentTraceShift hW hℓ]
  exact integrable_ratio_expectedSpectrum_scalarShift _ (traceShiftVariance_pos hW hℓ) z

theorem integrable_ratio_expectedSpectrum_open (hW : 0 < W) (hℓ : 0 < ℓ) (z : ℂ) :
    Integrable (fun w : ℂ ↦ w / (w - z)) (expectedSpectrum (openMatrixLaw W ℓ)) := by
  rw [openMatrixLaw_eq_map_independentTraceShift hW hℓ]
  exact integrable_ratio_expectedSpectrum_scalarShift _ (traceShiftVariance_pos hW hℓ) z

private theorem integral_ratio_expectedSpectrum {ν μ : Measure (BandMatrix W ℓ)}
    [IsProbabilityMeasure ν] {σ : ℝ≥0} (hσ : 0 < σ)
    (hμ : μ = ((circularGaussian σ).prod ν).map addScalarMatrix)
    (hC : ∀ θ, (expectedSpectrum μ).map (rotateComplex θ) = expectedSpectrum μ) (z : ℂ) :
    (∫ w, w / (w - z) ∂expectedSpectrum μ) =
      ((expectedSpectrum μ).real {w : ℂ | ‖z‖ < ‖w‖} : ℂ) := by
  rw [hμ] at *
  let : IsProbabilityMeasure (((circularGaussian σ).prod ν).map addScalarMatrix) := by infer_instance
  exact integral_ratio_boundedDensity_circular (expectedSpectrum_scalarShift_eq_withDensity ν hσ)
    (measurable_gaussianSpectrumDensity ν σ) ENNReal.ofReal_ne_top
    (gaussianSpectrumDensity_le ν hσ) hC z

theorem integral_ratio_expectedSpectrum_ring (hW : 0 < W) (hℓ : 0 < ℓ) (z : ℂ) :
    (∫ w, w / (w - z) ∂expectedSpectrum (matrixLaw W ℓ)) =
      ((expectedSpectrum (matrixLaw W ℓ)).real {w : ℂ | ‖z‖ < ‖w‖} : ℂ) :=
  integral_ratio_expectedSpectrum (traceShiftVariance_pos hW hℓ)
    (matrixLaw_eq_map_independentTraceShift hW hℓ)
    (expectedSpectrum_matrixLaw_map_rotateComplex W ℓ) z

theorem integral_ratio_expectedSpectrum_open (hW : 0 < W) (hℓ : 0 < ℓ) (z : ℂ) :
    (∫ w, w / (w - z) ∂expectedSpectrum (openMatrixLaw W ℓ)) =
      ((expectedSpectrum (openMatrixLaw W ℓ)).real {w : ℂ | ‖z‖ < ‖w‖} : ℂ) :=
  integral_ratio_expectedSpectrum (traceShiftVariance_pos hW hℓ)
    (openMatrixLaw_eq_map_independentTraceShift hW hℓ)
    (expectedSpectrum_openMatrixLaw_map_rotateComplex W ℓ) z

end NHBandPoisson
