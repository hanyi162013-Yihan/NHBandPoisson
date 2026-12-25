module

public import NHBandPoisson.BoxMarkedIntensity

/-! The total mass of the marked row intensity is the radial spectral tail. -/

@[expose] public section

open MeasureTheory
open scoped ENNReal NNReal BigOperators

namespace NHBandPoisson

variable {W ℓ : ℕ}

theorem boxRowMarkedDensity_one (P : BoxEntrySupport W ℓ) [DecidablePred P]
    (z : ℂ) (i : Site W ℓ) :
    boxRowMarkedDensity P i (fun _ ↦ 1) z =
      ENNReal.ofReal ((exteriorGaussianRowAverage P z i).re / Real.pi) := by
  let ν := Measure.pi (fun _ : BoxRowExterior P i ↦ entryLaw W)
  let e := Function.Embedding.subtype (fun k ↦ P (i,k))
  let E (x : BoxRowExterior P i → ℂ) := Real.exp
    (-‖z‖ ^ 2 / (2 * (exteriorRowComponentVariance P z i x : ℝ)))
  have hV : Measurable (fun x : BoxRowExterior P i → ℂ ↦ 2 * (exteriorRowComponentVariance P z i x : ℝ)) := by
    have hm : Measurable (fun x : BoxRowExterior P i → ℂ ↦ (assembleBoxRowExterior P i x,z)) :=
      (continuous_assembleBoxRowExterior P i).measurable.prodMk measurable_const
    change Measurable ((fun q : BandMatrix W ℓ × ℂ ↦
      gaussianRowSpectralVariance ((6 * (W : ℝ≥0))⁻¹) q.1 q.2 i e) ∘
        (fun x : BoxRowExterior P i → ℂ ↦ (assembleBoxRowExterior P i x,z)))
    exact (measurable_gaussianRowSpectralVariance _ i e).comp hm
  have hE : Measurable E := Real.continuous_exp.measurable.comp (measurable_const.div hV)
  have h0 (x) : 0 ≤ E x := (Real.exp_pos _).le
  have hb (x) : E x ≤ 1 := Real.exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
  have hI : Integrable E ν := (integrable_const (μ := ν) (1 : ℝ)).mono'
    hE.aestronglyMeasurable (ae_of_all _ fun x ↦ by simpa [abs_of_nonneg (h0 x)] using hb x)
  have hEc : exteriorGaussianRowAverage P z i = Complex.ofReal (∫ x, E x ∂ν) := by
    unfold exteriorGaussianRowAverage
    exact integral_complex_ofReal (μ := ν) (f := E)
  unfold boxRowMarkedDensity gaussianRowMarkedIntensity
  simp only [lintegral_const, measure_univ, mul_one]
  change (∫⁻ x, ENNReal.ofReal (E x / Real.pi) ∂ν) =
    ENNReal.ofReal ((exteriorGaussianRowAverage P z i).re / Real.pi)
  rw [hEc, Complex.ofReal_re, ← integral_div]
  symm
  exact ofReal_integral_eq_lintegral_ofReal (hI.div_const _) (ae_of_all _ fun x ↦
    div_nonneg (h0 x) Real.pi_pos.le)

theorem boxMarkedDensity_one_eq_spectralTail (P : BoxEntrySupport W ℓ) [DecidablePred P]
    (μ : Measure (BandMatrix W ℓ)) (z : ℂ)
    (h : (∑ i, exteriorGaussianRowAverage P z i) =
      ((expectedSpectrum μ).real {w : ℂ | ‖z‖ < ‖w‖} : ℂ)) :
    boxMarkedDensity P (fun _ ↦ 1) z =
      ((W * ℓ : ℕ) : ℝ≥0∞)⁻¹ *
        ENNReal.ofReal ((expectedSpectrum μ).real {w : ℂ | ‖z‖ < ‖w‖} / Real.pi) := by
  have h0 (i : Site W ℓ) : 0 ≤ (exteriorGaussianRowAverage P z i).re / Real.pi := by
    apply div_nonneg _ Real.pi_pos.le
    let ν := Measure.pi (fun _ : BoxRowExterior P i ↦ entryLaw W)
    let E (x : BoxRowExterior P i → ℂ) := Real.exp
      (-‖z‖ ^ 2 / (2 * (exteriorRowComponentVariance P z i x : ℝ)))
    change 0 ≤ (∫ x, (E x : ℂ) ∂ν).re
    rw [integral_complex_ofReal (μ := ν) (f := E), Complex.ofReal_re]
    exact integral_nonneg (fun _ ↦ (Real.exp_pos _).le)
  have hsum := congrArg Complex.re h
  rw [Complex.re_sum, Complex.ofReal_re] at hsum
  unfold boxMarkedDensity
  simp_rw [boxRowMarkedDensity_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ h0 i), ← Finset.sum_div, hsum]

/-- The total mass identity (3.2) for the periodic box. -/
theorem ringMarkedDensity_one_eq_spectralTail (hW : 0 < W) (hℓ : 0 < ℓ) (z : ℂ) :
    boxMarkedDensity (fun p : Site W ℓ × Site W ℓ ↦ Adjacent p.1.1 p.2.1) (fun _ ↦ 1) z =
      ((W * ℓ : ℕ) : ℝ≥0∞)⁻¹ *
        ENNReal.ofReal ((expectedSpectrum (matrixLaw W ℓ)).real {w : ℂ | ‖z‖ < ‖w‖} / Real.pi) :=
  boxMarkedDensity_one_eq_spectralTail _ _ z (sum_ringExteriorGaussianRowAverage_eq_spectralTail hW hℓ z)

/-- The total mass identity (3.2) for the ordinary open box. -/
theorem openMarkedDensity_one_eq_spectralTail (hW : 0 < W) (hℓ : 0 < ℓ) (z : ℂ) :
    boxMarkedDensity (fun p : Site W ℓ × Site W ℓ ↦ OpenAdjacent p.1.1 p.2.1) (fun _ ↦ 1) z =
      ((W * ℓ : ℕ) : ℝ≥0∞)⁻¹ *
        ENNReal.ofReal ((expectedSpectrum (openMatrixLaw W ℓ)).real {w : ℂ | ‖z‖ < ‖w‖} / Real.pi) :=
  boxMarkedDensity_one_eq_spectralTail _ _ z (sum_openExteriorGaussianRowAverage_eq_spectralTail hW hℓ z)

end NHBandPoisson
