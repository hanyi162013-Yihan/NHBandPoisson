module

public import NHBandPoisson.BoxRowAveraging
public import NHBandPoisson.RowMassRadialTail

/-! Summed and per-site marked Gaussian intensities. -/

@[expose] public section

open MeasureTheory
open scoped ENNReal BigOperators

namespace NHBandPoisson

variable {W ℓ : ℕ}

/-- The total marked density with the per-site normalization in (3.1). -/
noncomputable def boxMarkedDensity (P : BoxEntrySupport W ℓ) [DecidablePred P]
    (H : ℂ × BandMatrix W ℓ → ℝ≥0∞) (z : ℂ) : ℝ≥0∞ :=
  ((W * ℓ : ℕ) : ℝ≥0∞)⁻¹ * ∑ i, boxRowMarkedDensity P i H z

/-- The per-site weighted eigenvalue count with an arbitrary measurable mark. -/
noncomputable def boxMarkedSpectralSum (P : BoxEntrySupport W ℓ) [DecidablePred P]
    (H : ℂ × BandMatrix W ℓ → ℝ≥0∞) (A : BandMatrix W ℓ) : ℝ≥0∞ :=
  ((W * ℓ : ℕ) : ℝ≥0∞)⁻¹ * ∑ i, boxRowMarkedSpectralSum P i H A

theorem lintegral_boxMarkedSpectralSum (P : BoxEntrySupport W ℓ) [DecidablePred P]
    (μ : Measure (BandMatrix W ℓ)) {H : ℂ × BandMatrix W ℓ → ℝ≥0∞} (hH : Measurable H)
    (h : ∀ i, (∫⁻ A, boxRowMarkedSpectralSum P i H A ∂μ) = ∫⁻ z, boxRowMarkedDensity P i H z) :
    (∫⁻ A, boxMarkedSpectralSum P H A ∂μ) = ∫⁻ z, boxMarkedDensity P H z := by
  unfold boxMarkedSpectralSum boxMarkedDensity
  have hs i := measurable_boxRowMarkedSpectralSum P i hH
  have hd i := measurable_boxRowMarkedDensity P i hH
  rw [lintegral_const_mul _ (Finset.measurable_fun_sum _ (fun i _ ↦ hs i)),
    lintegral_const_mul _ (Finset.measurable_fun_sum _ (fun i _ ↦ hd i)),
    lintegral_finsetSum _ (fun i _ ↦ hs i), lintegral_finsetSum _ (fun i _ ↦ hd i)]
  simp_rw [h]

/-- The marked averaging formula (3.1) for the periodic ensemble. -/
theorem lintegral_ringMarkedSpectralSum (hW : 0 < W) {H : ℂ × BandMatrix W ℓ → ℝ≥0∞}
    (hH : Measurable H) :
    (∫⁻ A, boxMarkedSpectralSum (fun p ↦ Adjacent p.1.1 p.2.1) H A ∂matrixLaw W ℓ) =
      ∫⁻ z, boxMarkedDensity (fun p ↦ Adjacent p.1.1 p.2.1) H z :=
  lintegral_boxMarkedSpectralSum _ _ hH (fun i ↦ lintegral_ringRowMarkedSpectralSum hW i hH)

/-- The marked averaging formula (3.1) for the ordinary open chain. -/
theorem lintegral_openMarkedSpectralSum (hW : 0 < W) {H : ℂ × BandMatrix W ℓ → ℝ≥0∞}
    (hH : Measurable H) :
    (∫⁻ A, boxMarkedSpectralSum (fun p ↦ OpenAdjacent p.1.1 p.2.1) H A ∂openMatrixLaw W ℓ) =
      ∫⁻ z, boxMarkedDensity (fun p ↦ OpenAdjacent p.1.1 p.2.1) H z :=
  lintegral_boxMarkedSpectralSum _ _ hH (fun i ↦ lintegral_openRowMarkedSpectralSum hW i hH)

end NHBandPoisson
