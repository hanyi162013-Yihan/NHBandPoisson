module

public import NHBandPoisson.ProfileIntensity
public import Mathlib.Probability.Kernel.Disintegration.Integral

/-! Definition 2.1 at the level of an almost-everywhere conditional law. -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace NHBandPoisson

variable {W ℓ : ℕ}

noncomputable def spectralMarginal (W ℓ : ℕ) : Measure ℂ :=
  (rightEigenpairIntensity W ℓ).fst

theorem isProbabilityMeasure_spectralMarginal (hW : 0 < W) (hℓ : 0 < ℓ) :
    IsProbabilityMeasure (spectralMarginal W ℓ) := by
  let : IsProbabilityMeasure (rightEigenpairIntensity W ℓ) :=
    isProbabilityMeasure_rightEigenpairIntensity hW hℓ
  unfold spectralMarginal Measure.fst
  infer_instance

theorem standardBorelSpace_bandMatrix (W ℓ : ℕ) :
    StandardBorelSpace (BandMatrix W ℓ) :=
  inferInstanceAs (StandardBorelSpace (Site W ℓ → Site W ℓ → ℂ))

/-- The conditional law of the right eigenline given the selected eigenvalue. -/
noncomputable def rightConditional (hW : 0 < W) (hℓ : 0 < ℓ) :
    Kernel ℂ (BandMatrix W ℓ) := by
  let : IsProbabilityMeasure (rightEigenpairIntensity W ℓ) :=
    isProbabilityMeasure_rightEigenpairIntensity hW hℓ
  let : StandardBorelSpace (BandMatrix W ℓ) := standardBorelSpace_bandMatrix W ℓ
  exact (rightEigenpairIntensity W ℓ).condKernel

theorem isMarkovKernel_rightConditional (hW : 0 < W) (hℓ : 0 < ℓ) :
    IsMarkovKernel (rightConditional hW hℓ) := by
  let : IsProbabilityMeasure (rightEigenpairIntensity W ℓ) :=
    isProbabilityMeasure_rightEigenpairIntensity hW hℓ
  let : StandardBorelSpace (BandMatrix W ℓ) := standardBorelSpace_bandMatrix W ℓ
  unfold rightConditional
  infer_instance

theorem rightEigenpairIntensity_lintegral (hW : 0 < W) (hℓ : 0 < ℓ)
    {f : EigenpairMark W ℓ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ p, f p ∂rightEigenpairIntensity W ℓ =
      ∫⁻ z, ∫⁻ P, f (z, P) ∂rightConditional hW hℓ z ∂spectralMarginal W ℓ := by
  let : IsProbabilityMeasure (rightEigenpairIntensity W ℓ) :=
    isProbabilityMeasure_rightEigenpairIntensity hW hℓ
  let : StandardBorelSpace (BandMatrix W ℓ) := standardBorelSpace_bandMatrix W ℓ
  exact (Measure.lintegral_condKernel hf).symm

theorem rightEigenpairIntensity_apply_prod (hW : 0 < W) (hℓ : 0 < ℓ)
    {s : Set ℂ} {t : Set (BandMatrix W ℓ)} (hs : MeasurableSet s) (ht : MeasurableSet t) :
    rightEigenpairIntensity W ℓ (s ×ˢ t) =
      ∫⁻ z in s, rightConditional hW hℓ z t ∂spectralMarginal W ℓ := by
  let : IsProbabilityMeasure (rightEigenpairIntensity W ℓ) :=
    isProbabilityMeasure_rightEigenpairIntensity hW hℓ
  let : StandardBorelSpace (BandMatrix W ℓ) := standardBorelSpace_bandMatrix W ℓ
  exact (Measure.setLIntegral_condKernel_eq_measure_prod hs ht).symm

theorem intensity_profileBound_of_conditional (hW : 0 < W) (hℓ : 0 < ℓ) {δ r q : ℝ}
    {c : ℝ≥0∞}
    (h : ∀ᵐ z ∂spectralMarginal W ℓ,
      z ∈ bulk δ → rightConditional hW hℓ z (badLineMarks r q) ≤ c) :
    rightEigenpairIntensity W ℓ (badEigenpairMarks δ r q) ≤ c := by
  let : IsProbabilityMeasure (spectralMarginal W ℓ) :=
    isProbabilityMeasure_spectralMarginal hW hℓ
  have hbulk := (isCompact_bulk δ).isClosed.measurableSet
  rw [badEigenpairMarks, rightEigenpairIntensity_apply_prod hW hℓ hbulk
    (measurableSet_badLineMarks r q)]
  calc
    _ ≤ ∫⁻ _ in bulk δ, c ∂spectralMarginal W ℓ :=
      lintegral_mono_ae ((ae_restrict_iff' hbulk).2 h)
    _ ≤ c := by
      rw [setLIntegral_const]
      exact (mul_le_mul_of_nonneg_left prob_le_one zero_le).trans_eq (mul_one c)

/-- The conditional concentration estimate needed from Section 2.4. A version
defined at every prescribed z will be needed for the pointwise Theorem 1.2. -/
def FiniteConditionalProfileEstimate : Prop :=
  ∀ δ D : ℝ, 0 < δ → δ < 1 → 0 < D →
    ∃ (C : ℝ) (W₀ : ℕ), 0 < C ∧
      ∀ (W ℓ : ℕ) (hW : 1 ≤ W) (hℓ : 4 ≤ ℓ), W₀ ≤ W → ℓ ≤ W →
        ∀ᵐ z ∂spectralMarginal W ℓ, z ∈ bulk δ →
          rightConditional hW ((by decide : 0 < 4).trans_le hℓ) z
            (badLineMarks (logMassScale C W ℓ) (coordinateScale C W ℓ)) ≤
              ENNReal.ofReal (((W * ℓ : ℕ) : ℝ) ^ (-(D + 1)))

/-- Conditional one-eigenline input with a quadratic correction to the mass range. -/
def FiniteConditionalProfileEstimateWithQuadratic (a : ℝ) : Prop :=
  ∀ δ D : ℝ, 0 < δ → δ < 1 → 0 < D →
    ∃ (C : ℝ) (W₀ : ℕ), 0 < C ∧
      ∀ (W ℓ : ℕ) (hW : 1 ≤ W) (hℓ : 4 ≤ ℓ), W₀ ≤ W → ℓ ≤ W →
        ∀ᵐ z ∂spectralMarginal W ℓ, z ∈ bulk δ →
          rightConditional hW ((by decide : 0 < 4).trans_le hℓ) z
            (badLineMarks (logMassScaleWithQuadratic a C W ℓ) (coordinateScale C W ℓ)) ≤
              ENNReal.ofReal (((W * ℓ : ℕ) : ℝ) ^ (-(D + 1)))

theorem finiteIntensityProfileEstimateWithQuadratic_of_conditional (a : ℝ)
    (h : FiniteConditionalProfileEstimateWithQuadratic a) : FiniteIntensityProfileEstimateWithQuadratic a := by
  intro δ D hδ₀ hδ₁ hD
  obtain ⟨C, W₀, hC, h⟩ := h δ D hδ₀ hδ₁ hD
  refine ⟨C, W₀, hC, ?_⟩
  intro W ℓ hw₀ hW hℓ hℓw
  exact intensity_profileBound_of_conditional hW ((by decide : 0 < 4).trans_le hℓ)
    (h W ℓ hW hℓ hw₀ hℓw)

theorem finiteIntensityProfileEstimate_of_conditional (h : FiniteConditionalProfileEstimate) :
    FiniteIntensityProfileEstimate := by
  have h' : FiniteConditionalProfileEstimateWithQuadratic 0 := by
    simpa only [FiniteConditionalProfileEstimateWithQuadratic, FiniteConditionalProfileEstimate,
      logMassScaleWithQuadratic_zero] using h
  simpa only [FiniteIntensityProfileEstimateWithQuadratic, FiniteIntensityProfileEstimate,
    logMassScaleWithQuadratic_zero] using finiteIntensityProfileEstimateWithQuadratic_of_conditional 0 h'

theorem theorem1_1_of_finiteConditionalProfileEstimateWithQuadratic (a : ℝ)
    (h : FiniteConditionalProfileEstimateWithQuadratic a) : Theorem1_1 :=
  theorem1_1_of_finiteIntensityProfileEstimateWithQuadratic a
    (finiteIntensityProfileEstimateWithQuadratic_of_conditional a h)

theorem theorem1_1_of_finiteConditionalProfileEstimate (h : FiniteConditionalProfileEstimate) :
    Theorem1_1 :=
  theorem1_1_of_finiteIntensityProfileEstimate (finiteIntensityProfileEstimate_of_conditional h)

end NHBandPoisson
