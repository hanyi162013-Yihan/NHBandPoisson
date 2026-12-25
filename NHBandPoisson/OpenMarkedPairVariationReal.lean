module

public import NHBandPoisson.OpenMarkedPairDensityLocalAverage
public import NHBandPoisson.BandMarkedPairVariationReal

/-! The marked pair density variation on an ordinary Gaussian path. -/

@[expose] public section

open MeasureTheory Metric
open scoped ENNReal

namespace NHBandPoisson

/-- The ordinary-path two-point part of Lemma 4.2, including the difference
estimate in the common spectral translation. -/
theorem exists_openMarkedPairVariation :
    ∃ C>0, ∀ W ℓ : ℕ, 0<W → ∀ a : Site W ℓ,
      ∃ D : ℂ × ℂ → ℝ≥0∞, Measurable D ∧
        openRowPairGapMeasure a=((volume : Measure ℂ).prod volume).withDensity D ∧
        ∀ᵐ g : ℂ ∂volume, (∀ z,D (z,g)≠⊤) ∧ ∀ z : ℂ, ∀ R>0, ((W*ℓ:ℕ):ℝ)*R^2≤4 →
          ∀ ζ : ℂ, ‖ζ‖≤R/2 →
          let M := (∫⁻ x in ball z R,D (x,g)).toReal
          (D (z,g)).toReal≤(C/R^2)*M ∧
            |(D (z+ζ,g)).toReal-(D (z,g)).toReal|≤124*(‖ζ‖/R)*(C/R^2)*M := by
  obtain ⟨C,hC,hPair⟩ := exists_bandMarkedPairVariation
  refine ⟨C,hC,?_⟩
  intro W ℓ hW a
  simpa only [bandRowPairGapMeasure_path] using hPair W ℓ hW (.path ℓ) (bandPairRegularLaw_path hW) a

end NHBandPoisson
