module

public import NHBandPoisson.PositiveDensityMoments

/-! Integrability under a positive density law is equivalent to
integrability of the density-weighted test under the reference measure. -/

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal

namespace NHBandPoisson

theorem integrable_normalizedPositiveDensityLaw_iff {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [NeZero μ] {f : X → ℝ} (hf : Measurable f) (hI : Integrable f μ)
    (hP : ∀ x, 0 < f x) (g : X → ℝ) :
    Integrable g (normalizedPositiveDensityLaw μ f hf hI hP : Measure X) ↔
      Integrable (fun x ↦ f x * g x) μ := by
  constructor
  · exact fun hg ↦ (integrable_mul_normalizedPositiveDensityLaw μ hf hI hP hg).1
  · intro hg
    let Z := ∫ x, f x ∂μ
    let D (x : X) := ENNReal.ofReal (f x / Z)
    have hZ : 0 < Z := integral_pos_of_measurable_pos μ hf hI hP
    have hD : Measurable D := (hf.div_const _).ennreal_ofReal
    have hDF : ∀ᵐ x ∂μ, D x < ∞ := ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top
    change Integrable g (μ.withDensity D)
    apply (integrable_withDensity_iff_integrable_smul' hD hDF).mpr
    refine (hg.div_const Z).congr (ae_of_all _ fun x ↦ ?_)
    change f x * g x / Z = (D x).toReal * g x
    rw [ENNReal.toReal_ofReal (div_nonneg (hP x).le hZ.le)]
    ring

end NHBandPoisson
