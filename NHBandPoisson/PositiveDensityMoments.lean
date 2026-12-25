module

public import NHBandPoisson.NormalizedPositiveDensityLimit

/-! Integration against a normalized positive density, retaining the
unnormalized weighted moment as well. -/

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal

namespace NHBandPoisson

theorem integrable_mul_normalizedPositiveDensityLaw {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [NeZero μ] {f : X → ℝ} (hf : Measurable f) (hI : Integrable f μ)
    (hP : ∀ x, 0 < f x) {g : X → ℝ}
    (hg : Integrable g (normalizedPositiveDensityLaw μ f hf hI hP : Measure X)) :
    Integrable (fun x ↦ f x * g x) μ ∧
      (∫ x, f x * g x ∂μ) =
        (∫ x, f x ∂μ) * ∫ x, g x ∂(normalizedPositiveDensityLaw μ f hf hI hP : Measure X) := by
  let P := normalizedPositiveDensityLaw μ f hf hI hP
  let Z := ∫ x, f x ∂μ
  let D (x : X) := ENNReal.ofReal (f x / Z)
  have hZ : 0 < Z := integral_pos_of_measurable_pos μ hf hI hP
  have hD : Measurable D := (hf.div_const _).ennreal_ofReal
  have hDF : ∀ᵐ x ∂μ, D x < ∞ := ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top
  have hDg : Integrable (fun x ↦ (D x).toReal • g x) μ :=
    (integrable_withDensity_iff_integrable_smul' hD hDF).mp hg
  have hE (x : X) : (D x).toReal • g x = (f x / Z) * g x :=
    congrArg (· * g x) (ENNReal.toReal_ofReal (div_nonneg (hP x).le hZ.le))
  have hScale (x : X) : Z * ((D x).toReal • g x) = f x * g x := by
    rw [hE]
    field_simp [hZ.ne']
  refine ⟨(hDg.const_mul Z).congr (ae_of_all _ hScale), ?_⟩
  change _ = Z * ∫ x, g x ∂μ.withDensity D
  rw [integral_withDensity_eq_integral_toReal_smul hD hDF, ← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun x ↦ (hScale x).symm)

theorem integral_normalizedPositiveDensityLaw_eq_div {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [NeZero μ] {f : X → ℝ} (hf : Measurable f) (hI : Integrable f μ)
    (hP : ∀ x, 0 < f x) (g : X → ℝ) :
    (∫ x, g x ∂(normalizedPositiveDensityLaw μ f hf hI hP : Measure X)) =
      (∫ x, f x * g x ∂μ) / ∫ x, f x ∂μ := by
  let Z := ∫ x, f x ∂μ
  let D (x : X) := ENNReal.ofReal (f x / Z)
  have hZ := integral_pos_of_measurable_pos μ hf hI hP
  have hD : Measurable D := (hf.div_const _).ennreal_ofReal
  have hDF : ∀ᵐ x ∂μ, D x < ∞ := ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top
  change (∫ x, g x ∂μ.withDensity D) = (∫ x, f x * g x ∂μ) / Z
  rw [integral_withDensity_eq_integral_toReal_smul hD hDF, ← integral_div]
  apply integral_congr_ae
  refine ae_of_all _ fun x ↦ ?_
  change (D x).toReal * g x = _
  rw [ENNReal.toReal_ofReal (div_nonneg (hP x).le hZ.le), div_mul_eq_mul_div]

end NHBandPoisson
