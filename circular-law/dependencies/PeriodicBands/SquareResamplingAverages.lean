module

public import EllipticLaw.Moments
public import Mathlib.MeasureTheory.Integral.Prod

/-! # Jensen contraction for centered and future-averaged resampling squares -/

@[expose] public section
noncomputable section
open MeasureTheory
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 5000000

theorem resampling_centered_square {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {f : Ω → ℝ}
    (hf : Measurable f) (hfi : Integrable f μ)
    (hi : Integrable (fun p : Ω × Ω => (f p.1 - f p.2) ^ 2) (μ.prod μ)) :
    Integrable (fun x => (f x - ∫ y, f y ∂μ) ^ 2) μ ∧
      (∫ x, (f x - ∫ y, f y ∂μ) ^ 2 ∂μ) ≤
        ∫ p : Ω × Ω, (f p.1 - f p.2) ^ 2 ∂μ.prod μ := by
  have hPoint : ∀ᵐ x ∂μ, (f x - ∫ y, f y ∂μ) ^ 2 ≤ ∫ y, (f x - f y) ^ 2 ∂μ := by
    filter_upwards [hi.prod_right_ae] with x hx
    have hDiff : Integrable (fun y => f x - f y) μ := (integrable_const _).sub hfi
    have h := EllipticLaw.integral_sq_le_integral_square hDiff hx
    rw [integral_sub (integrable_const _) hfi] at h
    simpa only [integral_const, probReal_univ, one_smul] using h
  have hMeas : Measurable (fun x => (f x - ∫ y, f y ∂μ) ^ 2) := (hf.sub measurable_const).pow_const 2
  have hInt := hi.integral_prod_left.mono_nonneg hMeas.aestronglyMeasurable
    (ae_of_all μ (fun x => sq_nonneg _)) hPoint
  refine ⟨hInt, ?_⟩
  have h := integral_mono_ae hInt hi.integral_prod_left hPoint
  rwa [← integral_prod _ hi] at h

theorem averaged_resampling_square {Ω Ξ : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ξ]
    (μ : Measure Ω) (ν : Measure Ξ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {F : Ω × Ξ → ℝ} (hF : Measurable F) (hiF : Integrable F (μ.prod ν))
    (hi : Integrable (fun p : (Ω × Ω) × Ξ => (F (p.1.1, p.2) - F (p.1.2, p.2)) ^ 2)
      ((μ.prod μ).prod ν)) :
    Integrable (fun p : Ω × Ω => ((∫ y, F (p.1, y) ∂ν) - ∫ y, F (p.2, y) ∂ν) ^ 2) (μ.prod μ) ∧
      (∫ p : Ω × Ω, ((∫ y, F (p.1, y) ∂ν) - ∫ y, F (p.2, y) ∂ν) ^ 2 ∂μ.prod μ) ≤
        ∫ p : (Ω × Ω) × Ξ, (F (p.1.1, p.2) - F (p.1.2, p.2)) ^ 2 ∂(μ.prod μ).prod ν := by
  have hFirst : ∀ᵐ p : Ω × Ω ∂μ.prod μ, Integrable (fun y => F (p.1, y)) ν :=
    (measurePreserving_fst (μ := μ) (ν := μ)).quasiMeasurePreserving.ae hiF.prod_right_ae
  have hSecond : ∀ᵐ p : Ω × Ω ∂μ.prod μ, Integrable (fun y => F (p.2, y)) ν :=
    (measurePreserving_snd (μ := μ) (ν := μ)).quasiMeasurePreserving.ae hiF.prod_right_ae
  have hPoint : ∀ᵐ p : Ω × Ω ∂μ.prod μ,
      ((∫ y, F (p.1, y) ∂ν) - ∫ y, F (p.2, y) ∂ν) ^ 2 ≤
        ∫ y, (F (p.1, y) - F (p.2, y)) ^ 2 ∂ν := by
    filter_upwards [hFirst, hSecond, hi.prod_right_ae] with p hp1 hp2 hpi
    have hDiff : Integrable (fun y => F (p.1, y) - F (p.2, y)) ν := hp1.sub hp2
    have h := EllipticLaw.integral_sq_le_integral_square hDiff hpi
    rwa [integral_sub hp1 hp2] at h
  have hMean : Measurable (fun x => ∫ y, F (x, y) ∂ν) :=
    hF.stronglyMeasurable.integral_prod_right'.measurable
  have hMeas : Measurable (fun p : Ω × Ω =>
      ((∫ y, F (p.1, y) ∂ν) - ∫ y, F (p.2, y) ∂ν) ^ 2) :=
    ((hMean.comp measurable_fst).sub (hMean.comp measurable_snd)).pow_const 2
  have hInt := hi.integral_prod_left.mono_nonneg hMeas.aestronglyMeasurable
    (ae_of_all (μ.prod μ) (fun p => sq_nonneg _)) hPoint
  refine ⟨hInt, ?_⟩
  have h := integral_mono_ae hInt hi.integral_prod_left hPoint
  rwa [← integral_prod _ hi] at h

end PeriodicBands
