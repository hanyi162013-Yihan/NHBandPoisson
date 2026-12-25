module

public import NHBandPoisson.OpenSingleCutLocality

/-! When two coupled matrices agree on a common interval, compare their
diagonal resolvent entries through the restriction to that interval. -/

@[expose] public section

open MeasureTheory
open scoped Matrix ENNReal

namespace NHBandPoisson

variable {W L M r : ℕ}

theorem lintegral_boxGreenDiagonal_sub_le_of_sharedInterval {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (ν : Measure (BandMatrix W L)) (ν' : Measure (BandMatrix W M))
    (A : Ω → BandMatrix W L) (B : Ω → BandMatrix W M)
    (hA : MeasurePreserving A μ ν) (hB : MeasurePreserving B μ ν')
    (e : Site W r ↪ Site W L) (e' : Site W r ↪ Site W M) (x : Site W r) (z : ℂ)
    (hEq : ∀ᵐ ω ∂μ, (A ω).submatrix e e=(B ω).submatrix e' e')
    (C D : ℝ≥0∞)
    (h₁ : (∫⁻ X, ENNReal.ofReal ‖boxIntervalGreenDifference e z x x X‖ ∂ν)≤C)
    (h₂ : (∫⁻ X, ENNReal.ofReal ‖boxIntervalGreenDifference e' z x x X‖ ∂ν')≤D) :
    (∫⁻ ω, ENNReal.ofReal ‖boxGreenEntry z (e x) (e x) (A ω)-boxGreenEntry z (e' x) (e' x) (B ω)‖ ∂μ)≤C+D := by
  let F (X : BandMatrix W L) := ENNReal.ofReal ‖boxIntervalGreenDifference e z x x X‖
  let G (X : BandMatrix W M) := ENNReal.ofReal ‖boxIntervalGreenDifference e' z x x X‖
  have hF : Measurable F := ENNReal.measurable_ofReal.comp (measurable_boxIntervalGreenDifference e z x x).norm
  have hG : Measurable G := ENNReal.measurable_ofReal.comp (measurable_boxIntervalGreenDifference e' z x x).norm
  calc
    _ ≤ ∫⁻ ω, F (A ω)+G (B ω) ∂μ := by
      apply lintegral_mono_ae
      filter_upwards [hEq] with ω h
      unfold F G boxIntervalGreenDifference
      rw [← h,← ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)]
      rw [norm_sub_rev (boxGreenEntry z (e' x) (e' x) (B ω)) (boxGreenEntry z x x ((A ω).submatrix e e))]
      exact ENNReal.ofReal_le_ofReal (norm_sub_le_norm_sub_add_norm_sub _ _ _)
    _ = (∫⁻ X, F X ∂ν)+(∫⁻ X, G X ∂ν') := by
      have hf : Measurable (fun ω ↦ F (A ω)) := hF.comp hA.measurable
      rw [lintegral_add_left hf,hA.lintegral_comp hF,hB.lintegral_comp hG]
    _ ≤ _ := add_le_add h₁ h₂

theorem ae_cutPeriodicWrap_intervalRestriction_eq {ℓ : ℕ} (s : ℕ) (hr : s+r≤ℓ) (hr' : r<ℓ) :
    let e := boxIntervalSiteEmbedding W s hr
    ∀ᵐ A ∂matrixLaw W ℓ, (cutPeriodicWrap A).submatrix e e=A.submatrix e e := by
  let e := boxIntervalSiteEmbedding W s hr
  filter_upwards [ae_ringMatrixLaw_supported W ℓ] with A hA
  ext x y
  change cutPeriodicWrap A (e x) (e y)=A (e x) (e y)
  by_cases h : OpenAdjacent x.1 y.1
  · have hO : OpenAdjacent (e x).1 (e y).1 := (openAdjacent_boxInterval_iff s hr x.1 y.1).mpr h
    simp only [cutPeriodicWrap,ite_eq_left hO]
  · have hO : ¬OpenAdjacent (e x).1 (e y).1 := mt (openAdjacent_boxInterval_iff s hr _ _).mp h
    have hR : ¬Adjacent (e x).1 (e y).1 := mt (adjacent_boxInterval_iff s hr hr' _ _).mp h
    simp only [cutPeriodicWrap,ite_eq_right hO,hA _ _ hR]

end NHBandPoisson
