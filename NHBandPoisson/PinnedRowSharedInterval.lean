module

public import NHBandPoisson.PinnedRowLocality
public import NHBandPoisson.SharedIntervalGreenComparison

/-! Two coupled samples with the same interval and row noise can be
compared through that interval. -/

@[expose] public section

open MeasureTheory
open scoped ENNReal Matrix

namespace NHBandPoisson

variable {W ℓ L r : ℕ}

theorem lintegral_pinnedRowWeight_sub_le_of_sharedInterval
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (R : Fin ℓ → Fin ℓ → Prop) [DecidableRel R]
    (S : Fin L → Fin L → Prop) [DecidableRel S]
    (ν : Measure (BandMatrix W ℓ)) (ν' : Measure (BandMatrix W L))
    (e : Site W r ↪ Site W ℓ) (e' : Site W r ↪ Site W L) (a : Site W r)
    (hR : ∀ y : Site W r, OpenAdjacent a.1 y.1 → R (e a).1 (e y).1)
    (hS : ∀ y : Site W r, OpenAdjacent a.1 y.1 → S (e' a).1 (e' y).1)
    (A : Ω → GaussianPinnedSample R (e a)) (B : Ω → GaussianPinnedSample S (e' a))
    (hA : MeasurePreserving A μ (gaussianPinnedSampleLaw R (e a) ν))
    (hB : MeasurePreserving B μ (gaussianPinnedSampleLaw S (e' a) ν'))
    (hEq : ∀ᵐ ω ∂μ, gaussianPinnedSampleRestrictNoise R e a hR (A ω) =
      gaussianPinnedSampleRestrictNoise S e' a hS (B ω))
    (z : ℂ) (k : ℕ) (C D : ℝ≥0∞)
    (h₁ : (∫⁻ p,ENNReal.ofReal |gaussianPinnedSampleWeight R z (e a) k p-
      gaussianPinnedSampleWeight OpenAdjacent z a k (gaussianPinnedSampleRestrictNoise R e a hR p)|
      ∂gaussianPinnedSampleLaw R (e a) ν)≤C)
    (h₂ : (∫⁻ p,ENNReal.ofReal |gaussianPinnedSampleWeight S z (e' a) k p-
      gaussianPinnedSampleWeight OpenAdjacent z a k (gaussianPinnedSampleRestrictNoise S e' a hS p)|
      ∂gaussianPinnedSampleLaw S (e' a) ν')≤D) :
    (∫⁻ ω,ENNReal.ofReal |gaussianPinnedSampleWeight R z (e a) k (A ω)-
      gaussianPinnedSampleWeight S z (e' a) k (B ω)| ∂μ)≤C+D := by
  let T := gaussianPinnedSampleRestrictNoise R e a hR
  let U := gaussianPinnedSampleRestrictNoise S e' a hS
  let F := gaussianPinnedSampleWeight R z (e a) k
  let G := gaussianPinnedSampleWeight S z (e' a) k
  let H := gaussianPinnedSampleWeight OpenAdjacent z a k
  let f (p : GaussianPinnedSample R (e a)) := ENNReal.ofReal |F p-H (T p)|
  let g (p : GaussianPinnedSample S (e' a)) := ENNReal.ofReal |G p-H (U p)|
  have hTN : Measurable T := by
    exact ((continuous_id.matrix_submatrix e e).measurable.comp measurable_fst).prodMk
      (measurable_pi_iff.mpr fun i ↦ (measurable_pi_apply _).comp measurable_snd)
  have hUN : Measurable U := by
    exact ((continuous_id.matrix_submatrix e' e').measurable.comp measurable_fst).prodMk
      (measurable_pi_iff.mpr fun i ↦ (measurable_pi_apply _).comp measurable_snd)
  have hH : Measurable H := measurable_gaussianPinnedSampleWeight ..
  have hF : Measurable (fun p ↦ F p-H (T p)) :=
    (measurable_gaussianPinnedSampleWeight R z (e a) k).sub (hH.comp hTN)
  have hG : Measurable (fun p ↦ G p-H (U p)) :=
    (measurable_gaussianPinnedSampleWeight S z (e' a) k).sub (hH.comp hUN)
  have hf : Measurable f := by
    unfold f
    simp_rw [← Real.norm_eq_abs]
    exact ENNReal.measurable_ofReal.comp hF.norm
  have hg : Measurable g := by
    unfold g
    simp_rw [← Real.norm_eq_abs]
    exact ENNReal.measurable_ofReal.comp hG.norm
  calc
    _ ≤ ∫⁻ ω,f (A ω)+g (B ω) ∂μ := by
      apply lintegral_mono_ae
      filter_upwards [hEq] with ω h
      change T (A ω)=U (B ω) at h
      unfold f g
      rw [← h,← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _),
        abs_sub_comm (G (B ω)) (H (T (A ω)))]
      exact ENNReal.ofReal_le_ofReal (abs_sub_le _ _ _)
    _ = (∫⁻ p,f p ∂gaussianPinnedSampleLaw R (e a) ν)+
        ∫⁻ p,g p ∂gaussianPinnedSampleLaw S (e' a) ν' := by
      have hFA : Measurable (fun ω ↦ f (A ω)) := hf.comp hA.measurable
      rw [lintegral_add_left hFA,hA.lintegral_comp hf,hB.lintegral_comp hg]
    _ ≤ _ := add_le_add h₁ h₂

end NHBandPoisson
