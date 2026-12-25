module

public import NHBandPoisson.EntrySplitEmbedding

/-! Conditional moment bounds for observables of a finite independent
array, with the outside coordinates held fixed. -/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace NHBandPoisson

theorem lintegral_entrySplit_weighted_le {I J X : Type*} [Fintype I] [Fintype J] [MeasurableSpace X]
    (e : J ↪ I) (μ : Measure X) [IsProbabilityMeasure μ] (B : ℝ≥0∞)
    (f g : (I → X) → ℝ≥0∞) (hf : Measurable f) (hg : Measurable g)
    (hB : ∀ x, (∫⁻ d, f ((entrySplitEmbedding e).symm (d,x)) ∂Measure.pi (fun _ : J ↦ μ))≤B)
    (hOutside : ∀ d d' x, g ((entrySplitEmbedding e).symm (d,x))=
      g ((entrySplitEmbedding e).symm (d',x))) :
    (∫⁻ x, f x*g x ∂Measure.pi (fun _ : I ↦ μ))≤B*∫⁻ x, g x ∂Measure.pi (fun _ : I ↦ μ) := by
  let := entryEmbeddingExteriorFintype e
  let S := entrySplitEmbedding (X := X) e
  let ν := Measure.pi (fun _ : J ↦ μ)
  let η := Measure.pi (fun _ : EntryEmbeddingExterior e ↦ μ)
  let P := Measure.pi (fun _ : I ↦ μ)
  have hS := (measurePreserving_entrySplitEmbedding e μ).symm S
  let d₀ : J → X := fun _ ↦ Classical.choice (MeasureTheory.nonempty_of_isProbabilityMeasure μ)
  let G (x : EntryEmbeddingExterior e → X) := g (S.symm (d₀,x))
  have hG : Measurable G := hg.comp (S.symm.measurable.comp (measurable_const.prodMk measurable_id))
  have hE : (∫⁻ x, g x ∂P)=∫⁻ x, G x ∂η := by
    calc
      _ = ∫⁻ p, g (S.symm p) ∂ν.prod η := (hS.lintegral_comp hg).symm
      _ = ∫⁻ x, ∫⁻ d, g (S.symm (d,x)) ∂ν ∂η :=
        lintegral_prod_symm' _ (hg.comp S.symm.measurable)
      _ = _ := lintegral_congr fun x ↦ by
        calc
          _ = ∫⁻ _d, G x ∂ν := lintegral_congr fun d ↦ hOutside d d₀ x
          _ = _ := by simp
  rw [hE]
  calc
    _ = ∫⁻ p, f (S.symm p)*g (S.symm p) ∂ν.prod η := (hS.lintegral_comp (hf.mul hg)).symm
    _ = ∫⁻ x, ∫⁻ d, f (S.symm (d,x))*g (S.symm (d,x)) ∂ν ∂η :=
      lintegral_prod_symm' _ ((hf.mul hg).comp S.symm.measurable)
    _ ≤ ∫⁻ x, B*G x ∂η := by
      apply lintegral_mono
      intro x
      calc
        _ = ∫⁻ d, f (S.symm (d,x))*G x ∂ν :=
          lintegral_congr fun d ↦ congrArg (f (S.symm (d,x))*·) (hOutside d d₀ x)
        _ = (∫⁻ d, f (S.symm (d,x)) ∂ν)*G x :=
          lintegral_mul_const _ (hf.comp (S.symm.measurable.comp (measurable_id.prodMk measurable_const)))
        _ ≤ _ := mul_le_mul_of_nonneg_right (hB x) zero_le
    _ = _ := lintegral_const_mul _ hG

end NHBandPoisson
