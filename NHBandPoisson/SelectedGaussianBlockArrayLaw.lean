module

public import NHBandPoisson.SelectedSharedBlockEigenlineShares

/-! A block chosen using only the base state has the original Gaussian
law under an independent product array. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped ENNReal

namespace NHBandPoisson

theorem measurePreserving_eval_selectedGaussianBlockArray
    {Ω : Type*} [MeasurableSpace Ω] {n L : ℕ} (μ : Measure Ω) [IsProbabilityMeasure μ]
    {b : Ω → Fin L} (hb : Measurable b) :
    MeasurePreserving (fun p : Ω × (Fin L → Fin (n + 2) → ℂ) ↦ p.2 (b p.1))
      (μ.prod (gaussianBlockArrayLaw n L)) (Measure.pi (fun _ : Fin (n + 2) ↦ circularGaussian (1 / 2))) := by
  let C := Fin (n + 2) → ℂ
  let ν := gaussianBlockArrayLaw n L
  let γ := Measure.pi (fun _ : Fin (n + 2) ↦ circularGaussian (1 / 2))
  let F (p : Ω × (Fin L → C)) := p.2 (b p.1)
  have hF : Measurable F := measurable_eval_selectedBlockArray hb
  refine ⟨hF, ?_⟩
  ext S hS
  rw [Measure.map_apply hF hS, Measure.prod_apply (hF hS)]
  have hFibre (x : Ω) : ν (Prod.mk x ⁻¹' (F ⁻¹' S)) = γ S :=
    (measurePreserving_eval (fun _ : Fin L ↦ γ) (b x)).measure_preimage hS.nullMeasurableSet
  change (∫⁻ x, ν (Prod.mk x ⁻¹' (F ⁻¹' S)) ∂μ) = γ S
  rw [show (fun x ↦ ν (Prod.mk x ⁻¹' (F ⁻¹' S))) = fun _ ↦ γ S from funext hFibre,
    lintegral_const, measure_univ, mul_one]

end NHBandPoisson
