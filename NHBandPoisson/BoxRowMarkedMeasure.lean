module

public import NHBandPoisson.GaussianPinnedBoxMeasure

/-! A marked row at a fixed spectral parameter acts by integration
against a single matrix measure, independent of the test function. -/

@[expose] public noncomputable section

open Filter MeasureTheory Metric Set
open scoped Topology ENNReal Matrix Classical

namespace NHBandPoisson

variable {W n : ℕ}

theorem exists_boxRowMarkedMeasure (P : BoxEntrySupport W n) [DecidablePred P]
    (i : Site W n) (z : ℂ) :
    ∃ μ : Measure (BandMatrix W n), SFinite μ ∧
      ∀ F : ℂ × BandMatrix W n → ℝ≥0∞, Measurable F →
        boxRowMarkedDensity P i F z = ∫⁻ X, F (z,X) ∂μ := by
  let ν := Measure.pi (fun _ : BoxRowColumns P i ↦ entryLaw W)
  let σ := ((Measure.pi (fun _ : BoxRowExterior P i ↦ entryLaw W)).prod ν).map
    (assembleSplitBoxRow P i)
  let G (p : BandMatrix W n × (BoxRowColumns P i → ℂ)) :=
    gaussianPinnedBoxMatrix P p.1 z i p.2
  let D (p : BandMatrix W n × (BoxRowColumns P i → ℂ)) :=
    boxPinnedMarkedIntegrand P i z (fun _ ↦ 1) p.1 p.2
  have hG : Measurable G := measurable_gaussianPinnedBoxMatrix P z i
  have hD : Measurable D := measurable_boxPinnedMarkedIntegrand P i z measurable_const
  refine ⟨((σ.prod ν).withDensity D).map G, inferInstance, ?_⟩
  intro F hF
  have hf : Measurable (fun X : BandMatrix W n ↦ F (z,X)) :=
    hF.comp ((measurable_const (a := z)).prodMk measurable_id)
  rw [boxRowMarkedDensity_eq_lintegral_pinnedBox P i z σ rfl hF,
    lintegral_map hf hG,lintegral_withDensity_eq_lintegral_mul (g := fun p ↦ F (z,G p)) _ hD (hf.comp hG)]
  apply lintegral_congr
  intro p
  simp only [Pi.mul_apply,D,boxPinnedMarkedIntegrand,mul_one,G]

end NHBandPoisson

