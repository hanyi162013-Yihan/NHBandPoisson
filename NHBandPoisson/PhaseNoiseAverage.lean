module

public import Mathlib.MeasureTheory.Measure.Prod

/-! Exchange a phase integral and a noise integral in a weighted
nonnegative moment comparison. -/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace NHBandPoisson

theorem lintegral_phaseNoiseAverage_assoc {Θ Ω : Type*} [MeasurableSpace Θ] [MeasurableSpace Ω]
    (ν : Measure Θ) (μ : Measure Ω) [SFinite ν] [SFinite μ]
    (D : Θ × Ω → ℝ≥0∞) (hD : Measurable D) (T O : Θ → ℝ≥0∞)
    (hT : Measurable T) (hO : Measurable O) (C : ℝ≥0∞) :
    (∫⁻ θ, C*(T θ*(∫⁻ x, D (θ,x) ∂μ))*O θ ∂ν)=
      C*(∫⁻ x, ∫⁻ θ, T θ*D (θ,x)*O θ ∂ν ∂μ) := by
  let f (p : Θ × Ω) := T p.1*D p*O p.1
  have hf : Measurable f := ((hT.comp measurable_fst).mul hD).mul (hO.comp measurable_fst)
  have hPt (θ : Θ) : C*(T θ*(∫⁻ x, D (θ,x) ∂μ))*O θ=
      C*(∫⁻ x, f (θ,x) ∂μ) := by
    have he : Measurable (fun x : Ω ↦ D (θ,x)) :=
      hD.comp (measurable_const.prodMk measurable_id)
    have h : (∫⁻ x, f (θ,x) ∂μ)=(T θ*O θ)*(∫⁻ x, D (θ,x) ∂μ) := by
      rw [← lintegral_const_mul (T θ*O θ) he]
      exact lintegral_congr (fun _ ↦ by dsimp [f]; ring)
    rw [h]
    ring
  simp only [hPt]
  rw [lintegral_const_mul C hf.lintegral_prod_right']
  rw [lintegral_lintegral_swap (f := fun θ x ↦ f (θ,x)) hf.aemeasurable]

theorem lintegral_phaseNoiseAverage_le {Θ Ω : Type*} [MeasurableSpace Θ] [MeasurableSpace Ω]
    (ν : Measure Θ) (μ : Measure Ω) [SFinite ν] [SFinite μ]
    (D : Θ × Ω → ℝ≥0∞) (hD : Measurable D) (T O : Θ → ℝ≥0∞)
    (hT : Measurable T) (hO : Measurable O) (C K : ℝ≥0∞)
    (h : ∀ x, (∫⁻ θ, T θ*D (θ,x)*O θ ∂ν)≤K*(∫⁻ θ, T θ*D (θ,x) ∂ν)) :
    (∫⁻ θ, C*(T θ*(∫⁻ x, D (θ,x) ∂μ))*O θ ∂ν)≤
      K*(∫⁻ θ, C*(T θ*(∫⁻ x, D (θ,x) ∂μ)) ∂ν) := by
  have hMass := lintegral_phaseNoiseAverage_assoc ν μ D hD T (fun _ ↦ 1) hT measurable_const C
  simp only [mul_one] at hMass
  rw [lintegral_phaseNoiseAverage_assoc ν μ D hD T O hT hO C,hMass]
  have hh : (∫⁻ x, ∫⁻ θ, T θ*D (θ,x)*O θ ∂ν ∂μ)≤
      K*(∫⁻ x, ∫⁻ θ, T θ*D (θ,x) ∂ν ∂μ) := by
    have hMeas : Measurable (fun x : Ω ↦ ∫⁻ θ, T θ*D (θ,x) ∂ν) :=
      (show Measurable (fun p : Θ × Ω ↦ T p.1*D p) from
        (hT.comp measurable_fst).mul hD).lintegral_prod_left'
    rw [← lintegral_const_mul (μ := μ) K hMeas]
    exact lintegral_mono h
  exact (mul_le_mul_of_nonneg_left hh zero_le).trans_eq (by ring)

end NHBandPoisson
