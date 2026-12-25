module

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-! A common bound on the inner absolute integral controls the full
product integral. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set

namespace NHBandPoisson

theorem integrable_and_integral_norm_prod_le_of_inner_bound
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ] [SFinite ν]
    {F : X × Y → ℝ} (hF : Measurable F) {B : ℝ}
    (hBound : ∀ᵐ x ∂μ, Integrable (fun y ↦ F (x,y)) ν ∧ (∫ y, ‖F (x,y)‖ ∂ν) ≤ B) :
    Integrable F (μ.prod ν) ∧ (∫ p, ‖F p‖ ∂μ.prod ν) ≤ B := by
  let G (x : X) := ∫ y, ‖F (x,y)‖ ∂ν
  have hG : Measurable G := hF.norm.stronglyMeasurable.integral_prod_right'.measurable
  have hG₀ (x : X) : 0 ≤ G x := integral_nonneg fun _ ↦ norm_nonneg _
  have hGI : Integrable G μ := by
    refine (integrable_const B).mono' hG.aestronglyMeasurable ?_
    filter_upwards [hBound] with x hx
    rw [Real.norm_of_nonneg (hG₀ x)]
    exact hx.2
  have hFI : Integrable F (μ.prod ν) :=
    (integrable_prod_iff hF.aestronglyMeasurable).mpr ⟨hBound.mono fun _ hx ↦ hx.1,hGI⟩
  refine ⟨hFI,?_⟩
  have hProd := integral_prod (fun p ↦ ‖F p‖) hFI.norm
  change (∫ p, ‖F p‖ ∂μ.prod ν) = ∫ x, G x ∂μ at hProd
  rw [hProd]
  exact (integral_mono_ae hGI (integrable_const B) (hBound.mono fun _ hx ↦ hx.2)).trans_eq
    (by rw [integral_const,probReal_univ,one_smul])

end NHBandPoisson
