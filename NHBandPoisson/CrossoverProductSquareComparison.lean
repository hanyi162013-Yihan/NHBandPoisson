module

public import NHBandPoisson.CrossoverUnclippingMean

/-! Cauchy–Schwarz compares a joint signed Schur factor with two
separate source weights under a product reference law. -/

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal

namespace NHBandPoisson

theorem integrable_and_integral_norm_le_of_product_square_bound
    {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    (μ : Measure X) (ν : Measure Y) (κ : Measure Z)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] [IsFiniteMeasure κ]
    (F S : X×(Y×Z)→ℂ) (hF : Measurable F) (hS : Measurable S)
    (U : Y→ℝ) (P : Z→ℝ) (hU : Measurable U) (hP : Measurable P)
    (hU₀ : ∀ y,0≤U y) (hP₀ : ∀ z,0≤P z)
    (hSi : Integrable (fun x ↦ ‖S x‖^2) (μ.prod (ν.prod κ)))
    (hUi : Integrable (fun y ↦ (U y)^2) ν) (hPi : Integrable (fun z ↦ (P z)^2) κ)
    {C : ℝ} (hC : 0≤C)
    (hDom : ∀ x,‖F x‖≤C*(U x.2.1*P x.2.2*‖S x‖)) :
    Integrable F (μ.prod (ν.prod κ)) ∧
      (∫ x,‖F x‖ ∂μ.prod (ν.prod κ))≤
        C*Real.sqrt (μ.real Set.univ*((∫ y,(U y)^2 ∂ν)*(∫ z,(P z)^2 ∂κ)))*
          Real.sqrt (∫ x,‖S x‖^2 ∂μ.prod (ν.prod κ)) := by
  let ρ := μ.prod (ν.prod κ)
  let g (x : X×(Y×Z)) := U x.2.1*P x.2.2
  have hg : Measurable g := (hU.comp (measurable_fst.comp measurable_snd)).mul
    (hP.comp (measurable_snd.comp measurable_snd))
  have hg₀ x : 0≤g x := mul_nonneg (hU₀ _) (hP₀ _)
  have hgSq (x : X×(Y×Z)) : (g x)^2=(1:ℝ)*((U x.2.1)^2*(P x.2.2)^2) := by
    rw [one_mul,mul_pow]
  have hgI : Integrable (fun x ↦ (g x)^2) ρ := by
    simp_rw [hgSq]
    exact (integrable_const (1:ℝ)).mul_prod (hUi.mul_prod hPi)
  have hgVal : (∫ x,(g x)^2 ∂ρ)=μ.real Set.univ*((∫ y,(U y)^2 ∂ν)*(∫ z,(P z)^2 ∂κ)) := by
    simp_rw [hgSq]
    have h₁ := integral_prod_mul (μ:=μ) (ν:=ν.prod κ) (fun _ : X ↦ (1:ℝ))
      (fun y : Y×Z ↦ (U y.1)^2*(P y.2)^2)
    have h₂ := integral_prod_mul (μ:=ν) (ν:=κ) (fun y ↦ (U y)^2) (fun z ↦ (P z)^2)
    rw [show ρ=μ.prod (ν.prod κ) from rfl,h₁,h₂,integral_const,smul_eq_mul,mul_one]
  have hg₂ := (memLp_two_iff_integrable_sq hg.aestronglyMeasurable).mpr hgI
  have hs₂ := (memLp_two_iff_integrable_sq hS.norm.aestronglyMeasurable).mpr hSi
  have hI := (hg₂.integrable_mul hs₂).const_mul C
  have hFi : Integrable F ρ := hI.mono' hF.aestronglyMeasurable (.of_forall hDom)
  refine ⟨hFi,(integral_mono hFi.norm hI hDom).trans ?_⟩
  change (∫ x,C*(g x*‖S x‖) ∂ρ)≤_
  rw [integral_const_mul,mul_assoc,← hgVal]
  apply mul_le_mul_of_nonneg_left _ hC
  simpa only [Real.norm_of_nonneg (hg₀ _),Real.norm_of_nonneg (norm_nonneg (S _))] using
    (integral_mul_norm_le_sqrt_integral_sq hg₂ hs₂)

end NHBandPoisson
