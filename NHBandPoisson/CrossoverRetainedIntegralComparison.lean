module

public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! Error estimates for an exact transport on a retained set. -/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace NHBandPoisson

theorem norm_scaled_integral_le_of_retained_norm_bound
    {X : Type*} [MeasurableSpace X] (μ : Measure X) {S : Set X} (hS : MeasurableSet S)
    {f g : X→ℂ} (hf : IntegrableOn f S μ) (hg : Integrable g μ)
    {a C ε : ℝ} (ha : 0≤a)
    (hDom : ∀ᵐ x ∂μ.restrict S,‖g x‖≤‖f x‖)
    (hRetained : a*(∫ x in S,‖f x‖ ∂μ)≤C)
    (hTail : a*‖∫ x in Sᶜ,g x ∂μ‖≤ε) :
    ‖a • ∫ x,g x ∂μ‖≤C+ε := by
  rw [norm_smul,Real.norm_of_nonneg ha,← integral_add_compl hS hg]
  refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) ha).trans ?_
  rw [mul_add]
  exact add_le_add ((mul_le_mul_of_nonneg_left (norm_integral_le_of_norm_le hf.norm hDom) ha).trans
    hRetained) hTail

theorem norm_integral_sub_scaled_integral_le
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) {S : Set X} {T : Set Y}
    (hS : MeasurableSet S) (hT : MeasurableSet T)
    {f : X→ℂ} {g g₀ : Y→ℂ} (hf : Integrable f μ) (hg : Integrable g ν) (hg₀ : IntegrableOn g₀ T ν)
    {a u v w : ℝ} (ha : 0≤a)
    (hTransport : (∫ x in S,f x ∂μ)=a • ∫ y in T,g₀ y ∂ν)
    (hOutside : ‖∫ x in Sᶜ,f x ∂μ‖≤u)
    (hInside : a*(∫ y in T,‖g₀ y-g y‖ ∂ν)≤v)
    (hClipTail : a*‖∫ y in Tᶜ,g y ∂ν‖≤w) :
    ‖(∫ x,f x ∂μ)-a • ∫ y,g y ∂ν‖≤u+v+w := by
  rw [← integral_add_compl hS hf,← integral_add_compl hT hg,hTransport,smul_add]
  let c := ∫ x in Sᶜ,f x ∂μ
  let b := a • ((∫ y in T,g₀ y ∂ν)-(∫ y in T,g y ∂ν))
  let d := a • ∫ y in Tᶜ,g y ∂ν
  have hb : ‖b‖≤v := by
    unfold b
    rw [norm_smul,Real.norm_of_nonneg ha,← integral_sub hg₀ hg.integrableOn]
    exact (mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) ha).trans hInside
  have hd : ‖d‖≤w := by
    unfold d
    rw [norm_smul,Real.norm_of_nonneg ha]
    exact hClipTail
  have hEq : (a • ∫ y in T,g₀ y ∂ν)+c-(a • ∫ y in T,g y ∂ν)-d=c+b-d := by
    unfold b
    rw [smul_sub]
    abel
  rw [sub_add_eq_sub_sub,hEq]
  exact (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add hOutside hb)) hd)

end NHBandPoisson
