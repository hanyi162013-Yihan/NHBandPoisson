module

public import NHBandPoisson.CrossoverBulkRetainedSchurClipping
public import NHBandPoisson.CrossoverBulkSchurReferenceTransport

/-! Measure identities for moving the radial scalar tilt into the
strict integration and restricting a retained mark to hard charts. -/

@[expose] public noncomputable section

open Matrix MeasureTheory Set
open scoped ENNReal Matrix.Norms.L2Operator

namespace NHBandPoisson

theorem lintegral_retained_schur_restrict_tilt
    {A B C D : Type*} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace C] [MeasurableSpace D]
    (α : Measure A) (β : Measure B) (γ : Measure C) (κ : Measure D)
    [SFinite α] [SFinite β] [SFinite γ] [SFinite κ]
    {g : B→ℝ≥0∞} (hg : Measurable g)
    {R : Set B} {U : Set C} (hR : MeasurableSet R) (hU : MeasurableSet U)
    (f : A×(B×(C×D))→ℝ≥0∞) (hf : Measurable f)
    (hOn : ∀ᵐ x ∂α.prod ((β.withDensity g).prod (γ.prod κ)),
      f x≠0 → x.2.1∈R ∧ x.2.2.1∈U) :
    (∫⁻ x,f x ∂α.prod ((β.withDensity g).prod (γ.prod κ)))=
      ∫⁻ x,g x.2.1*f x ∂α.prod ((β.restrict R).prod ((γ.restrict U).prod κ)) := by
  let S : Set (A×(B×(C×D))) := univ ×ˢ (R ×ˢ (U ×ˢ univ))
  have hS : MeasurableSet S := MeasurableSet.univ.prod (hR.prod (hU.prod MeasurableSet.univ))
  have hEq : f=ᵐ[α.prod ((β.withDensity g).prod (γ.prod κ))] S.indicator f := by
    filter_upwards [hOn] with x hx
    by_cases h : x∈S
    · rw [indicator_of_mem h]
    · rw [indicator_of_notMem h]
      by_contra hc
      have ht := hx hc
      exact h ⟨mem_univ _,ht.1,ht.2,mem_univ _⟩
  rw [lintegral_congr_ae hEq,lintegral_indicator hS]
  simp only [S,← Measure.prod_restrict,Measure.restrict_univ,restrict_withDensity hR]
  have hG : Measurable (fun x : B×(C×D) ↦ g x.1) := hg.comp measurable_fst
  rw [prod_withDensity_left hg,prod_withDensity_right hG]
  exact lintegral_withDensity_eq_lintegral_mul _ (hG.comp measurable_snd) hf

theorem integral_retained_schur_restrict_tilt
    {A B C D : Type*} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace C] [MeasurableSpace D]
    (α : Measure A) (β : Measure B) (γ : Measure C) (κ : Measure D)
    [SFinite α] [SFinite β] [SFinite γ] [SFinite κ]
    {h : B→ℝ} (hh : Measurable h) (hNonneg : ∀ x,0≤h x)
    {R : Set B} {U : Set C} (hR : MeasurableSet R) (hU : MeasurableSet U)
    (f : A×(B×(C×D))→ℂ)
    (hOn : ∀ᵐ x ∂α.prod ((β.withDensity (ENNReal.ofReal ∘ h)).prod (γ.prod κ)),
      f x≠0 → x.2.1∈R ∧ x.2.2.1∈U) :
    (∫ x,f x ∂α.prod ((β.withDensity (ENNReal.ofReal ∘ h)).prod (γ.prod κ)))=
      ∫ x,(h x.2.1:ℂ)*f x ∂α.prod ((β.restrict R).prod ((γ.restrict U).prod κ)) := by
  let g := ENNReal.ofReal ∘ h
  have hg : Measurable g := hh.ennreal_ofReal
  let S : Set (A×(B×(C×D))) := univ ×ˢ (R ×ˢ (U ×ˢ univ))
  have hS : MeasurableSet S := MeasurableSet.univ.prod (hR.prod (hU.prod MeasurableSet.univ))
  have hEq : f=ᵐ[α.prod ((β.withDensity g).prod (γ.prod κ))] S.indicator f := by
    filter_upwards [hOn] with x hx
    by_cases h : x∈S
    · rw [indicator_of_mem h]
    · rw [indicator_of_notMem h]
      by_contra hc
      have ht := hx hc
      exact h ⟨mem_univ _,ht.1,ht.2,mem_univ _⟩
  change (∫ x,f x ∂α.prod ((β.withDensity g).prod (γ.prod κ)))=_
  rw [integral_congr_ae hEq,integral_indicator hS]
  simp only [S,← Measure.prod_restrict,Measure.restrict_univ,restrict_withDensity hR]
  have hG : Measurable (fun x : B×(C×D) ↦ g x.1) := hg.comp measurable_fst
  rw [prod_withDensity_left hg,prod_withDensity_right hG]
  let μ := α.prod ((β.restrict R).prod ((γ.restrict U).prod κ))
  let G (x : A×(B×(C×D))) := g x.2.1
  have hGN : ∀ᵐ x ∂μ,G x<⊤ := .of_forall fun _ ↦ ENNReal.ofReal_lt_top
  change (∫ x,f x ∂μ.withDensity G)=_
  have hm : Measurable G := hG.comp measurable_snd
  rw [integral_withDensity_eq_integral_toReal_smul hm hGN f]
  simp only [G,g,Function.comp_apply,ENNReal.toReal_ofReal (hNonneg _),Complex.real_smul,μ]


variable {k l : ℕ}
local notation "F" => Fin (k+1)
local notation "J" => Fin (l+1)
local notation "M" => Matrix F F ℂ
local notation "U" => ComplexUnitary F
local notation "Y" => J→U
local notation "V" => J×(F×F)→ℝ

theorem withDensity_crossoverBulkHardAngularLikelihood_eq_restrict
    {b ε : ℝ} (hb : b≤ε) (q t W : ℝ) (ζ : U→M) (Z : Y→V) (ν : Measure Y) :
    let v (y : Y) := Real.exp (crossoverCompactChartLogAmplitude t W q (Z y) (ζ ∘ y) y)
    let w (y : Y) := ENNReal.ofReal ((crossoverRetainedAngularChart ε).indicator v y)
    ν.withDensity (crossoverBulkHardAngularLikelihood b t W q ζ Z)=
      (ν.withDensity w).restrict (crossoverRetainedAngularChart b) := by
  intro v w
  let B : Set Y := crossoverRetainedAngularChart b
  have hB : MeasurableSet B := measurableSet_crossoverRetainedAngularChart b
  rw [restrict_withDensity hB,← withDensity_indicator hB]
  congr 1
  funext y
  by_cases hy : y∈B
  · have hy₁ : y∈crossoverRetainedAngularChart ε := fun i ↦ (hy i).trans_le hb
    unfold crossoverBulkHardAngularLikelihood w
    rw [indicator_of_mem hy,indicator_of_mem hy,indicator_of_mem hy₁]
  · unfold crossoverBulkHardAngularLikelihood
    rw [indicator_of_notMem hy,indicator_of_notMem hy,ENNReal.ofReal_zero]

end NHBandPoisson
