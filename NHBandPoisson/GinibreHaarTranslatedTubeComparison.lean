module

public import NHBandPoisson.GinibreHaarTranslatedDivided
public import NHBandPoisson.GinibreHaarRadialTubeTail
public import NHBandPoisson.GinibreTranslatedTubeMoment

/-! The Haar divided expression with the translated Wishart field
restricted to a bounded tube differs by the integrated tube error. -/

@[expose] public noncomputable section

open Matrix MeasureTheory Set
open scoped ENNReal NNReal

namespace NHBandPoisson

variable {k l n m : ℕ}
local notation "F" => Fin (k+1)
local notation "J" => Fin (l+1)
local notation "M" => Matrix F F ℂ
local notation "R" => F⊕Fin m
local notation "U" => (J→ComplexUnitary F)
local notation "T" => FlagLowerEntry (k+1)→ℂ
local notation "Ω" => ComplexUnitary R×T

def ginibreSchurHaarTranslatedTubeDividedValue
    (d : R≃Site (k+1+n) (l+1))
    (p : SchurFlagSupportedPivots (k:=k+1) (schurFlagReindexedRingSupport d))
    (z : F→ℂ) (rGram r : ℝ) (χ : U→ℝ) : ℂ := by
  classical
  let W := k+1+n
  let B (u : ComplexUnitary R) := schurFlagRingBlockMass d (schurFlagUnitaryColumns u)
  let μ := ginibreTranslatedWishartTubeMeasure k l n r
  exact (schurFlagReferenceVolumeFactor (W*(l+1)) (k+1):ℂ)*
    ∫ u : ComplexUnitary R,(∫ v : T,
      ((schurFlagRowConstraintDensity (schurFlagReindexedRingSupport d) p ((6*(W:ℝ≥0))⁻¹)
        (schurFlagUnitaryColumns u) (schurFlagUpperOfSpectral z v)).toReal:ℂ)*
        (if B u∈ginibreGramIncrementChart k l rGram then
          ginibreSchurGramTranslatedMomentOfMeasure μ z n χ (B u) v else 0)) ∂complexUnitaryHaar R

attribute [local irreducible] schurFlagRowConstraintDensity ginibreSchurGramTranslatedMoment
  ginibreSchurGramTranslatedMomentOfMeasure ginibreRadialTranslatedTubeError

set_option maxHeartbeats 5000000 in
theorem enorm_ginibreHaarTranslatedDivided_sub_tube_le
    (d : R≃Site (k+1+n) (l+1))
    (p : SchurFlagSupportedPivots (k:=k+1) (schurFlagReindexedRingSupport d))
    (z : F→ℂ) (rGram r θ : ℝ) (χ : U→ℝ) (hχ : Measurable χ)
    (hRange : ∀ Y,χ Y∈Icc (0:ℝ) 1) (hCut : ∀ Y∈ginibreAngularFieldFailure θ,χ Y=0) :
    ‖ginibreSchurHaarTranslatedDividedValue d p z rGram χ-
      ginibreSchurHaarTranslatedTubeDividedValue d p z rGram r χ‖ₑ≤
      ginibreSchurHaarTranslatedTubeError d p z r θ := by
  classical
  let W := k+1+n
  let c := schurFlagReferenceVolumeFactor (W*(l+1)) (k+1)
  let γ := complexUnitaryHaar R
  let ν := Measure.pi (fun _ : J ↦ complexUnitaryHaar F)
  let μ := ginibreTranslatedWishartTubeMeasure k l n r
  let A (v : T) := schurFlagUpperOfSpectral z v
  let B (u : ComplexUnitary R) := schurFlagRingBlockMass d (schurFlagUnitaryColumns u)
  let C := ginibreGramIncrementChart k l rGram
  let ρ (x : Ω) := schurFlagRowConstraintDensity (schurFlagReindexedRingSupport d) p ((6*(W:ℝ≥0))⁻¹)
    (schurFlagUnitaryColumns x.1) (A x.2)
  let f (x : Ω) := if B x.1∈C then ginibreSchurGramTranslatedMoment z n χ (B x.1) x.2 else 0
  let g (x : Ω) := if B x.1∈C then ginibreSchurGramTranslatedMomentOfMeasure μ z n χ (B x.1) x.2 else 0
  let F₀ (x : Ω) := ((ρ x).toReal:ℂ)*f x
  let G₀ (x : Ω) := ((ρ x).toReal:ℂ)*g x
  let D (x : Ω) := ∫⁻ Y in (ginibreAngularFieldFailure θ)ᶜ,
    ‖ginibreRadialTranslatedTubeError d x.1 z (A x.2) r Y‖ₑ ∂ν
  have hU : Measurable (schurFlagUnitaryColumns (k:=k+1) (m:=m)) :=
    (continuous_subtype_val.matrix_submatrix id Sum.inl).measurable
  have hB : Measurable (fun x : Ω ↦ B x.1) :=
    (measurable_schurFlagRingBlockMass_field d).comp (hU.comp measurable_fst)
  have hC : MeasurableSet C := measurableSet_ginibreGramIncrementChart rGram
  have hρ : Measurable ρ :=
    (measurable_schurFlagRowConstraintDensity (schurFlagReindexedRingSupport d) p ((6*(W:ℝ≥0))⁻¹)).comp
      ((hU.comp measurable_fst).prodMk
        (continuous_schurFlagUpperOfSpectral.measurable.comp (measurable_const.prodMk measurable_snd)))
  have hf : Measurable f := Measurable.ite (hB hC)
    ((measurable_ginibreSchurGramTranslatedMoment z n χ hχ).comp (hB.prodMk measurable_snd)) measurable_const
  have hg : Measurable g := Measurable.ite (hB hC)
    ((measurable_ginibreSchurGramTranslatedMomentOfMeasure μ z n χ hχ).comp (hB.prodMk measurable_snd)) measurable_const
  have hF₀ : Measurable F₀ := (Complex.measurable_ofReal.comp hρ.ennreal_toReal).mul hf
  have hG₀ : Measurable G₀ := (Complex.measurable_ofReal.comp hρ.ennreal_toReal).mul hg
  let F₁ (u : ComplexUnitary R) := ∫ v : T,F₀ (u,v)
  let G₁ (u : ComplexUnitary R) := ∫ v : T,G₀ (u,v)
  have hF₁ : Measurable F₁ := hF₀.stronglyMeasurable.integral_prod_right'.measurable
  have hG₁ : Measurable G₁ := hG₀.stronglyMeasurable.integral_prod_right'.measurable
  have hc : 0≤c := by unfold c schurFlagReferenceVolumeFactor; positivity
  change ‖(c:ℂ)*(∫ u,F₁ u ∂γ)-(c:ℂ)*(∫ u,G₁ u ∂γ)‖ₑ≤
    ENNReal.ofReal c*(∫⁻ u,(∫⁻ v : T,ρ (u,v)*D (u,v)) ∂γ)
  rw [← mul_sub,enorm_mul,← ofReal_norm (c:ℂ),Complex.norm_real,Real.norm_of_nonneg hc]
  apply mul_le_mul' le_rfl
  refine (enorm_integral_difference_le_lintegral γ F₁ G₁ hF₁.aestronglyMeasurable hG₁.aestronglyMeasurable).trans ?_
  apply lintegral_mono
  intro u
  have hFu : Measurable (fun v : T ↦ F₀ (u,v)) := hF₀.comp (measurable_const.prodMk measurable_id)
  have hGu : Measurable (fun v : T ↦ G₀ (u,v)) := hG₀.comp (measurable_const.prodMk measurable_id)
  refine (enorm_integral_difference_le_lintegral volume _ _ hFu.aestronglyMeasurable hGu.aestronglyMeasurable).trans ?_
  apply lintegral_mono
  intro v
  change ‖((ρ (u,v)).toReal:ℂ)*f (u,v)-((ρ (u,v)).toReal:ℂ)*g (u,v)‖ₑ≤ρ (u,v)*D (u,v)
  rw [← mul_sub,enorm_mul]
  have hLe : ‖((ρ (u,v)).toReal:ℂ)‖ₑ≤ρ (u,v) := by
    rw [← ofReal_norm,Complex.norm_real,Real.norm_of_nonneg ENNReal.toReal_nonneg]
    by_cases h : ρ (u,v)=⊤
    · rw [h]
      exact le_top
    · rw [ENNReal.ofReal_toReal h]
  apply mul_le_mul' hLe
  by_cases h : B u∈C
  · change ‖(if B u∈C then _ else (0:ℂ))-(if B u∈C then _ else (0:ℂ))‖ₑ≤_
    rw [ite_eq_left h,ite_eq_left h]
    exact enorm_ginibreSchurGramTranslatedMoment_sub_tube_le d u z v r θ χ hχ hRange hCut
  · simp [f,g,h]

end NHBandPoisson
