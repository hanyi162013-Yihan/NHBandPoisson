module

public import NHBandPoisson.GinibreSoftGramRadialTransfer

/-! The translated radial moment under the smooth angular cutoff is measurable
in the block Gram matrices and the Schur triangular entries. -/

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

def ginibreSchurGramTranslatedMomentOfMeasure
    (μ : Measure (J→M)) (z : F→ℂ) (n : ℕ) (χ : U→ℝ) (B : J→M) (t : T) : ℂ :=
  let W := ((k+1+n:ℕ):ℝ)
  let ν := Measure.pi (fun _ : J ↦ complexUnitaryHaar F)
  ∫ Y,(χ Y:ℂ)*(ginibreRingRadialReplacementPrefactor W n z Y*
    ∫ X : J→M,ginibreRingSpecialRadialFactor z (schurFlagUpperOfSpectral z t)
      (ginibreGramBlockAmplitude B) (ginibreGramBlockComplement B)
      (fun i ↦ X i-ginibreRingRadialShift z Y i) Y ∂μ) ∂ν

theorem measurable_ginibreSchurGramTranslatedMomentOfMeasure
    (μ : Measure (J→M)) [SFinite μ] (z : F→ℂ) (n : ℕ) (χ : U→ℝ) (hχ : Measurable χ) :
    Measurable (fun p : (J→M)×T ↦ ginibreSchurGramTranslatedMomentOfMeasure μ z n χ p.1 p.2) := by
  let S := ((J→M)×T)×U
  have hA : Measurable (fun x : S ↦ schurFlagUpperOfSpectral z x.1.2) :=
    continuous_schurFlagUpperOfSpectral.measurable.comp
      (measurable_const.prodMk (measurable_snd.comp measurable_fst))
  have hB : Measurable (fun x : S ↦ x.1.1) := measurable_fst.comp measurable_fst
  have hH := measurable_ginibreRingTranslatedRadialIntegral_measure (n:=n) ((k+1+n:ℕ):ℝ) μ z hA
    (measurable_ginibreGramBlockAmplitude.comp hB)
    (measurable_ginibreGramBlockComplement.comp hB) (measurable_snd : Measurable (Prod.snd : S→U))
  have hS := ((Complex.measurable_ofReal.comp (hχ.comp measurable_snd)).mul hH).stronglyMeasurable
  exact (hS.integral_prod_right' (ν:=Measure.pi fun _ : J ↦ complexUnitaryHaar F)).measurable

def ginibreSchurGramTranslatedMoment
    (z : F→ℂ) (n : ℕ) (χ : U→ℝ) (B : J→M) (t : T) : ℂ :=
  let W := ((k+1+n:ℕ):ℝ)
  let μ := Measure.pi (fun _ : J ↦ ginibreScaledWishartLaw W (k+1+n) (k+1))
  ginibreSchurGramTranslatedMomentOfMeasure μ z n χ B t

theorem measurable_ginibreSchurGramTranslatedMoment
    (z : F→ℂ) (n : ℕ) (χ : U→ℝ) (hχ : Measurable χ) :
    Measurable (fun p : (J→M)×T ↦ ginibreSchurGramTranslatedMoment z n χ p.1 p.2) := by
  let W := ((k+1+n:ℕ):ℝ)
  let μ := Measure.pi (fun _ : J ↦ ginibreScaledWishartLaw W (k+1+n) (k+1))
  let _ : IsProbabilityMeasure (ginibreScaledWishartLaw W (k+1+n) (k+1)) := by
    unfold ginibreScaledWishartLaw
    exact (Measure.isProbabilityMeasure_map_iff
      ((continuous_id.const_smul W⁻¹).measurable.aemeasurable)).mpr inferInstance
  let _ : IsProbabilityMeasure μ := by unfold μ; infer_instance
  exact measurable_ginibreSchurGramTranslatedMomentOfMeasure μ z n χ hχ

attribute [local irreducible] ginibreSchurGramSoftRetainedMoment ginibreSchurGramTranslatedMoment
  ginibreRingRedistributedIntegrand ginibreRingRadialReplacementError

set_option maxHeartbeats 2200000 in
theorem enorm_ginibreSoftGramMoment_sub_translated_le
    (z : F→ℂ) (q θ : ℝ) (χ : U→ℝ) (hχ : Measurable χ)
    (hRange : ∀ Y,χ Y∈Icc (0:ℝ) 1) (hCut : ∀ Y∈ginibreAngularFieldFailure θ,χ Y=0)
    (B : J→M) (v : T) :
    let W := ((k+1+n:ℕ):ℝ)
    let μ := Measure.pi (fun _ : J ↦ ginibreScaledWishartLaw W (k+1) (k+1))
    let ν := Measure.pi (fun _ : J ↦ complexUnitaryHaar F)
    let A := schurFlagUpperOfSpectral z v
    let Q := ginibreGramBlockAmplitude B
    let V := ginibreGramBlockComplement B
    Integrable (fun x : (J→M)×U ↦ ginibreRingRedistributedIntegrand z A Q V x.1 x.2 n) (μ.prod ν) →
    ‖ginibreSchurGramSoftRetainedMoment z q ∅ n χ B v-ginibreSchurGramTranslatedMoment z n χ B v‖ₑ≤
      ∫⁻ Y in (ginibreAngularFieldFailure θ)ᶜ,‖ginibreRingRadialReplacementError n z A Q V Y‖ₑ ∂ν := by
  intro W μ ν A Q V hI
  let E := ∫⁻ Y in (ginibreAngularFieldFailure θ)ᶜ,
    ‖ginibreRingRadialReplacementError n z A Q V Y‖ₑ ∂ν
  change _≤E
  by_cases hE : E=⊤
  · rw [hE]
    exact le_top
  have h := (enorm_ginibreSchurGramSoftRetainedMoment_sub_translated_le (n:=n) z q θ
    (D:=∅) MeasurableSet.empty χ hχ hRange hCut B v hI (show E<⊤ from lt_top_iff_ne_top.mpr hE)).2
  have hR : ginibreRadialRetainedField (k:=k) (l:=l) q (∅ : Set M)=univ := by
    ext x
    simp [ginibreRadialRetainedField]
  unfold ginibreSchurGramTranslatedMoment ginibreSchurGramTranslatedMomentOfMeasure
  simpa only [hR,compl_univ,Measure.restrict_empty,lintegral_zero_measure,zero_add] using h

end NHBandPoisson
