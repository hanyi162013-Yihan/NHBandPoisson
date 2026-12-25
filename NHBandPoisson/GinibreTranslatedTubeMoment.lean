module

public import NHBandPoisson.GinibreTranslatedGramMoment
public import NHBandPoisson.GinibreTranslatedRadialAngularTail

/-! The signed angular moment changes by the absolute translated
radial tube error when the Wishart law is restricted. -/

@[expose] public noncomputable section

open Matrix MeasureTheory Set
open scoped ENNReal

namespace NHBandPoisson

variable {k l n m : ℕ}
local notation "F" => Fin (k+1)
local notation "J" => Fin (l+1)
local notation "M" => Matrix F F ℂ
local notation "R" => F⊕Fin m
local notation "U" => (J→ComplexUnitary F)
local notation "T" => FlagLowerEntry (k+1)→ℂ

theorem enorm_integral_difference_le_lintegral {Ω : Type*} [MeasurableSpace Ω]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (μ : Measure Ω) (f g : Ω→E) (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ) :
    ‖(∫ x,f x ∂μ)-(∫ x,g x ∂μ)‖ₑ≤∫⁻ x,‖f x-g x‖ₑ ∂μ := by
  by_cases hTop : (∫⁻ x,‖f x-g x‖ₑ ∂μ)=⊤
  · rw [hTop]
    exact le_top
  have hI : Integrable (f-g) μ := ⟨hf.sub hg,hasFiniteIntegral_iff_enorm.mpr
    (lt_top_iff_ne_top.mpr hTop)⟩
  by_cases hF : Integrable f μ
  · have hG : Integrable g μ := (hF.sub hI).congr
      (ae_of_all _ fun x ↦ sub_sub_cancel (f x) (g x))
    rw [← integral_sub hF hG]
    exact enorm_integral_le_lintegral_enorm _
  · have hG : ¬ Integrable g μ := fun hG ↦ hF ((hG.add hI).congr
      (ae_of_all _ fun x ↦ by change g x+(f x-g x)=f x; abel))
    rw [integral_undef hF,integral_undef hG,sub_zero,enorm_zero]
    exact bot_le

def ginibreTranslatedWishartTubeMeasure (k l n : ℕ) (r : ℝ) :
    Measure (Fin (l+1)→Matrix (Fin (k+1)) (Fin (k+1)) ℂ) :=
  (Measure.pi (fun _ : Fin (l+1) ↦ ginibreScaledWishartLaw ((k+1+n:ℕ):ℝ) (k+1+n) (k+1))).restrict
    (ginibreScalarWishartTube (k:=k) (l:=l) r)

instance instFiniteGinibreTranslatedWishartTubeMeasure (k l n : ℕ) (r : ℝ) :
    IsFiniteMeasure (ginibreTranslatedWishartTubeMeasure k l n r) := by
  let W := ((k+1+n:ℕ):ℝ)
  let _ : IsProbabilityMeasure (ginibreScaledWishartLaw W (k+1+n) (k+1)) := by
    unfold ginibreScaledWishartLaw
    exact (Measure.isProbabilityMeasure_map_iff
      ((continuous_id.const_smul W⁻¹).measurable.aemeasurable)).mpr inferInstance
  unfold ginibreTranslatedWishartTubeMeasure
  change IsFiniteMeasure ((Measure.pi (fun _ : Fin (l+1) ↦ ginibreScaledWishartLaw W (k+1+n) (k+1))).restrict _)
  infer_instance

set_option maxHeartbeats 3700000 in
theorem enorm_ginibreSchurGramTranslatedMoment_sub_tube_le
    (d : R≃Site (k+1+n) (l+1)) (u : ComplexUnitary R) (z : F→ℂ) (v : T) (r θ : ℝ)
    (χ : U→ℝ) (hχ : Measurable χ)
    (hRange : ∀ Y,χ Y∈Icc (0:ℝ) 1) (hCut : ∀ Y∈ginibreAngularFieldFailure θ,χ Y=0) :
    let B := schurFlagRingBlockMass d (schurFlagUnitaryColumns u)
    let ν := Measure.pi (fun _ : J ↦ complexUnitaryHaar F)
    let μ := ginibreTranslatedWishartTubeMeasure k l n r
    ‖ginibreSchurGramTranslatedMoment z n χ B v-ginibreSchurGramTranslatedMomentOfMeasure μ z n χ B v‖ₑ≤
      ∫⁻ Y in (ginibreAngularFieldFailure θ)ᶜ,
        ‖ginibreRadialTranslatedTubeError d u z (schurFlagUpperOfSpectral z v) r Y‖ₑ ∂ν := by
  intro B ν μ
  let W := ((k+1+n:ℕ):ℝ)
  let μ₀ := Measure.pi (fun _ : J ↦ ginibreScaledWishartLaw W (k+1+n) (k+1))
  let A := schurFlagUpperOfSpectral z v
  let Q := ginibreGramBlockAmplitude B
  let P := ginibreGramBlockComplement B
  let S (Y : U) (X : J→M) := ginibreRingSpecialRadialFactor z A Q P
    (fun i ↦ X i-ginibreRingRadialShift z Y i) Y
  let H (η : Measure (J→M)) (Y : U) := ginibreRingRadialReplacementPrefactor W n z Y*∫ X,S Y X ∂η
  let G (η : Measure (J→M)) (Y : U) := (χ Y:ℂ)*H η Y
  let _ : IsProbabilityMeasure (ginibreScaledWishartLaw W (k+1+n) (k+1)) := by
    unfold ginibreScaledWishartLaw
    exact (Measure.isProbabilityMeasure_map_iff
      ((continuous_id.const_smul W⁻¹).measurable.aemeasurable)).mpr inferInstance
  let _ : IsProbabilityMeasure μ₀ := by unfold μ₀; infer_instance
  have hG (η : Measure (J→M)) [SFinite η] : Measurable (G η) :=
    (Complex.measurable_ofReal.comp hχ).mul
      (measurable_ginibreRingTranslatedRadialIntegral_measure (n:=n) W η z
        (measurable_const (a:=A)) (measurable_const (a:=Q)) (measurable_const (a:=P)) measurable_id)
  change ‖(∫ Y,G μ₀ Y ∂ν)-(∫ Y,G μ Y ∂ν)‖ₑ≤_
  refine (enorm_integral_difference_le_lintegral ν _ _ (hG μ₀).aestronglyMeasurable
    (hG μ).aestronglyMeasurable).trans ?_
  let Bθ : Set U := (ginibreAngularFieldFailure θ)ᶜ
  have hBθ : MeasurableSet Bθ := (measurableSet_ginibreAngularFieldFailure θ).compl
  rw [← lintegral_indicator hBθ]
  apply lintegral_mono
  intro Y
  change ‖G μ₀ Y-G μ Y‖ₑ≤_
  by_cases hY : Y∈Bθ
  · rw [indicator_of_mem hY]
    unfold G
    rw [← mul_sub,enorm_mul]
    have hχ₁ : ‖(χ Y:ℂ)‖ₑ≤1 := by
      rw [← ofReal_norm,Complex.norm_real,Real.norm_of_nonneg (hRange Y).1,← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (hRange Y).2
    have hEq : H μ₀ Y-H μ Y=ginibreRadialTranslatedTubeError d u z A r Y := by
      unfold H
      rw [← mul_sub]
      rfl
    rw [hEq]
    exact mul_le_of_le_one_left bot_le hχ₁
  · have hZero : χ Y=0 := hCut Y (by simpa only [Bθ,mem_compl_iff,not_not] using hY)
    rw [indicator_of_notMem hY]
    simp only [G,hZero,Complex.ofReal_zero,zero_mul,sub_self,enorm_zero,le_refl]

end NHBandPoisson
