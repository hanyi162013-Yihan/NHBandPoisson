module

public import NHBandPoisson.GinibreSoftRetainedGramTangent
public import NHBandPoisson.GinibreGramRadialIntegrability

/-! Radial replacement under the smooth angular cutoff uses the same
absolute radial tail and translated contour error as the sharp cut. -/

@[expose] public noncomputable section

open Matrix MeasureTheory Set
open scoped ENNReal

namespace NHBandPoisson

variable {k l n : ℕ}
local notation "F" => Fin (k+1)
local notation "J" => Fin (l+1)
local notation "M" => Matrix F F ℂ
local notation "U" => (J→ComplexUnitary F)
local notation "Ω" => (J→M)×U
local notation "T" => FlagLowerEntry (k+1)→ℂ

set_option maxHeartbeats 9200000 in
theorem enorm_ginibreSchurGramSoftRetainedMoment_sub_translated_le
    (z : F→ℂ) (q θ : ℝ) {D : Set M} (hD : MeasurableSet D)
    (χ : U→ℝ) (hχ : Measurable χ) (hχI : ∀ Y,χ Y∈Icc (0:ℝ) 1)
    (hCut : ∀ Y∈ginibreAngularFieldFailure θ,χ Y=0) (B : J→M) (t : T) :
    let w : ℝ := ((k+1+n:ℕ):ℝ)
    let Q := ginibreGramBlockAmplitude B
    let V := ginibreGramBlockComplement B
    let A := schurFlagUpperOfSpectral z t
    let S : Set U := (ginibreAngularFieldFailure θ)ᶜ
    let μ := Measure.pi (fun _ : J ↦ ginibreScaledWishartLaw w (k+1) (k+1))
    let ν := Measure.pi (fun _ : J ↦ complexUnitaryHaar F)
    let G (x : Ω) := ginibreRingRedistributedIntegrand z A Q V x.1 x.2 n
    let H (Y : U) := ginibreRingRadialReplacementPrefactor w n z Y*
      ∫ X : J→M,ginibreRingSpecialRadialFactor z A Q V
        (fun i ↦ X i-ginibreRingRadialShift z Y i) Y
        ∂Measure.pi (fun _ : J ↦ ginibreScaledWishartLaw w (k+1+n) (k+1))
    let E := ∫⁻ Y in S,‖ginibreRingRadialReplacementError n z A Q V Y‖ₑ ∂ν
    Integrable G (μ.prod ν) → E<⊤ →
      Integrable (fun Y ↦ (χ Y:ℂ)*H Y) ν ∧
      ‖ginibreSchurGramSoftRetainedMoment z q D n χ B t-
        (∫ Y,(χ Y:ℂ)*H Y ∂ν)‖ₑ≤
        (∫⁻ x in (ginibreRadialRetainedField q D)ᶜ,‖G x‖ₑ ∂μ.prod ν)+E := by
  intro w Q V A S μ ν G H E hG hE
  let _ : IsProbabilityMeasure (ginibreScaledWishartLaw w (k+1) (k+1)) := by
    unfold ginibreScaledWishartLaw
    exact (Measure.isProbabilityMeasure_map_iff
      ((continuous_id.const_smul w⁻¹).measurable.aemeasurable)).mpr inferInstance
  let _ : IsProbabilityMeasure μ := by unfold μ; infer_instance
  let _ : IsProbabilityMeasure ν := by unfold ν; infer_instance
  let R := ginibreRadialRetainedField (l:=l) q D
  let K (Y : U) := ∫ X,G (X,Y) ∂μ
  let Fc (x : Ω) := (χ x.2:ℂ)*G x
  have hR : MeasurableSet R := measurableSet_ginibreRadialRetainedField q hD
  have hS : MeasurableSet S := (measurableSet_ginibreAngularFieldFailure θ).compl
  have hχ₁ (Y : U) : ‖(χ Y:ℂ)‖≤1 := by
    rw [Complex.norm_real,Real.norm_of_nonneg (hχI Y).1]
    exact (hχI Y).2
  have hF : Integrable Fc (μ.prod ν) := hG.norm.mono'
    ((Complex.measurable_ofReal.comp (hχ.comp measurable_snd)).aestronglyMeasurable.mul
      hG.aestronglyMeasurable)
    (ae_of_all _ fun x ↦ by unfold Fc; rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (hχ₁ _))
  have hK : Integrable K ν := hG.swap.integral_prod_left
  have hH : IntegrableOn H S ν :=
    integrableOn_ginibreRingTranslatedRadialIntegral (n:=n) z A Q V S hG hE
  have hHχ : IntegrableOn (fun Y ↦ (χ Y:ℂ)*H Y) S ν := (hH.norm.mono'
    ((Complex.measurable_ofReal.comp hχ).aestronglyMeasurable.mul hH.aestronglyMeasurable)
    (ae_of_all _ fun Y ↦ by rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (hχ₁ _)))
  have hOff (Y : U) (hY : Y∉S) : χ Y=0 := hCut Y (by simpa only [S,mem_compl_iff,not_not] using hY)
  have hI : Integrable (fun Y ↦ (χ Y:ℂ)*H Y) ν := by
    refine (hHχ.integrable_indicator hS).congr (ae_of_all _ fun Y ↦ ?_)
    by_cases hY : Y∈S
    · rw [indicator_of_mem hY]
    · rw [indicator_of_notMem hY]
      change 0=(χ Y:ℂ)*H Y
      rw [hOff Y hY,Complex.ofReal_zero,zero_mul]
  refine ⟨hI,?_⟩
  have hEq : (∫ x,Fc x ∂μ.prod ν)=∫ Y,(χ Y:ℂ)*K Y ∂ν := by
    rw [integral_prod_symm Fc hF]
    simp_rw [Fc,integral_const_mul]
    rfl
  have hErr₁ : ‖ginibreSchurGramSoftRetainedMoment z q D n χ B t-
      (∫ x,Fc x ∂μ.prod ν)‖ₑ≤∫⁻ x in Rᶜ,‖G x‖ₑ ∂μ.prod ν := by
    change ‖(∫ x in R,Fc x ∂μ.prod ν)-(∫ x,Fc x ∂μ.prod ν)‖ₑ≤_
    rw [← integral_add_compl hR hF,sub_add_cancel_left,enorm_neg]
    apply (enorm_integral_le_lintegral_enorm Fc).trans
    apply lintegral_mono
    intro x
    change ‖Fc x‖ₑ≤‖G x‖ₑ
    unfold Fc
    rw [← ofReal_norm,← ofReal_norm (G x),norm_mul]
    exact ENNReal.ofReal_le_ofReal (mul_le_of_le_one_left (norm_nonneg _) (hχ₁ _))
  have hKχ : Integrable (fun Y ↦ (χ Y:ℂ)*K Y) ν := by
    exact hK.norm.mono' ((Complex.measurable_ofReal.comp hχ).aestronglyMeasurable.mul hK.aestronglyMeasurable)
      (ae_of_all _ fun Y ↦ by rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (hχ₁ _))
  have hErr₂ : ‖(∫ Y,(χ Y:ℂ)*K Y ∂ν)-(∫ Y,(χ Y:ℂ)*H Y ∂ν)‖ₑ≤E := by
    rw [← integral_sub hKχ hI]
    apply (enorm_integral_le_lintegral_enorm _).trans
    unfold E
    rw [← lintegral_indicator hS]
    apply lintegral_mono
    intro Y
    change ‖(χ Y:ℂ)*K Y-(χ Y:ℂ)*H Y‖ₑ≤_
    rw [← mul_sub]
    by_cases hY : Y∈S
    · rw [indicator_of_mem hY,← ofReal_norm,← ofReal_norm (ginibreRingRadialReplacementError n z A Q V Y),norm_mul]
      exact ENNReal.ofReal_le_ofReal (mul_le_of_le_one_left (norm_nonneg _) (hχ₁ _))
    · rw [indicator_of_notMem hY,hOff Y hY,Complex.ofReal_zero,zero_mul,enorm_zero]
  rw [← hEq] at hErr₂
  have hTriangle := edist_triangle (ginibreSchurGramSoftRetainedMoment z q D n χ B t)
    (∫ x,Fc x ∂μ.prod ν) (∫ Y,(χ Y:ℂ)*H Y ∂ν)
  simp only [edist_eq_enorm_sub] at hTriangle
  exact hTriangle.trans (add_le_add hErr₁ hErr₂)

end NHBandPoisson
