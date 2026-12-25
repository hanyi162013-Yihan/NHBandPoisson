module

public import NHBandPoisson.GinibreGramRadialReplacement
public import NHBandPoisson.GinibreRadialReplacementAngularIntegral
public import NHBandPoisson.GinibreRedistributedIntegrability

/-! The two radial operations on the retained signed Gram moment are
controlled separately: removing the radial exclusion and translating
the full radial integral. -/

@[expose] public noncomputable section

open Matrix MeasureTheory Set
open scoped ENNReal

namespace NHBandPoisson

variable {k l n : ℕ}
local notation "F" => Fin k
local notation "J" => Fin (l+1)
local notation "M" => Matrix F F ℂ
local notation "Ω" => ((J→M)×(J→ComplexUnitary F))

set_option maxHeartbeats 5500000 in
theorem enorm_ginibreSchurGramRetainedMoment_sub_radialIntegral_le
    (z : F→ℂ) (q θ : ℝ) {D : Set M} (hD : MeasurableSet D)
    (B : J→M) (v : FlagLowerEntry k→ℂ) :
    let w : ℝ := ((k+n:ℕ):ℝ)
    let Q := ginibreGramBlockAmplitude B
    let U := ginibreGramBlockComplement B
    let A := schurFlagUpperOfSpectral z v
    let T : Set (J→ComplexUnitary F) := (ginibreAngularFieldFailure θ)ᶜ
    let μ := Measure.pi (fun _ : J ↦ ginibreScaledWishartLaw w k k)
    let ν := Measure.pi (fun _ : J ↦ complexUnitaryHaar F)
    let G (x : Ω) := ginibreRingRedistributedIntegrand z A Q U x.1 x.2 n
    let H (Y : J→ComplexUnitary F) := ginibreRingRadialReplacementPrefactor w n z Y*
      ∫ X : J→M,ginibreRingSpecialRadialFactor z A Q U
        (fun i ↦ X i-ginibreRingRadialShift z Y i) Y
        ∂Measure.pi (fun _ : J ↦ ginibreScaledWishartLaw w (k+n) k)
    Integrable G (μ.prod ν) → IntegrableOn H T ν →
      ‖ginibreSchurGramRetainedMoment z q θ D n B v-(∫ Y in T,H Y ∂ν)‖ₑ ≤
        (∫⁻ x in ginibreRadialAngularRejected q θ D,‖G x‖ₑ ∂μ.prod ν)+
        (∫⁻ Y in T,‖ginibreRingRadialReplacementError n z A Q U Y‖ₑ ∂ν) := by
  intro w Q U A T μ ν G H hG hH
  let R : Set Ω := ginibreRadialAngularRejected q θ D
  let V : Set Ω := (univ : Set (J→M)) ×ˢ T
  let K (Y : J→ComplexUnitary F) := ∫ X,G (X,Y) ∂μ
  have hR : MeasurableSet R := measurableSet_ginibreRadialAngularRejected q θ hD
  have hT : MeasurableSet T := (measurableSet_ginibreAngularFieldFailure θ).compl
  have hV : MeasurableSet V := MeasurableSet.univ.prod hT
  let _ : IsProbabilityMeasure (ginibreScaledWishartLaw w k k) := by
    unfold ginibreScaledWishartLaw
    exact (Measure.isProbabilityMeasure_map_iff
      ((continuous_id.const_smul w⁻¹).measurable.aemeasurable)).mpr inferInstance
  let _ : IsProbabilityMeasure μ := by unfold μ; infer_instance
  let _ : IsProbabilityMeasure ν := by unfold ν; infer_instance
  have hUse : Rᶜ⊆V := by
    intro x h
    exact ⟨mem_univ _,fun hBad ↦ h (Or.inr hBad)⟩
  have hRestrict : (μ.prod ν).restrict V=μ.prod (ν.restrict T) := by
    change (μ.prod ν).restrict (univ ×ˢ T)=_
    rw [← Measure.prod_restrict,Measure.restrict_univ]
  have hG' : Integrable G (μ.prod (ν.restrict T)) := hRestrict ▸ hG.restrict
  have hK : IntegrableOn K T ν := hG'.swap.integral_prod_left
  have hFull : (∫ x in V,G x ∂μ.prod ν)=(∫ Y in T,K Y ∂ν) := by
    rw [hRestrict]
    exact integral_prod_symm G hG'
  have hSplit : (∫ x in Rᶜ,G x ∂μ.prod ν)+(∫ x in V∩R,G x ∂μ.prod ν)=
      ∫ x in V,G x ∂μ.prod ν := by
    have hs : Rᶜ ∪ (V∩R)=V := by
      ext x
      constructor
      · rintro (hx|hx)
        · exact hUse hx
        · exact hx.1
      · intro hx
        by_cases hxR : x∈R
        · exact Or.inr ⟨hx,hxR⟩
        · exact Or.inl hxR
    have hd : Disjoint Rᶜ (V∩R) :=
      disjoint_compl_left.mono_right inter_subset_right
    rw [← setIntegral_union hd (hV.inter hR) hG.integrableOn hG.integrableOn,hs]
  have hD₁ : ‖ginibreSchurGramRetainedMoment z q θ D n B v-(∫ Y in T,K Y ∂ν)‖ₑ ≤
      ∫⁻ x in R,‖G x‖ₑ ∂μ.prod ν := by
    change ‖(∫ x in Rᶜ,G x ∂μ.prod ν)-(∫ Y in T,K Y ∂ν)‖ₑ≤_
    rw [← hFull,← hSplit,sub_add_cancel_left,enorm_neg]
    exact (enorm_integral_le_lintegral_enorm G).trans
      (lintegral_mono_set inter_subset_right)
  have hD₂ : ‖(∫ Y in T,K Y ∂ν)-(∫ Y in T,H Y ∂ν)‖ₑ ≤
      ∫⁻ Y in T,‖ginibreRingRadialReplacementError n z A Q U Y‖ₑ ∂ν := by
    rw [← integral_sub hK hH]
    exact enorm_integral_le_lintegral_enorm _
  have hTriangle := edist_triangle (ginibreSchurGramRetainedMoment z q θ D n B v)
    (∫ Y in T,K Y ∂ν) (∫ Y in T,H Y ∂ν)
  simp only [edist_eq_enorm_sub] at hTriangle
  exact hTriangle.trans (add_le_add hD₁ hD₂)

end NHBandPoisson
