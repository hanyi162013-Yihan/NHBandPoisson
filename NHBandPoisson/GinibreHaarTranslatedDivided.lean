module

public import NHBandPoisson.GinibreSignedDividedDensity
public import NHBandPoisson.GinibreTranslatedGramMoment
public import NHBandPoisson.GinibreHaarRadialContourError
public import NHBandPoisson.GinibreSoftGramChartError

/-! The original divided density differs from the translated radial
integral by the smooth Gram cutoff and radial contour errors. -/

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

def ginibreSchurHaarTranslatedDividedValue
    (d : R≃Site (k+1+n) (l+1))
    (p : SchurFlagSupportedPivots (k:=k+1) (schurFlagReindexedRingSupport d))
    (z : F→ℂ) (r : ℝ) (χ : U→ℝ) : ℂ := by
  classical
  let W := k+1+n
  let B (u : ComplexUnitary R) := schurFlagRingBlockMass d (schurFlagUnitaryColumns u)
  exact (schurFlagReferenceVolumeFactor (W*(l+1)) (k+1):ℂ)*
    ∫ u : ComplexUnitary R,(∫ v : T,
      (((schurFlagRowConstraintDensity (schurFlagReindexedRingSupport d) p ((6*(W:ℝ≥0))⁻¹)
        (schurFlagUnitaryColumns u) (schurFlagUpperOfSpectral z v)).toReal:ℝ):ℂ)*
        (if B u∈ginibreGramIncrementChart k l r then
          ginibreSchurGramTranslatedMoment z n χ (B u) v else 0)) ∂complexUnitaryHaar R

attribute [local irreducible] schurFlagRowConstraintDensity schurFlagHaarDetMoment
  ginibreGramBlockAmplitude ginibreGramBlockComplement ginibreRingRadialReplacementError
  ginibreRingRedistributedIntegrand ginibreSchurGramSoftRetainedMoment ginibreRingSpecialRadialFactor

set_option maxHeartbeats 2500000 in
theorem enorm_ginibreFiniteDividedDensity_sub_HaarTranslated_le
    (d : R≃Site (k+1+n) (l+1))
    (p : SchurFlagSupportedPivots (k:=k+1) (schurFlagReindexedRingSupport d))
    (hN : (k+1)+m=(k+1+n)*(l+1)) (z : F→ℂ) (qRad r θ : ℝ)
    (χ : U→ℝ) (hχ : Measurable χ) (hχI : ∀ Y,χ Y∈Icc (0:ℝ) 1)
    (hCut : ∀ Y∈ginibreAngularFieldFailure θ,χ Y=0)
    (hFin : schurFlagFiniteDividedDensity d p z≠⊤)
    (hSoft : ginibreSchurHaarSoftGramError d p z qRad r ∅ χ≠⊤)
    (hContour : ginibreSchurHaarRadialContourError d p z θ≠⊤)
    (hInt : let W : ℝ := ((k+1+n:ℕ):ℝ)
      let μ := Measure.pi (fun _ : J ↦ ginibreScaledWishartLaw W (k+1) (k+1))
      let ν := Measure.pi (fun _ : J ↦ complexUnitaryHaar F)
      ∀ᵐ u : ComplexUnitary R ∂complexUnitaryHaar R,∀ v : T,
        Integrable (fun x : (J→M)×U ↦ ginibreRingRedistributedIntegrand z (schurFlagUpperOfSpectral z v)
          (ginibreRingCanonicalAmplitude d u) (ginibreRingCanonicalComplement d u) x.1 x.2 n)
          (μ.prod ν)) :
    ‖((schurFlagFiniteDividedDensity d p z).toReal:ℂ)-
      ginibreSchurHaarTranslatedDividedValue d p z r χ‖ₑ≤
      ginibreSchurHaarSoftGramError d p z qRad r ∅ χ+ginibreSchurHaarRadialContourError d p z θ := by
  classical
  let W := k+1+n
  let σ : ℝ≥0 := ((6*(W:ℝ≥0))⁻¹)
  let S := schurFlagReindexedRingSupport d
  let c := ENNReal.ofReal (schurFlagReferenceVolumeFactor (W*(l+1)) (k+1))
  let μ := complexUnitaryHaar R
  let ν := Measure.pi (fun _ : J ↦ complexUnitaryHaar F)
  let ρ (x : Ω) := schurFlagRowConstraintDensity S p σ
    (schurFlagUnitaryColumns x.1) (schurFlagUpperOfSpectral z x.2)
  let det (x : Ω) : ℂ := (schurFlagHaarDetMoment S p σ x.1 z x.2).toReal
  let B (u : ComplexUnitary R) := schurFlagRingBlockMass d (schurFlagUnitaryColumns u)
  let C := ginibreGramIncrementChart k l r
  let f (x : Ω) := if B x.1∈C then ginibreSchurGramSoftRetainedMoment z qRad ∅ n χ (B x.1) x.2 else 0
  let g (x : Ω) := if B x.1∈C then ginibreSchurGramTranslatedMoment z n χ (B x.1) x.2 else 0
  let D (x : Ω) := ∫⁻ Y in (ginibreAngularFieldFailure θ)ᶜ,
    ‖ginibreRingRadialReplacementError n z (schurFlagUpperOfSpectral z x.2)
      (ginibreRingCanonicalAmplitude d x.1) (ginibreRingCanonicalComplement d x.1) Y‖ₑ ∂ν
  let E₀ (x : Ω) := ρ x*‖det x-f x‖ₑ
  let E (x : Ω) := ρ x*‖det x-g x‖ₑ
  have hU : Measurable (schurFlagUnitaryColumns (k:=k+1) (m:=m)) :=
    (continuous_subtype_val.matrix_submatrix id Sum.inl).measurable
  have hB : Measurable (fun x : Ω ↦ B x.1) :=
    (measurable_schurFlagRingBlockMass_field d).comp (hU.comp measurable_fst)
  have hC : MeasurableSet C := measurableSet_ginibreGramIncrementChart r
  have hf : Measurable f := Measurable.ite (hB hC)
    ((measurable_ginibreSchurGramSoftRetainedMoment z qRad ∅ n χ hχ).comp (hB.prodMk measurable_snd))
    measurable_const
  have hg : Measurable g := Measurable.ite (hB hC)
    ((measurable_ginibreSchurGramTranslatedMoment z n χ hχ).comp (hB.prodMk measurable_snd))
    measurable_const
  have hρ : Measurable ρ := (measurable_schurFlagRowConstraintDensity S p σ).comp
    ((hU.comp measurable_fst).prodMk
      (continuous_schurFlagUpperOfSpectral.measurable.comp (measurable_const.prodMk measurable_snd)))
  have hdet : Measurable det := Complex.measurable_ofReal.comp
    ((measurable_schurFlagHaarDetMoment S p σ).comp
      ((measurable_fst.prodMk measurable_const).prodMk measurable_snd)).ennreal_toReal
  have hE₀ : Measurable E₀ := hρ.mul ((hdet.sub hf).enorm)
  have hE : Measurable E := hρ.mul ((hdet.sub hg).enorm)
  have hPoint : ∀ᵐ u ∂μ,∀ v : T,‖f (u,v)-g (u,v)‖ₑ≤D (u,v) := by
    filter_upwards [hInt] with u hu v
    by_cases h : B u∈C
    · change ‖(if B u∈C then _ else (0:ℂ))-(if B u∈C then _ else (0:ℂ))‖ₑ≤_
      rw [ite_eq_left h,ite_eq_left h]
      have hQ : ginibreGramBlockAmplitude (B u)=ginibreRingCanonicalAmplitude d u := by
        unfold ginibreGramBlockAmplitude ginibreRingCanonicalAmplitude ginibreRingFrameBlockRoot B
        rfl
      have hV : ginibreGramBlockComplement (B u)=ginibreRingCanonicalComplement d u := by
        unfold ginibreGramBlockComplement ginibreRingCanonicalComplement
        rw [hQ]
      unfold D
      rw [← hQ,← hV]
      apply enorm_ginibreSoftGramMoment_sub_translated_le (n:=n) z qRad θ χ hχ hχI hCut (B u) v
      simpa only [hQ,hV] using hu v
    · simp [f,g,h]
  have hBound : c*(∫⁻ x,E x ∂μ.prod volume)≤
      ginibreSchurHaarSoftGramError d p z qRad r ∅ χ+ginibreSchurHaarRadialContourError d p z θ := by
    rw [lintegral_prod E hE.aemeasurable]
    have hLocal : ∀ᵐ u ∂μ,(∫⁻ v : T,E (u,v))≤
        (∫⁻ v : T,E₀ (u,v))+(∫⁻ v : T,ρ (u,v)*D (u,v)) := by
      filter_upwards [hPoint] with u hu
      have hm : Measurable (fun v : T ↦ E₀ (u,v)) :=
        hE₀.comp (measurable_const.prodMk measurable_id)
      rw [← lintegral_add_left hm (fun v ↦ ρ (u,v)*D (u,v))]
      apply lintegral_mono
      intro v
      change ρ (u,v)*‖det (u,v)-g (u,v)‖ₑ≤
        ρ (u,v)*‖det (u,v)-f (u,v)‖ₑ+ρ (u,v)*D (u,v)
      rw [← mul_add]
      apply mul_le_mul' le_rfl
      have h := edist_triangle (det (u,v)) (f (u,v)) (g (u,v))
      simp only [edist_eq_enorm_sub] at h
      exact h.trans (add_le_add le_rfl (hu v))
    refine (mul_le_mul' le_rfl (lintegral_mono_ae hLocal)).trans_eq ?_
    have hm : Measurable (fun u ↦ ∫⁻ v : T,E₀ (u,v)) := hE₀.lintegral_prod_right'
    rw [lintegral_add_left hm (fun u ↦ ∫⁻ v : T,ρ (u,v)*D (u,v)),mul_add]
    rfl
  have hc : c≠0 := by unfold c schurFlagReferenceVolumeFactor; positivity
  have hErr : (∫⁻ x,E x ∂μ.prod volume)≠⊤ := by
    intro h
    rw [h,ENNReal.mul_top hc] at hBound
    exact (ENNReal.add_ne_top.mpr ⟨hSoft,hContour⟩) (top_le_iff.mp hBound)
  have h := (enorm_schurFlagFiniteDividedDensity_sub_signed_le d p
    (by omega) hN z hFin g hg hErr).2
  exact h.trans hBound

end NHBandPoisson
