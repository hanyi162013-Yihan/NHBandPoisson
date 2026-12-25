module

public import NHBandPoisson.GinibreHaarTubeMarkedOrbital
public import NHBandPoisson.GinibreMarkedHaarDifference

/-! The full, translated, and bounded-tube Schur integrals retain the
same flag mark. Their differences are controlled by the original
unmarked error budgets multiplied by the envelope of the mark. -/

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

def ginibreSchurHaarMarkedValue
    (d : R≃Site (k+1+n) (l+1))
    (p : SchurFlagSupportedPivots (k:=k+1) (schurFlagReindexedRingSupport d))
    (z : F→ℂ) (mark : (J→M)→ℂ) : ℂ :=
  let W := k+1+n
  let B (u : ComplexUnitary R) := schurFlagRingBlockMass d (schurFlagUnitaryColumns u)
  let S := schurFlagReindexedRingSupport d
  let σ := ((6*(W:ℝ≥0))⁻¹)
  (schurFlagReferenceVolumeFactor (W*(l+1)) (k+1):ℂ)*
    ∫ u : ComplexUnitary R,mark (B u)*(∫ v : T,
      ((schurFlagRowConstraintDensity S p σ (schurFlagUnitaryColumns u)
        (schurFlagUpperOfSpectral z v)).toReal:ℂ)*
          ((schurFlagHaarDetMoment S p σ u z v).toReal:ℂ)) ∂complexUnitaryHaar R

def ginibreSchurHaarTranslatedMarkedValue
    (d : R≃Site (k+1+n) (l+1))
    (p : SchurFlagSupportedPivots (k:=k+1) (schurFlagReindexedRingSupport d))
    (z : F→ℂ) (r : ℝ) (χ : U→ℝ) (mark : (J→M)→ℂ) : ℂ := by
  classical
  let W := k+1+n
  let B (u : ComplexUnitary R) := schurFlagRingBlockMass d (schurFlagUnitaryColumns u)
  exact (schurFlagReferenceVolumeFactor (W*(l+1)) (k+1):ℂ)*
    ∫ u : ComplexUnitary R,mark (B u)*(∫ v : T,
      (((schurFlagRowConstraintDensity (schurFlagReindexedRingSupport d) p ((6*(W:ℝ≥0))⁻¹)
        (schurFlagUnitaryColumns u) (schurFlagUpperOfSpectral z v)).toReal:ℝ):ℂ)*
        (if B u∈ginibreGramIncrementChart k l r then
          ginibreSchurGramTranslatedMoment z n χ (B u) v else 0)) ∂complexUnitaryHaar R

attribute [local irreducible] schurFlagRowConstraintDensity schurFlagHaarDetMoment
  ginibreGramBlockAmplitude ginibreGramBlockComplement ginibreRingRadialReplacementError
  ginibreRingRedistributedIntegrand ginibreSchurGramSoftRetainedMoment ginibreRingSpecialRadialFactor

set_option maxHeartbeats 7800000 in
theorem enorm_ginibreSchurHaarMarkedValue_sub_translated_le
    (d : R≃Site (k+1+n) (l+1))
    (p : SchurFlagSupportedPivots (k:=k+1) (schurFlagReindexedRingSupport d))
    (z : F→ℂ) (qRad r θ : ℝ)
    (χ : U→ℝ) (hχ : Measurable χ) (hχI : ∀ Y,χ Y∈Icc (0:ℝ) 1)
    (hCut : ∀ Y∈ginibreAngularFieldFailure θ,χ Y=0)
    (mark : (J→M)→ℂ) (hMark : Measurable mark)
    {K : ℝ≥0∞} (hK : K≠⊤)
    (hEnvelope : ∀ᵐ u : ComplexUnitary R ∂complexUnitaryHaar R,
      ‖mark (schurFlagRingBlockMass d (schurFlagUnitaryColumns u))‖ₑ≤K)
    (hInt : let W : ℝ := ((k+1+n:ℕ):ℝ)
      let μ := Measure.pi (fun _ : J ↦ ginibreScaledWishartLaw W (k+1) (k+1))
      let ν := Measure.pi (fun _ : J ↦ complexUnitaryHaar F)
      ∀ᵐ u : ComplexUnitary R ∂complexUnitaryHaar R,∀ v : T,
        Integrable (fun x : (J→M)×U ↦ ginibreRingRedistributedIntegrand z (schurFlagUpperOfSpectral z v)
          (ginibreRingCanonicalAmplitude d u) (ginibreRingCanonicalComplement d u) x.1 x.2 n)
          (μ.prod ν)) :
    ‖ginibreSchurHaarMarkedValue d p z mark-
      ginibreSchurHaarTranslatedMarkedValue d p z r χ mark‖ₑ≤
      K*(ginibreSchurHaarSoftGramError d p z qRad r ∅ χ+ginibreSchurHaarRadialContourError d p z θ) := by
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
  let F₀ (x : Ω) := ((ρ x).toReal:ℂ)*det x
  let G₀ (x : Ω) := ((ρ x).toReal:ℂ)*g x
  have hF₀ : Measurable F₀ := (Complex.measurable_ofReal.comp hρ.ennreal_toReal).mul hdet
  have hG₀ : Measurable G₀ := (Complex.measurable_ofReal.comp hρ.ennreal_toReal).mul hg
  have hMarkB : Measurable (fun u : ComplexUnitary R ↦ mark (B u)) :=
    hMark.comp ((measurable_schurFlagRingBlockMass_field d).comp hU)
  have hErr : ∀ᵐ u ∂μ,∀ v : T,‖F₀ (u,v)-G₀ (u,v)‖ₑ≤E (u,v) := by
    apply ae_of_all
    intro u v
    change ‖((ρ (u,v)).toReal:ℂ)*det (u,v)-((ρ (u,v)).toReal:ℂ)*g (u,v)‖ₑ≤_
    rw [← mul_sub,enorm_mul]
    apply mul_le_mul' _ le_rfl
    rw [← ofReal_norm,Complex.norm_real,Real.norm_of_nonneg ENNReal.toReal_nonneg]
    exact ENNReal.ofReal_toReal_le
  have hI := enorm_ginibreMarkedIteratedIntegral_sub_le μ volume (fun u ↦ mark (B u)) hMarkB hK hEnvelope
    F₀ G₀ hF₀ hG₀ (fun u v ↦ E (u,v)) hErr
  let c₀ := schurFlagReferenceVolumeFactor (W*(l+1)) (k+1)
  have hc₀ : 0≤c₀ := by unfold c₀ schurFlagReferenceVolumeFactor; positivity
  change ‖(c₀:ℂ)*(∫ u,mark (B u)*(∫ v,F₀ (u,v)) ∂μ)-
    (c₀:ℂ)*(∫ u,mark (B u)*(∫ v,G₀ (u,v)) ∂μ)‖ₑ≤_
  rw [← mul_sub,enorm_mul,← ofReal_norm (c₀:ℂ),Complex.norm_real,Real.norm_of_nonneg hc₀]
  refine (mul_le_mul' le_rfl hI).trans ?_
  rw [show ∀ a b d : ℝ≥0∞,a*(b*d)=b*(a*d) from fun _ _ _ ↦ by ac_rfl]
  apply mul_le_mul' le_rfl
  rw [← lintegral_prod E hE.aemeasurable]
  exact hBound


set_option maxHeartbeats 7300000 in
theorem enorm_ginibreHaarTranslatedMarked_sub_tube_le
    (d : R≃Site (k+1+n) (l+1))
    (p : SchurFlagSupportedPivots (k:=k+1) (schurFlagReindexedRingSupport d))
    (z : F→ℂ) (rGram r θ : ℝ) (χ : U→ℝ) (hχ : Measurable χ)
    (hRange : ∀ Y,χ Y∈Icc (0:ℝ) 1) (hCut : ∀ Y∈ginibreAngularFieldFailure θ,χ Y=0)
    (mark : (J→M)→ℂ) (hMark : Measurable mark) {K : ℝ≥0∞} (hK : K≠⊤)
    (hEnvelope : ∀ᵐ u : ComplexUnitary R ∂complexUnitaryHaar R,
      ‖mark (schurFlagRingBlockMass d (schurFlagUnitaryColumns u))‖ₑ≤K) :
    ‖ginibreSchurHaarTranslatedMarkedValue d p z rGram χ mark-
      ginibreSchurHaarTranslatedTubeMarkedValue d p z rGram r χ mark‖ₑ≤
      K*ginibreSchurHaarTranslatedTubeError d p z r θ := by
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
  have hMarkB : Measurable (fun u : ComplexUnitary R ↦ mark (B u)) :=
    hMark.comp ((measurable_schurFlagRingBlockMass_field d).comp hU)
  have hErr : ∀ᵐ u ∂γ,∀ v : T,‖F₀ (u,v)-G₀ (u,v)‖ₑ≤ρ (u,v)*D (u,v) := by
    apply ae_of_all
    intro u v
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

  have hI := enorm_ginibreMarkedIteratedIntegral_sub_le γ volume (fun u ↦ mark (B u)) hMarkB hK hEnvelope
    F₀ G₀ hF₀ hG₀ (fun u v ↦ ρ (u,v)*D (u,v)) hErr
  have hc : 0≤c := by unfold c schurFlagReferenceVolumeFactor; positivity
  change ‖(c:ℂ)*(∫ u,mark (B u)*(∫ v,F₀ (u,v)) ∂γ)-
    (c:ℂ)*(∫ u,mark (B u)*(∫ v,G₀ (u,v)) ∂γ)‖ₑ≤
    K*(ENNReal.ofReal c*(∫⁻ u,(∫⁻ v : T,ρ (u,v)*D (u,v)) ∂γ))
  rw [← mul_sub,enorm_mul,← ofReal_norm (c:ℂ),Complex.norm_real,Real.norm_of_nonneg hc,
    mul_left_comm K (ENNReal.ofReal c)]
  exact mul_le_mul' le_rfl hI

end NHBandPoisson
