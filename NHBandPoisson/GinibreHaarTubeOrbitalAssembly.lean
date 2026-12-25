module

public import NHBandPoisson.GinibreHaarTranslatedTubeTangent
public import NHBandPoisson.GinibreTranslatedSchurTubeAssembly
public import NHBandPoisson.GinibreDenseGramOrbital
public import NHBandPoisson.GinibreHaarTranslatedTangent
public import NHBandPoisson.GinibreWishartFieldMoments

/-! The bounded translated Haar divided expression has the same
orbital integral as the retained estimate in dense units. -/

@[expose] public noncomputable section

open Matrix MeasureTheory Set
open scoped ENNReal ComplexOrder Matrix.Norms.Elementwise

namespace NHBandPoisson

variable {k l n m : ℕ}
local notation "F" => Fin (k+1)
local notation "J" => Fin (l+1)
local notation "M" => Matrix F F ℂ
local notation "R" => F⊕Fin m
local notation "U" => (J→ComplexUnitary F)
local notation "T" => FlagLowerEntry (k+1)→ℂ
local notation "X" => GinibreHermitianComponent (k+1)→RingIncrements (l+1)

attribute [local irreducible] ginibreSchurMassShiftedTriangularIntegral ginibreCanonicalShiftedSchurIntegral

set_option maxHeartbeats 9800000 in
theorem ginibreHaarSchurOrbitalIntegral_of_moment
    (d : R≃Site (k+1+n) (l+1))
    (hL : 3≤l+1) (a : ℂ) (u : F→ℂ) {δ : ℝ} (hδ : 0<δ) (hδ' : δ≤1) (hBulk : ‖a‖^2≤1-δ)
    (hW : 4*(k+1:ℝ)/3+1≤((k+1+n:ℕ):ℝ))
    (rGram : ℝ) (ν : Measure (J→M)) [IsFiniteMeasure ν]
    (hMoment : Integrable (fun r : J→M ↦ (1+‖r‖)^(2*ginibreRingSpecialDimension (k+1) l)) ν)
    (χ : U→ℝ) (hχ : Measurable χ)
    (hRange : ∀ Y,χ Y∈Icc (0:ℝ) 1)
    (hν₀ : ginibreFrameTrueTangentMeasure k l (k+1+n) (‖a‖^2) univ≠0)
    (hν₁ : ginibreFrameTrueTangentMeasure k l (k+1+n) (‖a‖^2) univ≠⊤)
    {c : ℝ} (hc : 0≤c) :
    let W := k+1+n
    let z (i : F) := crossoverMicroscopicTestPoint (l+1) W a (u i)
    let q := ‖a‖^2
    let μ := ginibreFrameNormalizedTrueTangentMeasure k l W q
    let C := ginibreTangentGramIncrementChart k l rGram
    let μGram := μ.restrict C
    let ω := Measure.pi (fun _ : J ↦ complexUnitaryHaar F)
    let Δ := (ginibreTangentFourierDeterminant l q:ℂ)^(Fintype.card (F×F))
    let m₀ : ℂ := (ginibreWishartTiltMass (W:ℝ) (k+1) n).toReal
    let c₀ := ((W:ℝ)*(l+1:ℝ)/Real.pi)^(Fintype.card (FlagLowerEntry (k+1)))
    let f (x : (X×(J→M))×U) := (χ x.2:ℂ)*ginibreRingOrdinaryAngularFactor (W:ℝ) n q x.2*
      Complex.exp (ginibreCenteredMicroscopicTrace a u (W:ℝ) x.2)*
      ginibreCanonicalShiftedSchurIntegral a z (W:ℝ) x.1.1 x.1.2 x.2
    (∀ i,‖z i‖≤1) →
    (∀ Y,χ Y≠0 → ∀ i,‖ginibreRingRadialShift z Y i‖≤2) →
    (∀ Y,χ Y≠0 → ‖ginibreRingRadialReplacementPrefactor (W:ℝ) n z Y‖≤c) →
    Integrable f ((μGram.prod ν).prod ω) →
    (c₀:ℂ)*(Real.exp (-(W:ℝ)*q*(k+1:ℝ)*(l+1:ℝ)):ℂ)*
      (∫ x : X,ginibreSchurMassShiftedTriangularIntegral W q z
        (fun p : (J→M)×T ↦ ginibreSchurGramTranslatedMomentOfMeasure ν z n χ p.1 p.2)
        (ginibreNormalizeSchurMassField (anchoredConeField (ginibreFrameClosedAnchoredReadout x))) ∂μGram) =
      Δ*m₀^(l+1)*(∫ x,f x ∂(μGram.prod ν).prod ω) := by
  classical
  intro W z q μ C μGram ω Δ m₀ c₀ f hz hShift hPref hF
  have hΔ : Δ≠0 := pow_ne_zero _ (Complex.ofReal_ne_zero.mpr
    (ginibreTangentFourierDeterminant_pos (sq_nonneg ‖a‖) hδ hδ' hBulk l).ne')
  let B (x : X) := ginibreNormalizeSchurMassField (anchoredConeField (ginibreFrameClosedAnchoredReadout x))
  let g₀ (p : (J→M)×T) := ginibreSchurGramTranslatedMomentOfMeasure ν z n χ p.1 p.2
  let E : ℂ := Real.exp (-(W:ℝ)*q*(k+1:ℝ)*(l+1:ℝ))
  let T₀ (x : X) := ginibreSchurMassShiftedTriangularIntegral W q z g₀ (B x)
  have hPoint (x : X) : (c₀:ℂ)*E*T₀ x=
      Δ*m₀^(l+1)*(∫ Y,∫ rField,f ((x,rField),Y) ∂ν ∂ω) := by
    have h := ginibreTranslatedSchurAssembly_of_moment d hL x a u hW χ hχ hRange ν
      (b:=2) (c:=c) (by norm_num) hc hMoment
    dsimp only at h
    have hzEq (i : F) : a+((Real.sqrt ((W:ℝ)*(l+1:ℝ)))⁻¹:ℝ)*u i=z i := by
      unfold z crossoverMicroscopicTestPoint
      rw [mul_comm (W:ℝ)]
    have hz' : (fun i : F ↦ a+((Real.sqrt ((W:ℝ)*(l+1:ℝ)))⁻¹:ℝ)*u i)=z := funext hzEq
    rw [hz'] at h
    exact h (fun i ↦ by rw [hzEq]; exact hz i) hΔ hShift hPref
  let e : (X×(J→M))×U≃ᵐ X×(J→M)×U := MeasurableEquiv.prodAssoc
  let h : MeasurePreserving e ((μGram.prod ν).prod ω) (μGram.prod (ν.prod ω)) :=
    measurePreserving_prodAssoc μGram ν ω
  let f' (x : X×(J→M)×U) := f (e.symm x)
  have hAssoc : (∫ x,f x ∂(μGram.prod ν).prod ω)=∫ x,f' x ∂μGram.prod (ν.prod ω) := by
    simpa only [f',MeasurableEquiv.symm_apply_apply] using h.integral_comp e.measurableEmbedding f'
  have hF' : Integrable f' (μGram.prod (ν.prod ω)) := by
    apply (h.integrable_comp_emb e.measurableEmbedding).mp
    simpa only [f',Function.comp_def,MeasurableEquiv.symm_apply_apply] using hF
  let _ : IsProbabilityMeasure μ := isProbabilityMeasure_ginibreFrameNormalizedTrueTangentMeasure hν₀ hν₁
  let _ : IsFiniteMeasure μGram := by unfold μGram; infer_instance
  have hProd : (∫ x,f x ∂(μGram.prod ν).prod ω)=∫ x : X,(∫ Y,∫ rField,f ((x,rField),Y) ∂ν ∂ω) ∂μGram := by
    rw [hAssoc,integral_prod f' hF']
    apply integral_congr_ae
    filter_upwards [hF'.prod_right_ae] with x hx
    exact integral_prod_symm (fun p ↦ f' (x,p)) hx
  change (c₀:ℂ)*E*(∫ x,T₀ x ∂μGram)=_
  rw [hProd,← integral_const_mul]
  simp_rw [hPoint,integral_const_mul]

set_option maxHeartbeats 9800000 in
theorem ginibreHaarTranslatedTubeDividedValue_eq_orbital
    (d : R≃Site (k+1+n) (l+1))
    (p : SchurFlagSupportedPivots (k:=k+1) (schurFlagReindexedRingSupport d))
    (hL : 3≤l+1) (a : ℂ) (u : F→ℂ) {δ : ℝ} (hδ : 0<δ) (hδ' : δ≤1) (hBulk : ‖a‖^2≤1-δ)
    (hW : 4*(k+1:ℝ)/3+1≤((k+1+n:ℕ):ℝ))
    (rGram r : ℝ) (hr : 0<r) (χ : U→ℝ) (hχ : Measurable χ)
    (hRange : ∀ Y,χ Y∈Icc (0:ℝ) 1)
    (hν₀ : ginibreFrameTrueTangentMeasure k l (k+1+n) (‖a‖^2) univ≠0)
    (hν₁ : ginibreFrameTrueTangentMeasure k l (k+1+n) (‖a‖^2) univ≠⊤)
    {c : ℝ} (hc : 0≤c) :
    let W := k+1+n
    let N := W*(l+1)
    let z (i : F) := crossoverMicroscopicTestPoint (l+1) W a (u i)
    let q := ‖a‖^2
    let μ := ginibreFrameNormalizedTrueTangentMeasure k l W q
    let C := ginibreTangentGramIncrementChart k l rGram
    let μGram := μ.restrict C
    let ν := ginibreTranslatedWishartTubeMeasure k l n r
    let ω := Measure.pi (fun _ : J ↦ complexUnitaryHaar F)
    let K := (complexWishartDensityConstant (k+1) n)^(l+1)*
      (complexWishartDensityConstant (k+1) (N-(k+1)))⁻¹
    let P := ginibrePositiveFramePartition (k:=k+1) (n:=l) W q
    let Δ := (ginibreTangentFourierDeterminant l q:ℂ)^(Fintype.card (F×F))
    let m₀ : ℂ := (ginibreWishartTiltMass (W:ℝ) (k+1) n).toReal
    let b := schurFlagReferenceVolumeFactor N (k+1)*((W:ℝ)/Real.pi)^((k+1)*N)*K.toReal*P.toReal
    let c₀ := ((W:ℝ)*(l+1:ℝ)/Real.pi)^(Fintype.card (FlagLowerEntry (k+1)))
    let f (x : (X×(J→M))×U) := (χ x.2:ℂ)*ginibreRingOrdinaryAngularFactor (W:ℝ) n q x.2*
      Complex.exp (ginibreCenteredMicroscopicTrace a u (W:ℝ) x.2)*
      ginibreCanonicalShiftedSchurIntegral a z (W:ℝ) x.1.1 x.1.2 x.2
    (∀ i,‖z i‖≤1) →
    (∀ Y,χ Y≠0 → ∀ i,‖ginibreRingRadialShift z Y i‖≤2) →
    (∀ Y,χ Y≠0 → ‖ginibreRingRadialReplacementPrefactor (W:ℝ) n z Y‖≤c) →
    Integrable f ((μGram.prod ν).prod ω) →
    (c₀:ℂ)*ginibreSchurHaarTranslatedTubeDividedValue d p z rGram r χ =
      (b:ℂ)*Δ*m₀^(l+1)*(∫ x,f x ∂(μGram.prod ν).prod ω) := by
  classical
  intro W N z q μ C μGram ν ω K P Δ m₀ b c₀ f hz hShift hPref hF
  let B (x : X) := ginibreNormalizeSchurMassField (anchoredConeField (ginibreFrameClosedAnchoredReadout x))
  let C₀ := ginibreGramIncrementChart k l rGram
  let g₀ (p : (J→M)×T) := ginibreSchurGramTranslatedMomentOfMeasure ν z n χ p.1 p.2
  let g (p : (J→M)×T) := if p.1∈C₀ then g₀ p else 0
  let E : ℂ := Real.exp (-(W:ℝ)*q*(k+1:ℝ)*(l+1:ℝ))
  let T₀ (x : X) := ginibreSchurMassShiftedTriangularIntegral W q z g₀ (B x)
  let T₁ (x : X) := ginibreSchurMassShiftedTriangularIntegral W q z g (B x)
  have hC : MeasurableSet C := measurableSet_ginibreTangentGramIncrementChart k l rGram
  have hInd (x : X) : T₁ x=C.indicator T₀ x := by
    by_cases hx : x∈C
    · rw [indicator_of_mem hx]
      unfold T₁ T₀ ginibreSchurMassShiftedTriangularIntegral
      simp_rw [g,ite_eq_left (show B x∈C₀ from hx)]
    · rw [indicator_of_notMem hx]
      unfold T₁ ginibreSchurMassShiftedTriangularIntegral
      simp only [g,ite_eq_right (show B x∉C₀ from hx),smul_zero,integral_zero]
  have hTan := ginibreSchurHaarTranslatedTubeDividedValue_eq_tangent d p hL (sq_nonneg ‖a‖) hδ hδ'
    hBulk z rGram r χ hχ hν₀ hν₁
  dsimp only at hTan
  have hT : ginibreSchurHaarTranslatedTubeDividedValue d p z rGram r χ =
      (b:ℂ)*E*(∫ x,T₁ x ∂μ) := by
    rw [hTan]
    let c₁ := schurFlagReferenceVolumeFactor N (k+1)*((W:ℝ)/Real.pi)^((k+1)*N)*K.toReal
    let e₁ := Real.exp (-(W:ℝ)*q*(k+1:ℝ)*(l+1:ℝ))
    change ((c₁*e₁*P.toReal:ℝ):ℂ)*(∫ x,T₁ x ∂μ)=(b:ℂ)*(e₁:ℂ)*(∫ x,T₁ x ∂μ)
    rw [mul_right_comm c₁ e₁ P.toReal,Complex.ofReal_mul]
  have hT' : (∫ x,T₁ x ∂μ)=∫ x,T₀ x ∂μGram := by
    simp_rw [hInd]
    exact integral_indicator hC
  let p₀ := 2*ginibreRingSpecialDimension (k+1) l
  have hMeas : Measurable (fun y : J→M ↦ (1+‖y‖)^p₀) := by
    change Measurable (fun y : J→F→F→ℂ ↦ (1+‖y‖)^p₀)
    exact ((continuous_const.add continuous_norm).pow p₀).measurable
  have hMoment : Integrable (fun y : J→M ↦ (1+‖y‖)^p₀) ν := by
    refine (integrable_const ((1+(1+r))^p₀)).mono' hMeas.aestronglyMeasurable ?_
    filter_upwards [ae_norm_ginibreTranslatedWishartTubeMeasure_le k l n hr.le] with y hy
    rw [Real.norm_of_nonneg (by positivity)]
    exact pow_le_pow_left₀ (by positivity) (add_le_add_right hy 1) p₀
  have h := ginibreHaarSchurOrbitalIntegral_of_moment d hL a u hδ hδ' hBulk hW rGram ν hMoment
    χ hχ hRange hν₀ hν₁ hc hz hShift hPref hF
  rw [hT,hT']
  change (c₀:ℂ)*((b:ℂ)*E*(∫ x,T₀ x ∂μGram))=_
  rw [show (c₀:ℂ)*((b:ℂ)*E*(∫ x,T₀ x ∂μGram))=
    (b:ℂ)*((c₀:ℂ)*E*(∫ x,T₀ x ∂μGram)) by ring]
  rw [show (c₀:ℂ)*E*(∫ x,T₀ x ∂μGram)=Δ*m₀^(l+1)*(∫ x,f x ∂(μGram.prod ν).prod ω) from h]
  ring

set_option maxHeartbeats 9800000 in
theorem ginibreHaarTranslatedDividedValue_eq_orbital
    (d : R≃Site (k+1+n) (l+1))
    (p : SchurFlagSupportedPivots (k:=k+1) (schurFlagReindexedRingSupport d))
    (hL : 3≤l+1) (a : ℂ) (u : F→ℂ) {δ : ℝ} (hδ : 0<δ) (hδ' : δ≤1) (hBulk : ‖a‖^2≤1-δ)
    (hW : 4*(k+1:ℝ)/3+1≤((k+1+n:ℕ):ℝ))
    (rGram : ℝ) (χ : U→ℝ) (hχ : Measurable χ)
    (hRange : ∀ Y,χ Y∈Icc (0:ℝ) 1)
    (hν₀ : ginibreFrameTrueTangentMeasure k l (k+1+n) (‖a‖^2) univ≠0)
    (hν₁ : ginibreFrameTrueTangentMeasure k l (k+1+n) (‖a‖^2) univ≠⊤)
    {c : ℝ} (hc : 0≤c) :
    let W := k+1+n
    let N := W*(l+1)
    let z (i : F) := crossoverMicroscopicTestPoint (l+1) W a (u i)
    let q := ‖a‖^2
    let μ := ginibreFrameNormalizedTrueTangentMeasure k l W q
    let C := ginibreTangentGramIncrementChart k l rGram
    let μGram := μ.restrict C
    let ν := Measure.pi (fun _ : J ↦ ginibreScaledWishartLaw (W:ℝ) W (k+1))
    let ω := Measure.pi (fun _ : J ↦ complexUnitaryHaar F)
    let K := (complexWishartDensityConstant (k+1) n)^(l+1)*
      (complexWishartDensityConstant (k+1) (N-(k+1)))⁻¹
    let P := ginibrePositiveFramePartition (k:=k+1) (n:=l) W q
    let Δ := (ginibreTangentFourierDeterminant l q:ℂ)^(Fintype.card (F×F))
    let m₀ : ℂ := (ginibreWishartTiltMass (W:ℝ) (k+1) n).toReal
    let b := schurFlagReferenceVolumeFactor N (k+1)*((W:ℝ)/Real.pi)^((k+1)*N)*K.toReal*P.toReal
    let c₀ := ((W:ℝ)*(l+1:ℝ)/Real.pi)^(Fintype.card (FlagLowerEntry (k+1)))
    let f (x : (X×(J→M))×U) := (χ x.2:ℂ)*ginibreRingOrdinaryAngularFactor (W:ℝ) n q x.2*
      Complex.exp (ginibreCenteredMicroscopicTrace a u (W:ℝ) x.2)*
      ginibreCanonicalShiftedSchurIntegral a z (W:ℝ) x.1.1 x.1.2 x.2
    (∀ i,‖z i‖≤1) →
    (∀ Y,χ Y≠0 → ∀ i,‖ginibreRingRadialShift z Y i‖≤2) →
    (∀ Y,χ Y≠0 → ‖ginibreRingRadialReplacementPrefactor (W:ℝ) n z Y‖≤c) →
    Integrable f ((μGram.prod ν).prod ω) →
    (c₀:ℂ)*ginibreSchurHaarTranslatedDividedValue d p z rGram χ =
      (b:ℂ)*Δ*m₀^(l+1)*(∫ x,f x ∂(μGram.prod ν).prod ω) := by
  classical
  intro W N z q μ C μGram ν ω K P Δ m₀ b c₀ f hz hShift hPref hF
  let B (x : X) := ginibreNormalizeSchurMassField (anchoredConeField (ginibreFrameClosedAnchoredReadout x))
  let C₀ := ginibreGramIncrementChart k l rGram
  let g₀ (p : (J→M)×T) := ginibreSchurGramTranslatedMomentOfMeasure ν z n χ p.1 p.2
  let g (p : (J→M)×T) := if p.1∈C₀ then g₀ p else 0
  let E : ℂ := Real.exp (-(W:ℝ)*q*(k+1:ℝ)*(l+1:ℝ))
  let T₀ (x : X) := ginibreSchurMassShiftedTriangularIntegral W q z g₀ (B x)
  let T₁ (x : X) := ginibreSchurMassShiftedTriangularIntegral W q z g (B x)
  have hC : MeasurableSet C := measurableSet_ginibreTangentGramIncrementChart k l rGram
  have hInd (x : X) : T₁ x=C.indicator T₀ x := by
    by_cases hx : x∈C
    · rw [indicator_of_mem hx]
      unfold T₁ T₀ ginibreSchurMassShiftedTriangularIntegral
      simp_rw [g,ite_eq_left (show B x∈C₀ from hx)]
    · rw [indicator_of_notMem hx]
      unfold T₁ ginibreSchurMassShiftedTriangularIntegral
      simp only [g,ite_eq_right (show B x∉C₀ from hx),smul_zero,integral_zero]
  have hTan := ginibreSchurHaarTranslatedDividedValue_eq_tangent d p hL (sq_nonneg ‖a‖) hδ hδ'
    hBulk z rGram χ hχ hν₀ hν₁
  dsimp only at hTan
  have hT : ginibreSchurHaarTranslatedDividedValue d p z rGram χ =
      (b:ℂ)*E*(∫ x,T₁ x ∂μ) := by
    rw [hTan]
    let c₁ := schurFlagReferenceVolumeFactor N (k+1)*((W:ℝ)/Real.pi)^((k+1)*N)*K.toReal
    let e₁ := Real.exp (-(W:ℝ)*q*(k+1:ℝ)*(l+1:ℝ))
    change ((c₁*e₁*P.toReal:ℝ):ℂ)*(∫ x,T₁ x ∂μ)=(b:ℂ)*(e₁:ℂ)*(∫ x,T₁ x ∂μ)
    rw [mul_right_comm c₁ e₁ P.toReal,Complex.ofReal_mul]
  have hT' : (∫ x,T₁ x ∂μ)=∫ x,T₀ x ∂μGram := by
    simp_rw [hInd]
    exact integral_indicator hC
  let : IsProbabilityMeasure (ginibreScaledWishartLaw (W:ℝ) W (k+1)) :=
    isProbabilityMeasure_ginibreScaledWishartLaw_self _ _
  let : IsProbabilityMeasure ν := inferInstanceAs (IsProbabilityMeasure (Measure.pi _))
  have hMoment : Integrable (fun y : J→M ↦ (1+‖y‖)^(2*ginibreRingSpecialDimension (k+1) l)) ν :=
    integrable_ginibreWishartField_one_add_norm_pow W (Nat.succ_pos k)
      (Nat.le_add_right _ _) _
  have h := ginibreHaarSchurOrbitalIntegral_of_moment d hL a u hδ hδ' hBulk hW rGram ν hMoment
    χ hχ hRange hν₀ hν₁ hc hz hShift hPref hF
  rw [hT,hT']
  change (c₀:ℂ)*((b:ℂ)*E*(∫ x,T₀ x ∂μGram))=_
  rw [show (c₀:ℂ)*((b:ℂ)*E*(∫ x,T₀ x ∂μGram))=
    (b:ℂ)*((c₀:ℂ)*E*(∫ x,T₀ x ∂μGram)) by ring]
  rw [show (c₀:ℂ)*E*(∫ x,T₀ x ∂μGram)=Δ*m₀^(l+1)*(∫ x,f x ∂(μGram.prod ν).prod ω) from h]
  ring

end NHBandPoisson
