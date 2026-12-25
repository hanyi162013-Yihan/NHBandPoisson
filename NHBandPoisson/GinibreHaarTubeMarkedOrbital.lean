module

public import NHBandPoisson.GinibreHaarTranslatedTubeTangent
public import NHBandPoisson.GinibreHaarGramMarkTransport
public import NHBandPoisson.GinibreTranslatedSchurTubeAssembly
public import NHBandPoisson.GinibreDenseGramOrbital

/-! A Gram mark stays with the positive frame after both radial
translation and the exact passage to the retained orbital integral. -/

@[expose] public noncomputable section

open Matrix MeasureTheory Set
open scoped ENNReal NNReal ComplexOrder Matrix.Norms.Elementwise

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

def ginibreSchurHaarTranslatedTubeMarkedValue
    (d : R≃Site (k+1+n) (l+1))
    (p : SchurFlagSupportedPivots (k:=k+1) (schurFlagReindexedRingSupport d))
    (z : F→ℂ) (rGram r : ℝ) (χ : U→ℝ) (mark : (J→M)→ℂ) : ℂ := by
  classical
  let W := k+1+n
  let B (u : ComplexUnitary R) := schurFlagRingBlockMass d (schurFlagUnitaryColumns u)
  let μ := ginibreTranslatedWishartTubeMeasure k l n r
  exact (schurFlagReferenceVolumeFactor (W*(l+1)) (k+1):ℂ)*
    ∫ u : ComplexUnitary R,mark (B u)*(∫ v : T,
      ((schurFlagRowConstraintDensity (schurFlagReindexedRingSupport d) p ((6*(W:ℝ≥0))⁻¹)
        (schurFlagUnitaryColumns u) (schurFlagUpperOfSpectral z v)).toReal:ℂ)*
        (if B u∈ginibreGramIncrementChart k l rGram then
          ginibreSchurGramTranslatedMomentOfMeasure μ z n χ (B u) v else 0)) ∂complexUnitaryHaar R

set_option maxHeartbeats 12000000 in
theorem ginibreHaarTranslatedTubeMarkedValue_eq_orbital
    (d : R≃Site (k+1+n) (l+1))
    (p : SchurFlagSupportedPivots (k:=k+1) (schurFlagReindexedRingSupport d))
    (hL : 3≤l+1) (a : ℂ) (u : F→ℂ) {δ : ℝ} (hδ : 0<δ) (hδ' : δ≤1) (hBulk : ‖a‖^2≤1-δ)
    (hW : 4*(k+1:ℝ)/3+1≤((k+1+n:ℕ):ℝ))
    (rGram r : ℝ) (hr : 0<r) (χ : U→ℝ) (hχ : Measurable χ)
    (hRange : ∀ Y,χ Y∈Icc (0:ℝ) 1)
    (hν₀ : ginibreFrameTrueTangentMeasure k l (k+1+n) (‖a‖^2) univ≠0)
    (hν₁ : ginibreFrameTrueTangentMeasure k l (k+1+n) (‖a‖^2) univ≠⊤)
    (mark : (J→M)→ℂ) (hMark : Measurable mark) {c : ℝ} (hc : 0≤c) :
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
    let B (x : X) := ginibreNormalizeSchurMassField (anchoredConeField (ginibreFrameClosedAnchoredReadout x))
    let f (x : (X×(J→M))×U) := mark (B x.1.1)*((χ x.2:ℂ)*ginibreRingOrdinaryAngularFactor (W:ℝ) n q x.2*
      Complex.exp (ginibreCenteredMicroscopicTrace a u (W:ℝ) x.2)*
      ginibreCanonicalShiftedSchurIntegral a z (W:ℝ) x.1.1 x.1.2 x.2)
    (∀ i,‖z i‖≤1) →
    (∀ Y,χ Y≠0 → ∀ i,‖ginibreRingRadialShift z Y i‖≤2) →
    (∀ Y,χ Y≠0 → ‖ginibreRingRadialReplacementPrefactor (W:ℝ) n z Y‖≤c) →
    Integrable f ((μGram.prod ν).prod ω) →
    (c₀:ℂ)*ginibreSchurHaarTranslatedTubeMarkedValue d p z rGram r χ mark =
      (b:ℂ)*Δ*m₀^(l+1)*(∫ x,f x ∂(μGram.prod ν).prod ω) := by
  classical
  intro W N z q μ C μGram ν ω K P Δ m₀ b c₀ B f hz hShift hPref hF
  have hΔ : Δ≠0 := pow_ne_zero _ (Complex.ofReal_ne_zero.mpr
    (ginibreTangentFourierDeterminant_pos (sq_nonneg ‖a‖) hδ hδ' hBulk l).ne')
  let C₀ := ginibreGramIncrementChart k l rGram
  let g₀ (p : (J→M)×T) := ginibreSchurGramTranslatedMomentOfMeasure ν z n χ p.1 p.2
  let g (p : (J→M)×T) := if p.1∈C₀ then g₀ p else 0
  let E : ℂ := Real.exp (-(W:ℝ)*q*(k+1:ℝ)*(l+1:ℝ))
  let T₀ (x : X) := mark (B x)*ginibreSchurMassShiftedTriangularIntegral W q z g₀ (B x)
  let T₁ (x : X) := mark (B x)*ginibreSchurMassShiftedTriangularIntegral W q z g (B x)
  have hC : MeasurableSet C := measurableSet_ginibreTangentGramIncrementChart k l rGram
  have hInd (x : X) : T₁ x=C.indicator T₀ x := by
    by_cases hx : x∈C
    · rw [indicator_of_mem hx]
      unfold T₁ T₀ ginibreSchurMassShiftedTriangularIntegral
      simp_rw [g,ite_eq_left (show B x∈C₀ from hx)]
    · rw [indicator_of_notMem hx]
      unfold T₁ ginibreSchurMassShiftedTriangularIntegral
      simp only [g,ite_eq_right (show B x∉C₀ from hx),smul_zero,integral_zero,mul_zero]
  have hg : Measurable g := Measurable.ite
    (measurable_fst (measurableSet_ginibreGramIncrementChart rGram))
    (measurable_ginibreSchurGramTranslatedMomentOfMeasure ν z n χ hχ) measurable_const
  have hTan := integral_ginibreHaarGramWithMark_eq_normalizedTangent d p hL (sq_nonneg ‖a‖)
    hδ hδ' hBulk z g hg mark hMark hν₀ hν₁
  dsimp only at hTan
  have hT : ginibreSchurHaarTranslatedTubeMarkedValue d p z rGram r χ mark =
      (b:ℂ)*E*(∫ x,T₁ x ∂μ) := by
    let A (u : ComplexUnitary R) := schurFlagRingBlockMass d (schurFlagUnitaryColumns u)
    change (schurFlagReferenceVolumeFactor N (k+1):ℂ)*
      (∫ (u : ComplexUnitary R),mark (A u)*(∫ (v : T),
        ((schurFlagRowConstraintDensity (schurFlagReindexedRingSupport d) p ((6*(W:ℝ≥0))⁻¹)
          (schurFlagUnitaryColumns u) (schurFlagUpperOfSpectral z v)).toReal:ℂ)*
        g (A u,v)) ∂complexUnitaryHaar R)=_
    rw [hTan]
    simp only [W,N,b,E,Complex.ofReal_mul]
    ring
  have hT' : (∫ x,T₁ x ∂μ)=∫ x,T₀ x ∂μGram := by
    simp_rw [hInd]
    exact integral_indicator hC
  have hPoint (x : X) : (c₀:ℂ)*E*T₀ x=
      Δ*m₀^(l+1)*(∫ Y,∫ rField,f ((x,rField),Y) ∂ν ∂ω) := by
    have hR := ae_norm_ginibreTranslatedWishartTubeMeasure_le k l n hr.le
    have h := ginibreTranslatedSchurTubeAssembly d hL x a u hW χ hχ hRange ν
      (r:=1+r) (b:=2) (c:=c) (by positivity) (by norm_num) hc hR
    dsimp only at h
    have hzEq (i : F) : a+((Real.sqrt ((W:ℝ)*(l+1:ℝ)))⁻¹:ℝ)*u i=z i := by
      unfold z crossoverMicroscopicTestPoint
      rw [mul_comm (W:ℝ)]
    have hz' : (fun i : F ↦ a+((Real.sqrt ((W:ℝ)*(l+1:ℝ)))⁻¹:ℝ)*u i)=z := funext hzEq
    rw [hz'] at h
    have HH := h (fun i ↦ by rw [hzEq]; exact hz i) hΔ hShift hPref
    have hPull : (∫ Y,∫ rField,f ((x,rField),Y) ∂ν ∂ω)=
        mark (B x)*(∫ Y,∫ rField,(χ Y:ℂ)*ginibreRingOrdinaryAngularFactor (W:ℝ) n q Y*
          Complex.exp (ginibreCenteredMicroscopicTrace a u (W:ℝ) Y)*
          ginibreCanonicalShiftedSchurIntegral a z (W:ℝ) x rField Y ∂ν ∂ω) := by
      simp only [f,integral_const_mul]
    rw [hPull]
    have HH' : (c₀:ℂ)*E*ginibreSchurMassShiftedTriangularIntegral W q z g₀ (B x)=_ := HH
    unfold T₀
    linear_combination mark (B x)*HH'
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
  rw [hT,hT',hProd]
  calc
    _ = (b:ℂ)*(∫ x,(c₀:ℂ)*E*T₀ x ∂μGram) := by rw [integral_const_mul]; ring
    _ = _ := by simp_rw [hPoint,integral_const_mul]; ring

end NHBandPoisson
