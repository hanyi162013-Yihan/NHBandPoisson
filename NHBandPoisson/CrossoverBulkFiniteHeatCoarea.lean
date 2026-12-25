module

public import NHBandPoisson.CrossoverBulkPhysicalAngularSupport
public import NHBandPoisson.GinibreHaarTubeOrbitalAssembly

/-! The full translated Schur formula in heat coordinates, with the
physical microscopic source and the original positive Gram cutoff. -/

@[expose] public noncomputable section

open Filter Matrix MeasureTheory Set
open scoped ENNReal ComplexOrder Matrix.Norms.Elementwise

namespace NHBandPoisson

variable {k l p m : ℕ}
local notation "F" => Fin (k+1)
local notation "J" => Fin (l+1)
local notation "M" => Matrix F F ℂ
local notation "G" => ComplexUnitary F
local notation "Y" => J→G
local notation "V" => J×(F×F)→ℝ
local notation "X" => GinibreHermitianComponent (k+1)→RingIncrements (l+1)

def crossoverBulkPhysicalHeatSchurMark (Z : Y→V) (a : ℂ) (u : F→ℂ) (W : ℕ)
    (x : (X×(J→M))×(G×Y)) : ℂ :=
  let q := ‖a‖^2
  let y := ginibreClosedHeightReadout x.2.1 (@ginibreProductExponential (k+1) J _ (Z x.2.2))
  let z (i : F) := crossoverMicroscopicTestPoint (l+1) W a (u i)
  compactPhaseCharacter 1
    (ginibreCyclicOrdinaryAngularAction (finRotate (l+1)).symm (W:ℝ) q
      (ginibreCyclicCoordinateMatrix (Z x.2.2))).im *
    (Complex.exp (ginibreCenteredMicroscopicTrace a u (W:ℝ) y) *
     ginibreCanonicalShiftedSchurIntegral a z (W:ℝ) x.1.1 x.1.2 y)

set_option maxHeartbeats 6400000 in
theorem ginibreHaarTranslatedDividedValue_eq_fullWishartHeat
    (e : (F⊕Fin m)≃Site (k+1+p) (l+1))
    (i₀ : SchurFlagSupportedPivots (k:=k+1) (schurFlagReindexedRingSupport e))
    (hL : 3≤l+1) (a : ℂ) (u : F→ℂ) {δ : ℝ} (hδ : 0<δ) (hδ₁ : δ≤1) (hBulk : ‖a‖^2≤1-δ)
    (hW : 4*(k+1:ℝ)/3+1≤((k+1+p:ℕ):ℝ)) (r : ℝ)
    (A : Set Y) (hA : MeasurableSet A) (Z : Y→V) (hZ : Measurable Z)
    (ν : Measure Y) [SFinite ν] (D : Y→ℝ≥0∞) (hD : Measurable D) (hOff : ∀ y∉A,D y=0)
    (h₀ : ginibreFrameTrueTangentMeasure k l (k+1+p) (‖a‖^2) univ≠0)
    (h₁ : ginibreFrameTrueTangentMeasure k l (k+1+p) (‖a‖^2) univ≠⊤)
    {c : ℝ≥0∞} (hc₀ : c≠0) (hc₁ : c≠⊤) {C : ℝ} (hC : 0≤C) :
    let W := (k+1)+p
    let N := W*(l+1)
    let q := ‖a‖^2
    let z (i : F) := crossoverMicroscopicTestPoint (l+1) W a (u i)
    let χ := crossoverBulkAngularHeightCutoff A
    let α := (ginibreFrameNormalizedTrueTangentMeasure k l W q).restrict (ginibreTangentGramIncrementChart k l r)
    let μ := Measure.pi (fun _ : J ↦ ginibreScaledWishartLaw (W:ℝ) W (k+1))
    let H := complexUnitaryHaar F
    let T : Y→Y := (@ginibreProductExponential (k+1) J _) ∘ Z
    let P (y : Y) := compactPhaseCharacter 1 (ginibreCyclicOrdinaryAngularAction (finRotate (l+1)).symm
      (W:ℝ) q (ginibreCyclicCoordinateMatrix (Z y))).im
    (∀ y∈A,ginibreOrderedFinProduct y=1 → ∀ v,
      let B := ginibreRingOrdinaryAngularFactor (W:ℝ) p q (ginibreClosedHeightReadout v y)
      D y=ENNReal.ofReal ‖B‖ ∧ B≠0) →
    (ginibreClosedHaarIncrementMeasure (k+1) l).withDensity D=c • ν.map T →
    (∀ᵐ y ∂ν,∀ v,ginibreRingOrdinaryAngularPhase (W:ℝ) p q (ginibreClosedHeightReadout v (T y))=P y) →
    (∀ i,‖z i‖≤1) →
    (∀ y,χ y≠0 → ∀ i,‖ginibreRingRadialShift z y i‖≤2) →
    (∀ y,χ y≠0 → ‖ginibreRingRadialReplacementPrefactor (W:ℝ) p z y‖≤C) →
    Integrable (crossoverBulkPhysicalHeatSchurMark Z a u W) ((α.prod μ).prod (H.prod ν)) →
    ginibreSchurHaarTranslatedDividedValue e i₀ z r χ =
      ((crossoverBulkUnnormalizedOrbitalPrefactor k l p q*
        (ginibreFrameTrueTangentMeasure k l W q univ).toReal*c.toReal:ℝ):ℂ) *
      (∫ x,crossoverBulkPhysicalHeatSchurMark Z a u W x ∂(α.prod μ).prod (H.prod ν)) := by
  intro W N q z χ α μ H T P hOn hMap hPhase hz hShift hPref hInt
  let : IsProbabilityMeasure (ginibreFrameNormalizedTrueTangentMeasure k l W q) :=
    isProbabilityMeasure_ginibreFrameNormalizedTrueTangentMeasure h₀ h₁
  let : IsFiniteMeasure α := by unfold α; infer_instance
  let : IsProbabilityMeasure (ginibreScaledWishartLaw (W:ℝ) W (k+1)) :=
    isProbabilityMeasure_ginibreScaledWishartLaw_self _ _
  let : IsProbabilityMeasure μ := inferInstanceAs (IsProbabilityMeasure (Measure.pi _))
  let f (x : (X×(J→M))×Y) := Complex.exp (ginibreCenteredMicroscopicTrace a u (W:ℝ) x.2)*
    ginibreCanonicalShiftedSchurIntegral a z (W:ℝ) x.1.1 x.1.2 x.2
  have hf₁ : Measurable (fun x : (X×(J→M))×Y ↦ Complex.exp
      (ginibreCenteredMicroscopicTrace a u (W:ℝ) x.2)) :=
    Complex.continuous_exp.measurable.comp ((measurable_ginibreCenteredMicroscopicTrace a u _).comp measurable_snd)
  let read (x : (X×(J→M))×Y) : X×((J→M)×Y) := (x.1.1,(x.1.2,x.2))
  have hRead : Measurable read :=
    (measurable_fst.comp measurable_fst).prodMk ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
  have hf₂ : Measurable ((ginibreCanonicalShiftedSchurIntegral a z (W:ℝ)
      |> fun f₀ ↦ fun x : X×((J→M)×Y) ↦ f₀ x.1 x.2.1 x.2.2) ∘ read) :=
    (measurable_ginibreCanonicalShiftedSchurIntegral a z (W:ℝ)).comp hRead
  have hf : Measurable f := hf₁.mul hf₂
  have hT : Measurable T := continuous_ginibreProductExponential.measurable.comp hZ
  have hHeat := crossoverBulkPhysicalSignedHeight_prod (W:ℝ) q (α.prod μ) ν hT hD hOff hOn
    hc₀ hc₁ hMap P hPhase f hf
  let ω := Measure.pi (fun _ : J ↦ H)
  let g (x : (X×(J→M))×Y) := (χ x.2:ℂ)*ginibreRingOrdinaryAngularFactor (W:ℝ) p q x.2*
    Complex.exp (ginibreCenteredMicroscopicTrace a u (W:ℝ) x.2)*
    ginibreCanonicalShiftedSchurIntegral a z (W:ℝ) x.1.1 x.1.2 x.2
  have hg (x : (X×(J→M))×Y) :
      g x=(χ x.2:ℂ)*ginibreRingOrdinaryAngularFactor (W:ℝ) p q x.2*f x := by unfold g f; ring
  have hgInt : Integrable g ((α.prod μ).prod ω) := (hHeat.1.mpr hInt).congr (.of_forall (fun x ↦ (hg x).symm))
  have hSchur := ginibreHaarTranslatedDividedValue_eq_orbital e i₀ hL a u hδ hδ₁ hBulk hW r χ
    (measurable_crossoverBulkAngularHeightCutoff hA) (crossoverBulkAngularHeightCutoff_mem_Icc A)
    h₀ h₁ hC hz hShift hPref hgInt
  let C₀ := ((W:ℝ)*(l+1:ℝ)/Real.pi)^Fintype.card (FlagLowerEntry (k+1))
  let K := (complexWishartDensityConstant (k+1) p)^(l+1)*
    (complexWishartDensityConstant (k+1) (N-(k+1)))⁻¹
  let P₀ := ginibrePositiveFramePartition (k:=k+1) (n:=l) W q
  let Δ := ginibreTangentFourierDeterminant l q
  let m₀ := (ginibreWishartTiltMass (W:ℝ) (k+1) p).toReal
  let b := schurFlagReferenceVolumeFactor N (k+1)*((W:ℝ)/Real.pi)^((k+1)*N)*K.toReal*P₀.toReal
  have hCoeff : (C₀:ℂ)*ginibreSchurHaarTranslatedDividedValue e i₀ z r χ =
      (b:ℂ)*(Δ:ℂ)^(Fintype.card (F×F))*(m₀:ℂ)^(l+1)*(∫ x,g x ∂(α.prod μ).prod ω) := hSchur
  have hIntEq : (∫ x,g x ∂(α.prod μ).prod ω) =
      c.toReal • (∫ x,crossoverBulkPhysicalHeatSchurMark Z a u W x ∂(α.prod μ).prod (H.prod ν)) :=
    (integral_congr_ae (.of_forall hg)).trans hHeat.2
  rw [hIntEq,Complex.real_smul] at hCoeff
  have hC₀ : 0<C₀ := by unfold C₀ W; positivity
  apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hC₀.ne')
  rw [hCoeff]
  have hPartition : P₀=ginibreFrameTangentFreePartition (k+1) l q W*
      ginibreFrameTrueTangentMeasure k l W q univ := by
    unfold ginibreFrameTrueTangentMeasure
    rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
    exact ginibrePositiveFramePartition_eq_tangentPartition_mul_closedLikelihood
      W (sq_nonneg _) hδ hδ₁ hBulk (by unfold W; positivity)
  let h := (ginibreFrameTrueTangentMeasure k l W q univ).toReal
  let F₀ := crossoverBulkUnnormalizedOrbitalPrefactor k l p q
  have hCal : b*Δ^Fintype.card (F×F)*m₀^(l+1)=C₀*(F₀*h) := by
    unfold b F₀ crossoverBulkUnnormalizedOrbitalPrefactor
    have hN : (N:ℝ)=(W:ℝ)*(l+1:ℝ) := by unfold N; push_cast; rfl
    dsimp only
    have hPR : P₀.toReal=(ginibreFrameTangentFreePartition (k+1) l q W).toReal*h := by
      rw [hPartition,ENNReal.toReal_mul]
    rw [hPR]
    simp only [Fintype.card_prod,Fintype.card_fin]
    change _=C₀*(schurFlagReferenceVolumeFactor N (k+1)*((W:ℝ)/Real.pi)^((k+1)*N)*K.toReal*
      m₀^(l+1)*((ginibreFrameTangentFreePartition (k+1) l q W).toReal*Δ^((k+1)*(k+1)))*
      (((N:ℝ)/Real.pi)^Fintype.card (FlagLowerEntry (k+1)))⁻¹*h)
    rw [hN]
    change _=C₀*(_*C₀⁻¹*h)
    field_simp [hC₀.ne']
    <;> ring
  rw [← Complex.ofReal_pow,← Complex.ofReal_mul,← Complex.ofReal_pow,← Complex.ofReal_mul,hCal]
  change ((C₀*(F₀*h):ℝ):ℂ)*_=(C₀:ℂ)*(((F₀*h*c.toReal:ℝ):ℂ)*_)
  simp only [Complex.ofReal_mul]
  ring

end NHBandPoisson
