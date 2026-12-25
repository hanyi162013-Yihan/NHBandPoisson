module

public import NHBandPoisson.CrossoverBulkFullSignedHaarCoarea
public import NHBandPoisson.GinibreTangentPhysicalSchurWeight
public import NHBandPoisson.GinibreHaarTranslatedTangent

/-! The finite signed coarea puts the translated positive Haar source
inside the strict Schur integral, in the form used by the sector bound. -/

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
local notation "X" => GinibreHermitianComponent (k+1) → RingIncrements (l+1)
local notation "Y" => Fin l→HermitianMatrixCoordinates (k+1)

set_option maxHeartbeats 4900000 in
theorem coe_toReal_schurFlagFiniteDividedDensity_eq_translatedPositiveHaarCoarea
    (d : R≃Site (k+1+n) (l+1))
    (p : SchurFlagSupportedPivots (k:=k+1) (schurFlagReindexedRingSupport d))
    (hN : k+1+m=(k+1+n)*(l+1)) (hL : 3≤l+1) {δ : ℝ}
    (a : ℂ) (hδ : 0<δ) (hδ₁ : δ≤1) (hBulk : ‖a‖^2≤1-δ)
    (hWide : 6*(Module.finrank ℝ (HermitianMatrixCoordinates (k+1))+(k+1)+1)≤k+1+n)
    (z : F→ℂ) (hz : ∀ i,‖z i‖≤1)
    (hν₀ : ginibreFrameTrueTangentMeasure k l (k+1+n) (‖a‖^2) univ≠0)
    (hν₁ : ginibreFrameTrueTangentMeasure k l (k+1+n) (‖a‖^2) univ≠⊤) :
    let W := k+1+n
    let N := W*(l+1)
    let K := (complexWishartDensityConstant (k+1) n)^(l+1)*
      (complexWishartDensityConstant (k+1) (N-(k+1)))⁻¹
    let c : ℝ := schurFlagReferenceVolumeFactor N (k+1)*(((W:ℝ)/Real.pi)^((k+1)*N)*K.toReal)*
      Real.exp (-(W:ℝ)*‖a‖^2*(k+1:ℝ)*(l+1:ℝ))
    let B (x : X) := ginibreNormalizeSchurMassField
      (anchoredConeField (ginibreFrameClosedAnchoredReadout x))
    let f (p : (J→M)×T) := ginibreSchurGramSoftRetainedMoment z 0 ∅ n (fun _ : U ↦ 1) p.1 p.2
    ((schurFlagFiniteDividedDensity d p z).toReal:ℂ) = (c:ℂ) *
      ∫ y : Y, ∫ v : T,
        let C := schurFlagUpperOfSpectral (fun i ↦ z i-a) v
        (crossoverSourcePositiveTranslatedHaarWeight (W:ℝ) a C y).toReal •
          f (B (crossoverSourcePositiveHaarChartBack y),v) := by
  intro W N K c B f
  rw [coe_toReal_schurFlagFiniteDividedDensity_eq_fullPositiveHaarCoarea d p hN hL
    (sq_nonneg ‖a‖) hδ hδ₁ hBulk hWide z hz hν₀ hν₁]
  apply congrArg (fun t : ℂ ↦ (c:ℂ)*t)
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  let x := crossoverSourcePositiveHaarChartBack y
  let w := crossoverPositiveClosedHaarWeight (k:=k) (n:=l) (W:ℝ) (‖a‖^2) y
  change w.toReal • ginibreSchurMassShiftedTriangularIntegral W (‖a‖^2) z f (B x) = _
  unfold ginibreSchurMassShiftedTriangularIntegral
  rw [← integral_smul]
  refine integral_congr_ae (ae_of_all _ fun v ↦ ?_)
  let C := schurFlagUpperOfSpectral (fun i ↦ z i-a) v
  have hC : schurFlagUpperOfSpectral z v=a • (1:M)+C := by
    ext i j
    change schurFlagUpperOfSpectral z v i j=(a • (1:M)+C) i j
    by_cases h : i=j
    · subst j
      simp [C,schurFlagUpperOfSpectral]
      ring
    · simp [C,schurFlagUpperOfSpectral,h]
  have hCost (Q : M) : ginibreSchurMassCost (B x) Q=ginibreRingPhysicalSchurCost x Q :=
    ginibreSchurMassCost_eq_physicalSchurCost hL x Q
  change w.toReal • Real.exp (-(W:ℝ)*(ginibreSchurMassCost (B x) (schurFlagUpperOfSpectral z v)-
      ‖a‖^2*ginibreSchurMassCost (B x) (1:M))) • f (B x,v) =
    (crossoverSourcePositiveTranslatedHaarWeight (W:ℝ) a C y).toReal • f (B x,v)
  rw [hCost (schurFlagUpperOfSpectral z v),hCost 1,hC]
  simp only [crossoverSourcePositiveTranslatedHaarWeight,crossoverSourcePositiveTranslatedWeight,
    ENNReal.toReal_mul,ENNReal.toReal_ofReal (Real.exp_nonneg _),smul_smul]
  rfl

set_option maxHeartbeats 4900000 in
theorem ginibreSchurHaarTranslatedDividedValue_eq_translatedPositiveHaarCoarea
    (d : R≃Site (k+1+n) (l+1))
    (p : SchurFlagSupportedPivots (k:=k+1) (schurFlagReindexedRingSupport d))
    (hL : 3≤l+1) {δ : ℝ}
    (a : ℂ) (hδ : 0<δ) (hδ₁ : δ≤1) (hBulk : ‖a‖^2≤1-δ)
    (z : F→ℂ) (r : ℝ) (χ : U→ℝ) (hχ : Measurable χ)
    (hν₀ : ginibreFrameTrueTangentMeasure k l (k+1+n) (‖a‖^2) univ≠0)
    (hν₁ : ginibreFrameTrueTangentMeasure k l (k+1+n) (‖a‖^2) univ≠⊤) :
    let W := k+1+n
    let N := W*(l+1)
    let K := (complexWishartDensityConstant (k+1) n)^(l+1)*
      (complexWishartDensityConstant (k+1) (N-(k+1)))⁻¹
    let c : ℝ := schurFlagReferenceVolumeFactor N (k+1)*(((W:ℝ)/Real.pi)^((k+1)*N)*K.toReal)*
      Real.exp (-(W:ℝ)*‖a‖^2*(k+1:ℝ)*(l+1:ℝ))
    let B (x : X) := ginibreNormalizeSchurMassField
      (anchoredConeField (ginibreFrameClosedAnchoredReadout x))
    let f (p : (J→M)×T) := by
      classical
      exact if p.1∈ginibreGramIncrementChart k l r then ginibreSchurGramTranslatedMoment z n χ p.1 p.2 else 0
    ginibreSchurHaarTranslatedDividedValue d p z r χ = (c:ℂ) *
      ∫ y : Y, ∫ v : T,
        let C := schurFlagUpperOfSpectral (fun i ↦ z i-a) v
        (crossoverSourcePositiveTranslatedHaarWeight (W:ℝ) a C y).toReal •
          f (B (crossoverSourcePositiveHaarChartBack y),v) := by
  classical
  intro W N K c B f
  let G (x : X) := ginibreSchurMassShiftedTriangularIntegral W (‖a‖^2) z f (B x)
  have hf : Measurable f := Measurable.ite (measurable_fst (measurableSet_ginibreGramIncrementChart r))
    (measurable_ginibreSchurGramTranslatedMoment z n χ hχ) measurable_const
  have hAnchor : Measurable (anchoredConeField (k:=k+1) (n:=l)) := by
    apply measurable_pi_iff.mpr
    intro i
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · exact measurable_const
    · exact (continuous_hermitianMatrixOfCoordinates (k+1)).measurable.comp (measurable_pi_apply j)
  have hB : Measurable B :=
    (measurable_ginibreNormalizeSchurMassField.comp hAnchor).comp measurable_ginibreFrameClosedAnchoredReadout
  have hG : Measurable G := (measurable_ginibreSchurMassShiftedTriangularIntegral W (‖a‖^2) z f hf).comp hB
  have hT := ginibreSchurHaarTranslatedDividedValue_eq_tangent d p hL (sq_nonneg ‖a‖) hδ hδ₁ hBulk
    z r χ hχ hν₀ hν₁
  have hT' : ginibreSchurHaarTranslatedDividedValue d p z r χ =
      ((c*(ginibrePositiveFramePartition (k:=k+1) (n:=l) W (‖a‖^2)).toReal:ℝ):ℂ) *
        ∫ x,G x ∂ginibreFrameNormalizedTrueTangentMeasure k l W (‖a‖^2) := by
    simpa only [W,N,K,c,G,f,B,mul_assoc] using hT
  rw [hT']
  have hC := integral_crossoverSourcePositiveHaarChart_mark_eq_normalized W (sq_nonneg ‖a‖)
    hδ hδ₁ hBulk (by unfold W; omega) hν₀ hν₁ G hG
  rw [Complex.ofReal_mul,mul_assoc]
  change (c:ℂ)*((ginibrePositiveFramePartition (k:=k+1) (n:=l) W (‖a‖^2)).toReal •
      (∫ x,G x ∂ginibreFrameNormalizedTrueTangentMeasure k l W (‖a‖^2))) = _
  rw [← hC]
  apply congrArg (fun t : ℂ ↦ (c:ℂ)*t)
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  let x := crossoverSourcePositiveHaarChartBack y
  let w := crossoverPositiveClosedHaarWeight (k:=k) (n:=l) (W:ℝ) (‖a‖^2) y
  change w.toReal • ginibreSchurMassShiftedTriangularIntegral W (‖a‖^2) z f (B x) = _
  unfold ginibreSchurMassShiftedTriangularIntegral
  rw [← integral_smul]
  refine integral_congr_ae (ae_of_all _ fun v ↦ ?_)
  let C := schurFlagUpperOfSpectral (fun i ↦ z i-a) v
  have hC : schurFlagUpperOfSpectral z v=a • (1:M)+C := by
    ext i j
    change schurFlagUpperOfSpectral z v i j=(a • (1:M)+C) i j
    by_cases h : i=j
    · subst j
      simp [C,schurFlagUpperOfSpectral]
      ring
    · simp [C,schurFlagUpperOfSpectral,h]
  have hCost (Q : M) : ginibreSchurMassCost (B x) Q=ginibreRingPhysicalSchurCost x Q :=
    ginibreSchurMassCost_eq_physicalSchurCost hL x Q
  change w.toReal • Real.exp (-(W:ℝ)*(ginibreSchurMassCost (B x) (schurFlagUpperOfSpectral z v)-
      ‖a‖^2*ginibreSchurMassCost (B x) (1:M))) • f (B x,v) =
    (crossoverSourcePositiveTranslatedHaarWeight (W:ℝ) a C y).toReal • f (B x,v)
  rw [hCost (schurFlagUpperOfSpectral z v),hCost 1,hC]
  simp only [crossoverSourcePositiveTranslatedHaarWeight,crossoverSourcePositiveTranslatedWeight,
    ENNReal.toReal_mul,ENNReal.toReal_ofReal (Real.exp_nonneg _),smul_smul]
  rfl


end NHBandPoisson
