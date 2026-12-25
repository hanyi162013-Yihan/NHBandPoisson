module

public import NHBandPoisson.CrossoverArcPhysicalModeSpecial
public import NHBandPoisson.CrossoverArcSpatialRingMoment
public import NHBandPoisson.CrossoverRankOneSchurMassCoordinates

/-! Exact finite physical formula for the weighted companion moment, with
the physical site/edge border and site-dependent ordinary multiplier. -/

@[expose] public noncomputable section

open Matrix MeasureTheory
open scoped ENNReal NNReal ComplexOrder

namespace NHBandPoisson

variable {l k m : ℕ}
local notation "J" => Fin (l+1)
local notation "F" => Fin 1
local notation "X" => F×F
local notation "I" => J×F
local notation "P" => Fin l
local notation "K" => X×P
local notation "A" => K⊕X
local notation "M" => Matrix F F ℂ

set_option synthInstance.maxSize 256 in
def crossoverArcPhysicalCompanionSpecial (b : J→ℝ) (a g : J→ℂ) (w : ℂ)
    (R : J→M) (Y : J→ComplexUnitary F) : ℂ :=
  let H := crossoverRankOneSchurHeights b
  let Q := ginibreRingFrameNormalScale l • ginibreRingAmplitudeFrameFromHeights H
  let z (i : J) := a i+w*g i
  let e := ginibreCycleModeToRingIndex l X
  let ϕ := e.trans (crossoverArcRankOneFlavorLayout l)
  let B := (ginibreRingFlavorDiagonal (fun i ↦ R i*(Y i).val)).submatrix e e
  let C := (ginibreRingFlavorBlocks (ginibreRingEdgeBlocks
    (fun i ↦ (H i)⁻¹*H ((finRotate (l+1)).symm i)) (fun i ↦ (H i)⁻¹*H (finRotate (l+1) i)) Y)).submatrix e e
  let Z := (crossoverArcAmbientRankOneSource Q a z).submatrix ϕ ϕ
  let H₀ := ginibreCycleFrameAdjoint l (crossoverRankOnePhysicalFrame b)
  let v : Matrix A X ℂ := ginibreCycleNormalColumns l
  let G := Matrix.fromBlocks (Matrix.diagonal (g ∘ crossoverRankOneModeSiteEquiv l)*(H₀*v)) 0 0
    (H₀⁻¹ᴴ*v*crossoverRankOneExplicitCycleNormalScale b)
  let T := Matrix.fromBlocks B 0 0 C+ginibreResidualOffDiagonal (Z*crossoverRankOneModeStaircase b)
  ((l+1:ℕ):ℂ)^2*(crossoverRankOnePhysicalReciprocalJacobian b:ℂ)*
    (crossoverNormalBorderSign (K⊕K) (X⊕X)*
      (Matrix.fromBlocks T G Gᴴ (0:Matrix (X⊕X) (X⊕X) ℂ)).det)

def crossoverArcPhysicalCompanionFactor (b : J→ℝ) (a g : J→ℂ) (w : ℂ)
    (R : J→M) (Y : J→ComplexUnitary F) (n : ℕ) : ℂ :=
  crossoverArcPhysicalCompanionSpecial b a g w R Y *
    ∏ i : J,(ginibreFormalOrdinaryMatrix (k:=1) (RingHom.id ℂ) (fun _ : F ↦ a i+w*g i)
      (fun j ↦ ginibreRingOrdinaryWeight j i) i (fun j ↦ R j*(Y j).val) (fun j ↦ (Y j).valᴴ)).det^n

set_option synthInstance.maxSize 256 in
set_option maxHeartbeats 5100000 in
theorem crossoverArcSpatialBorderSquaredMoment_eq_physicalRingIntegral (hSize : 3≤l+1)
    (d : (Fin 1⊕Fin m)≃Site (1+k) (l+1))
    (q : SchurFlagSupportedPivots (k:=1) (schurFlagReindexedRingSupport d))
    (g a : J→ℂ) (w : ℂ) (u : ComplexUnitary (Fin 1⊕Fin m)) (hg : ∃ i,g i≠0)
    (hMass : ∀ i,(schurFlagRingBlockMass d (schurFlagUnitaryColumns u) i).PosDef)
    (hu : ∀ i,(schurFlagRowPivotBlock (schurFlagSupportedPivotEmbedding
      (schurFlagReindexedRingSupport d) q) (schurFlagUnitaryColumns u) i).det≠0) :
    let W := ((1+k:ℕ):ℝ≥0)
    let ν := Measure.pi (fun _ : J ↦ ginibreScaledWishartLaw W 1 1)
    let μ := Measure.pi (fun _ : J ↦ complexUnitaryHaar F)
    let b := crossoverRankOneSchurLogIncrements d u
    crossoverArcSpatialBorderSquaredMoment d q (6*W)⁻¹ (fun i ↦ a (d i).1)
      (fun i ↦ a (d i).1+w*g (d i).1) u (crossoverArcWeightedPinColumn d g u)=
      ENNReal.ofReal ((∫ R : J→M,∫ Y : J→ComplexUnitary F,
        crossoverArcPhysicalCompanionFactor b a g w R Y k ∂μ ∂ν).re) := by
  intro W ν μ b
  let z (i : J) := a i+w*g i
  obtain ⟨Q,Q₀,L,U,B,hW,hL,hU,hB,hMom⟩ :=
    exists_crossoverArcSpatialBorderSquaredMoment_eq_ringIntegral d q g u hg hMass hu
  have hQ := crossoverRankOneSchurAmplitude_eq_heights d u hMass Q B hB
  rw [hQ] at hW hU hMom
  let ρ := ∑ i : J,‖g i‖^2*crossoverRankOneSchurBlockMass d u i
  have hρ : 0≤ρ := Finset.sum_nonneg fun i _ ↦ mul_nonneg (sq_nonneg _)
    (crossoverRankOneSchurBlockMass_pos d u hMass i).le
  let Q' := ginibreRingFrameNormalScale l • ginibreRingAmplitudeFrameFromHeights (crossoverRankOneSchurHeights b)
  let E (i : J) := Lᴴ*ginibreRingAmplitudeBlock i*L
  let C (i : J) := flagComplementCovariance (ginibreRingAmplitudeActive i) Q' U
  let D := ginibreSpatialProjectedFlagMean ginibreRingAmplitudeBlock ginibreRingAmplitudeActive
    Q' L U (fun i ↦ crossoverRankOneScalarMatrix (a i)) (Matrix.diagonal (fun i : I ↦ z i.1))
  let F₀ (R : J→M) (Y : J→ComplexUnitary F) := ginibreFormalSpatialFactoredDeterminant (RingHom.id ℂ)
    D (fun _ : F ↦ 0) (fun i _ ↦ z i) E C ginibreRingOrdinaryWeight k
    (fun i ↦ R i*(Y i).val) (fun i ↦ (Y i).valᴴ)
  have hF (R : J→M) (Y : J→ComplexUnitary F) :
      (ρ:ℂ)*F₀ R Y=crossoverArcPhysicalCompanionFactor b a g w R Y k := by
    have h := det_ginibreFormalSpatialRankOneSpecial_eq_modeBorder hSize b Q₀ L U a g w
      (Real.sqrt ρ:ℂ) R Y hL hU hW
    dsimp only at h
    rw [Complex.norm_real,Real.norm_of_nonneg (Real.sqrt_nonneg _),Real.sq_sqrt hρ] at h
    unfold F₀ ginibreFormalSpatialFactoredDeterminant crossoverArcPhysicalCompanionFactor
    rw [← mul_assoc]
    congr 1
  rw [hMom a z]
  change ENNReal.ofReal (ρ*(∫ R,∫ Y,F₀ R Y ∂μ ∂ν).re)=_
  rw [← Complex.re_ofReal_mul,← integral_const_mul]
  refine congrArg (fun t : ℂ ↦ ENNReal.ofReal t.re) (integral_congr_ae (Filter.Eventually.of_forall fun R ↦ ?_))
  change (ρ:ℂ)*(∫ Y,F₀ R Y ∂μ)=_
  rw [← integral_const_mul]
  exact integral_congr_ae (Filter.Eventually.of_forall (hF R))

end NHBandPoisson
