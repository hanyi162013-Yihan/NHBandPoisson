module

public import NHBandPoisson.GinibreHaarTranslatedTubeComparison
public import NHBandPoisson.GinibreMicroscopicRadialTubeTail
public import NHBandPoisson.GinibreMicroscopicHaarTranslated
public import NHBandPoisson.GinibreHaarGramTangentTransport

/-! The bounded translated Wishart expression has the exact positive
tangent measure and the original Schur normalization. -/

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
local notation "X" => GinibreHermitianComponent (k+1)→RingIncrements (l+1)

attribute [local irreducible] ginibreSchurGramTranslatedMomentOfMeasure schurFlagRowConstraintDensity
  ginibreSchurMassShiftedTriangularIntegral

set_option maxHeartbeats 4200000 in
theorem ginibreSchurHaarTranslatedTubeDividedValue_eq_tangent
    (d : R≃Site (k+1+n) (l+1))
    (p : SchurFlagSupportedPivots (k:=k+1) (schurFlagReindexedRingSupport d))
    (hL : 3≤l+1) {q δ : ℝ} (hq : 0≤q) (hδ : 0<δ) (hδ' : δ≤1) (hBulk : q≤1-δ)
    (z : F→ℂ) (rGram r : ℝ) (χ : U→ℝ) (hχ : Measurable χ)
    (hν₀ : ginibreFrameTrueTangentMeasure k l (k+1+n) q univ≠0)
    (hν₁ : ginibreFrameTrueTangentMeasure k l (k+1+n) q univ≠⊤) :
    let W := k+1+n
    let N := W*(l+1)
    let K := (complexWishartDensityConstant (k+1) n)^(l+1)*
      (complexWishartDensityConstant (k+1) (N-(k+1)))⁻¹
    let P := ginibrePositiveFramePartition (k:=k+1) (n:=l) W q
    let ν := ginibreFrameNormalizedTrueTangentMeasure k l W q
    let C := ginibreGramIncrementChart k l rGram
    let μ := ginibreTranslatedWishartTubeMeasure k l n r
    let g (p : (J→M)×T) := by
      classical
      exact if p.1∈C then ginibreSchurGramTranslatedMomentOfMeasure μ z n χ p.1 p.2 else (0:ℂ)
    let B (x : X) := ginibreNormalizeSchurMassField (anchoredConeField (ginibreFrameClosedAnchoredReadout x))
    ginibreSchurHaarTranslatedTubeDividedValue d p z rGram r χ =
      ((schurFlagReferenceVolumeFactor N (k+1)*((W:ℝ)/Real.pi)^((k+1)*N)*K.toReal*
        Real.exp (-(W:ℝ)*q*(k+1:ℝ)*(l+1:ℝ))*P.toReal:ℝ):ℂ)*
        ∫ x,ginibreSchurMassShiftedTriangularIntegral W q z g (B x) ∂ν := by
  classical
  intro W N K P ν C μ g B
  have hC : MeasurableSet C := measurableSet_ginibreGramIncrementChart rGram
  have hg : Measurable g := Measurable.ite (measurable_fst hC)
    (measurable_ginibreSchurGramTranslatedMomentOfMeasure μ z n χ hχ) measurable_const
  have h := integral_ginibreHaarGram_eq_normalizedTangent d p hL hq hδ hδ' hBulk z g hg hν₀ hν₁
  dsimp only at h
  change (schurFlagReferenceVolumeFactor N (k+1):ℂ)*
    (∫ (u : ComplexUnitary R), (∫ (v : T),
      ((schurFlagRowConstraintDensity (schurFlagReindexedRingSupport d) p ((6*(W:ℝ≥0))⁻¹)
        (schurFlagUnitaryColumns u) (schurFlagUpperOfSpectral z v)).toReal:ℂ)*
        g (schurFlagRingBlockMass d (schurFlagUnitaryColumns u),v)) ∂complexUnitaryHaar R)=_
  rw [h]
  simp only [Complex.ofReal_mul,mul_assoc]
  rfl

end NHBandPoisson
