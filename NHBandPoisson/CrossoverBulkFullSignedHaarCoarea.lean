module

public import NHBandPoisson.CrossoverBulkUncutPolarIntegrability
public import NHBandPoisson.CrossoverBulkSignedPositiveHaar

/-! The original finite divided density uses the full square-Wishart
integral in ordinary positive Haar coordinates. -/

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

set_option maxHeartbeats 4300000 in
theorem coe_toReal_schurFlagFiniteDividedDensity_eq_fullPositiveHaarCoarea
    (d : R≃Site (k+1+n) (l+1))
    (p : SchurFlagSupportedPivots (k:=k+1) (schurFlagReindexedRingSupport d))
    (hN : k+1+m=(k+1+n)*(l+1)) (hL : 3≤l+1) {q δ : ℝ}
    (hq : 0≤q) (hδ : 0<δ) (hδ₁ : δ≤1) (hBulk : q≤1-δ)
    (hWide : 6*(Module.finrank ℝ (HermitianMatrixCoordinates (k+1))+(k+1)+1)≤k+1+n)
    (z : F→ℂ) (hz : ∀ i,‖z i‖≤1)
    (hν₀ : ginibreFrameTrueTangentMeasure k l (k+1+n) q univ≠0)
    (hν₁ : ginibreFrameTrueTangentMeasure k l (k+1+n) q univ≠⊤) :
    let W := k+1+n
    let N := W*(l+1)
    let K := (complexWishartDensityConstant (k+1) n)^(l+1)*
      (complexWishartDensityConstant (k+1) (N-(k+1)))⁻¹
    let c : ℝ := schurFlagReferenceVolumeFactor N (k+1)*(((W:ℝ)/Real.pi)^((k+1)*N)*K.toReal)*
      Real.exp (-(W:ℝ)*q*(k+1:ℝ)*(l+1:ℝ))
    let B (x : X) := ginibreNormalizeSchurMassField
      (anchoredConeField (ginibreFrameClosedAnchoredReadout x))
    let f (p : (J→M)×T) := ginibreSchurGramSoftRetainedMoment z 0 ∅ n (fun _ : U ↦ 1) p.1 p.2
    ((schurFlagFiniteDividedDensity d p z).toReal:ℂ) = (c:ℂ) *
      ∫ y : Y, (crossoverPositiveClosedHaarWeight (k:=k) (n:=l) (W:ℝ) q y).toReal •
        ginibreSchurMassShiftedTriangularIntegral W q z f
          (B (crossoverSourcePositiveHaarChartBack y)) := by
  intro W N K c B f
  let G (x : X) := ginibreSchurMassShiftedTriangularIntegral W q z f (B x)
  have hf : Measurable f := measurable_ginibreSchurGramSoftRetainedMoment z 0 ∅ n
    (fun _ : U ↦ 1) measurable_const
  have hB : Measurable B := measurable_ginibreNormalizeSchurMassField.comp
    (measurable_anchoredSchurConeField.comp measurable_ginibreFrameClosedAnchoredReadout)
  have hG : Measurable G := (measurable_ginibreSchurMassShiftedTriangularIntegral W q z f hf).comp hB
  have hW : 0<W := by unfold W; omega
  have hHaar := integral_crossoverSourcePositiveHaarChart_mark_eq_normalized W
    hq hδ hδ₁ hBulk hW hν₀ hν₁ G hG
  have hFull := coe_toReal_schurFlagFiniteDividedDensity_eq_fullTangentCoarea_of_width
    d p hN hL hq hδ hδ₁ hBulk hWide z hz hν₀ hν₁
  let P := ginibrePositiveFramePartition (k:=k+1) (n:=l) W q
  let μ := ginibreFrameNormalizedTrueTangentMeasure k l W q
  change ((schurFlagFiniteDividedDensity d p z).toReal:ℂ) =
    ((c*P.toReal:ℝ):ℂ) * ∫ x : X, G x ∂μ at hFull
  rw [hFull]
  change ((c*P.toReal:ℝ):ℂ)*(∫ x : X,G x ∂μ) =
    (c:ℂ)*(∫ y : Y, (crossoverPositiveClosedHaarWeight (k:=k) (n:=l) (W:ℝ) q y).toReal •
      G (crossoverSourcePositiveHaarChartBack y))
  rw [hHaar,Complex.real_smul,Complex.ofReal_mul,mul_assoc]

end NHBandPoisson
