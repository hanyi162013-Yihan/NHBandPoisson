module

public import NHBandPoisson.GinibreRetainedGramMoment
public import NHBandPoisson.GinibreSimplexTangentSignedIntegral

/-! The actual retained Schur moment as an integral under the
normalized positive tangent law, with its finite partition factors. -/

@[expose] public noncomputable section

open Matrix MeasureTheory Set
open scoped Classical ENNReal NNReal

namespace NHBandPoisson

variable {k l n m : ℕ}
local notation "F" => Fin (k+1)
local notation "J" => Fin (l+1)
local notation "R" => F⊕Fin m
local notation "M" => Matrix F F ℂ
local notation "T" => FlagLowerEntry (k+1)→ℂ
local notation "Ω" => ((J→M)×(J→ComplexUnitary F))

set_option maxHeartbeats 6200000 in
theorem integral_ginibreCanonicalRetainedGram_eq_normalizedTangent
    (d : R≃Site (k+1+n) (l+1))
    (pv : SchurFlagSupportedPivots (k:=k+1) (schurFlagReindexedRingSupport d))
    (hL : 3≤l+1) {q δ : ℝ} (hq : 0≤q) (hδ : 0<δ) (hδ' : δ≤1) (hBulk : q≤1-δ)
    (z : F→ℂ) (θ : ℝ) (D : Set M)
    {frameCut : Set (J→M)} (hCut : MeasurableSet frameCut)
    (mark : (J→M)→ℝ) (hMark : Measurable mark)
    (hM₀ : ginibreFrameTrueTangentMeasure k l (k+1+n) q univ≠0)
    (hM₁ : ginibreFrameTrueTangentMeasure k l (k+1+n) q univ≠⊤) :
    let W := k+1+n
    let N := W*(l+1)
    let C := (complexWishartDensityConstant (k+1) n)^(l+1)*
      (complexWishartDensityConstant (k+1) (N-(k+1)))⁻¹
    let ν := ginibreFrameTrueTangentMeasure k l W q
    let μ := Measure.pi (fun _ : J ↦ ginibreScaledWishartLaw (W:ℝ) (k+1) (k+1))
    let η := Measure.pi (fun _ : J ↦ complexUnitaryHaar F)
    let B (u : ComplexUnitary R) := schurFlagRingBlockMass d (schurFlagUnitaryColumns u)
    (∫ u,(∫ v : T,
        (schurFlagRowConstraintDensity (schurFlagReindexedRingSupport d) pv
          ((6*(W:ℝ≥0))⁻¹) (schurFlagUnitaryColumns u) (schurFlagUpperOfSpectral z v)).toReal •
        (if B u∈frameCut then
          mark (B u) • ∫ x : Ω in (ginibreRadialAngularRejected q θ D)ᶜ,
            ginibreRingRedistributedIntegrand z (schurFlagUpperOfSpectral z v)
              (ginibreRingCanonicalAmplitude d u) (ginibreRingCanonicalComplement d u)
              x.1 x.2 n ∂μ.prod η
        else 0)) ∂complexUnitaryHaar R) =
      ((((W:ℝ)/Real.pi)^((k+1)*N)*C.toReal)*
        (Real.exp (-(W:ℝ)*q*(k+1:ℝ)*(l+1:ℝ))*
          (ginibreFrameTangentFreePartition (k+1) l q W).toReal)*(ν univ).toReal) •
        ∫ x,ginibreSchurMassShiftedTriangularIntegral W q z
          (ginibreSchurGramRetainedTest z q θ D n frameCut mark)
          (ginibreNormalizeSchurMassField (anchoredConeField (ginibreFrameClosedAnchoredReadout x)))
          ∂ginibreFrameNormalizedTrueTangentMeasure k l W q := by
  intro W N C ν μ η B
  have hW : 0<W := by unfold W; omega
  let w := ginibreSchurGramRetainedTest z q θ D n frameCut mark
  have hw : Measurable w := measurable_ginibreSchurGramRetainedTest z q θ D n hCut mark hMark
  have hExact := integral_ginibreCanonicalRetainedGram_eq_simplex d pv hW hL z q θ D hCut mark hMark
  dsimp only at hExact
  rw [hExact,integral_ginibreSchurSimplex_recenter_eq_tangent k l W hq hδ hδ' hBulk hW z w hw]
  have hν : ginibreFrameTrueTangentMeasure k l W q=(ν univ) • ginibreFrameNormalizedTrueTangentMeasure k l W q := by
    change ν=(ν univ) • ((ν univ)⁻¹ • ν)
    rw [smul_smul,ENNReal.mul_inv_cancel hM₀ hM₁,one_smul]
  conv_lhs => rw [hν,integral_smul_measure]
  simp only [smul_smul,mul_assoc]
  congr 1

end NHBandPoisson
