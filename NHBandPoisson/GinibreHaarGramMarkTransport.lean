module

public import NHBandPoisson.GinibreHaarGramTangentTransport

/-! A measurable block-Gram mark passes through the exact closed
frame chart and stays outside the triangular integral. -/

@[expose] public noncomputable section

open Matrix MeasureTheory Set
open scoped ENNReal NNReal

namespace NHBandPoisson

variable {k l n m : ℕ}
local notation "J" => Fin (l+1)
local notation "F" => Fin (k+1)
local notation "M" => Matrix F F ℂ
local notation "R" => F⊕Fin m
local notation "T" => FlagLowerEntry (k+1)→ℂ
local notation "B" => J→M
local notation "X" => GinibreHermitianComponent (k+1)→RingIncrements (l+1)

private theorem ginibreSchurMassShiftedTriangularIntegral_gram_mark
    (W : ℕ) (q : ℝ) (z : F→ℂ) (g : B×T→ℂ) (mark : B→ℂ) (A : B) :
    ginibreSchurMassShiftedTriangularIntegral W q z (fun p ↦ mark p.1*g p) A =
      mark A*ginibreSchurMassShiftedTriangularIntegral W q z g A := by
  unfold ginibreSchurMassShiftedTriangularIntegral
  rw [← integral_const_mul]
  apply integral_congr_ae
  apply ae_of_all
  intro t
  simp only [Complex.real_smul]
  ring

set_option maxHeartbeats 4200000 in
theorem integral_ginibreHaarGramWithMark_eq_normalizedTangent
    (d : R≃Site (k+1+n) (l+1))
    (p : SchurFlagSupportedPivots (k:=k+1) (schurFlagReindexedRingSupport d))
    (hL : 3≤l+1) {q δ : ℝ} (hq : 0≤q) (hδ : 0<δ) (hδ' : δ≤1) (hBulk : q≤1-δ)
    (z : F→ℂ) (g : B×T→ℂ) (hg : Measurable g) (mark : B→ℂ) (hMark : Measurable mark)
    (hν₀ : ginibreFrameTrueTangentMeasure k l (k+1+n) q univ≠0)
    (hν₁ : ginibreFrameTrueTangentMeasure k l (k+1+n) q univ≠⊤) :
    let W := k+1+n
    let N := W*(l+1)
    let K := (complexWishartDensityConstant (k+1) n)^(l+1)*
      (complexWishartDensityConstant (k+1) (N-(k+1)))⁻¹
    let P := ginibrePositiveFramePartition (k:=k+1) (n:=l) W q
    let ν := ginibreFrameNormalizedTrueTangentMeasure k l W q
    let A (u : ComplexUnitary R) := schurFlagRingBlockMass d (schurFlagUnitaryColumns u)
    let B₀ (x : X) := ginibreNormalizeSchurMassField (anchoredConeField (ginibreFrameClosedAnchoredReadout x))
    (∫ u,mark (A u)*(∫ v : T,((schurFlagRowConstraintDensity (schurFlagReindexedRingSupport d) p
      ((6*(W:ℝ≥0))⁻¹) (schurFlagUnitaryColumns u) (schurFlagUpperOfSpectral z v)).toReal:ℂ)*
      g (A u,v)) ∂complexUnitaryHaar R)=
    (((((W:ℝ)/Real.pi)^((k+1)*N)*K.toReal)*
      Real.exp (-(W:ℝ)*q*(k+1:ℝ)*(l+1:ℝ))*P.toReal:ℝ):ℂ)*
      ∫ x,mark (B₀ x)*ginibreSchurMassShiftedTriangularIntegral W q z g (B₀ x) ∂ν := by
  intro W N K P ν A B₀
  let g' (p : B×T) := mark p.1*g p
  have hg' : Measurable g' := (hMark.comp measurable_fst).mul hg
  have h := integral_ginibreHaarGram_eq_normalizedTangent d p hL hq hδ hδ' hBulk z g' hg' hν₀ hν₁
  dsimp only at h
  let D (u : ComplexUnitary R) (t : T) := ((schurFlagRowConstraintDensity (schurFlagReindexedRingSupport d) p
    ((6*(W:ℝ≥0))⁻¹) (schurFlagUnitaryColumns u) (schurFlagUpperOfSpectral z t)).toReal:ℂ)
  have hLeft : (∫ u,mark (A u)*(∫ v : T,D u v*g (A u,v)) ∂complexUnitaryHaar R)=
      ∫ u,(∫ v : T,D u v*g' (A u,v)) ∂complexUnitaryHaar R := by
    apply integral_congr_ae
    apply ae_of_all
    intro u
    change mark (A u)*(∫ v : T,D u v*g (A u,v))=(∫ v : T,D u v*g' (A u,v))
    rw [← integral_const_mul]
    apply integral_congr_ae
    apply ae_of_all
    intro v
    change mark (A u)*(D u v*g (A u,v))=D u v*(mark (A u)*g (A u,v))
    ring
  rw [hLeft]
  have hPoint (A : B) : ginibreSchurMassShiftedTriangularIntegral W q z g' A=
      mark A*ginibreSchurMassShiftedTriangularIntegral W q z g A :=
    ginibreSchurMassShiftedTriangularIntegral_gram_mark W q z g mark A
  let c : ℂ := (((((W:ℝ)/Real.pi)^((k+1)*N)*K.toReal)*
    Real.exp (-(W:ℝ)*q*(k+1:ℝ)*(l+1:ℝ))*P.toReal:ℝ):ℂ)
  change (∫ u,(∫ v : T,D u v*g' (A u,v)) ∂complexUnitaryHaar R)=
    c*(∫ x,ginibreSchurMassShiftedTriangularIntegral W q z g' (B₀ x) ∂ν) at h
  rw [h]
  congr 1
  exact integral_congr_ae (ae_of_all _ fun x ↦ hPoint (B₀ x))

end NHBandPoisson
