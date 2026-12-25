module

public import NHBandPoisson.GinibreRetainedGramTangentIntegral

/-! A signed Gram readout in the original Haar Schur integral transports
to the normalized positive tangent measure. -/

@[expose] public noncomputable section

open Matrix MeasureTheory Set
open scoped ENNReal NNReal

namespace NHBandPoisson

variable {k l n m : ℕ}
local notation "F" => Fin (k+1)
local notation "J" => Fin (l+1)
local notation "M" => Matrix F F ℂ
local notation "R" => F⊕Fin m
local notation "T" => FlagLowerEntry (k+1)→ℂ
local notation "B" => J→M
local notation "X" => GinibreHermitianComponent (k+1)→RingIncrements (l+1)

attribute [local irreducible] schurFlagRowConstraintDensity ginibreSchurMassShiftedTriangularIntegral

set_option maxHeartbeats 4900000 in
theorem integral_ginibreHaarGram_eq_normalizedTangent
    (d : R≃Site (k+1+n) (l+1))
    (p : SchurFlagSupportedPivots (k:=k+1) (schurFlagReindexedRingSupport d))
    (hL : 3≤l+1) {q δ : ℝ} (hq : 0≤q) (hδ : 0<δ) (hδ' : δ≤1) (hBulk : q≤1-δ)
    (z : F→ℂ) (g : B×T→ℂ) (hg : Measurable g)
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
    (∫ u,(∫ v : T,((schurFlagRowConstraintDensity (schurFlagReindexedRingSupport d) p
      ((6*(W:ℝ≥0))⁻¹) (schurFlagUnitaryColumns u) (schurFlagUpperOfSpectral z v)).toReal:ℂ)*
      g (A u,v)) ∂complexUnitaryHaar R)=
    (((((W:ℝ)/Real.pi)^((k+1)*N)*K.toReal)*
      Real.exp (-(W:ℝ)*q*(k+1:ℝ)*(l+1:ℝ))*P.toReal:ℝ):ℂ)*
      ∫ x,ginibreSchurMassShiftedTriangularIntegral W q z g (B₀ x) ∂ν := by
  intro W N K P ν A B₀
  have hW : 0<W := by unfold W; omega
  simp only [← Complex.real_smul]
  rw [integral_schurFlagHaarRowDensity_eq_simplex_for_complex_gram_test d p hW hL z g hg,
    integral_ginibreSchurSimplex_recenter_eq_tangent k l W hq hδ hδ' hBulk hW z g hg]
  let μ := ginibreFrameTrueTangentMeasure k l W q
  let Z := ginibreFrameTangentFreePartition (k+1) l q W
  have hP : P=Z*μ univ := by
    unfold μ ginibreFrameTrueTangentMeasure
    rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
    exact ginibrePositiveFramePartition_eq_tangentPartition_mul_closedLikelihood W hq hδ hδ' hBulk hW
  have hν : ginibreFrameTrueTangentMeasure k l W q=(μ univ) • ν := by
    change μ=(μ univ) • ((μ univ)⁻¹ • μ)
    rw [smul_smul,ENNReal.mul_inv_cancel hν₀ hν₁,one_smul]
  conv_lhs => rw [hν,integral_smul_measure]
  simp only [hP,K,ENNReal.toReal_mul,smul_smul,mul_assoc]
  rfl

end NHBandPoisson
