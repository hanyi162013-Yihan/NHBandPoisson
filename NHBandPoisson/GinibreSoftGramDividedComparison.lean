module

public import NHBandPoisson.GinibreSignedDividedDensity
public import NHBandPoisson.GinibreHaarGramTangentTransport
public import NHBandPoisson.GinibreMicroscopicSoftGramChartError

/-! The retained positive tangent integral approximates the original
finite divided density with the absolute cutoff error. -/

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

attribute [local irreducible] schurFlagRowConstraintDensity schurFlagHaarDetMoment
  ginibreSchurGramSoftRetainedMoment ginibreFrameTrueTangentMeasure ginibreFrameNormalizedTrueTangentMeasure
  ginibreSchurMassShiftedTriangularIntegral

set_option maxHeartbeats 2300000 in
theorem enorm_ginibreFiniteDividedDensity_sub_softGramTangent_le
    (d : R≃Site (k+1+n) (l+1))
    (p : SchurFlagSupportedPivots (k:=k+1) (schurFlagReindexedRingSupport d))
    (hL : 3≤l+1) (hN : (k+1)+m=(k+1+n)*(l+1))
    {q δ : ℝ} (hq : 0≤q) (hδ : 0<δ) (hδ' : δ≤1) (hBulk : q≤1-δ)
    (z : F→ℂ) (qRad r : ℝ) (D : Set M) (χ : U→ℝ) (hχ : Measurable χ)
    (hν₀ : ginibreFrameTrueTangentMeasure k l (k+1+n) q univ≠0)
    (hν₁ : ginibreFrameTrueTangentMeasure k l (k+1+n) q univ≠⊤)
    (hFin : schurFlagFiniteDividedDensity d p z≠⊤)
    (hErr : ginibreSchurHaarSoftGramError d p z qRad r D χ≠⊤) :
    let W := k+1+n
    let N := W*(l+1)
    let K := (complexWishartDensityConstant (k+1) n)^(l+1)*
      (complexWishartDensityConstant (k+1) (N-(k+1)))⁻¹
    let P := ginibrePositiveFramePartition (k:=k+1) (n:=l) W q
    let C := ginibreGramIncrementChart k l r
    let B (x : GinibreHermitianComponent (k+1)→RingIncrements (l+1)) :=
      ginibreNormalizeSchurMassField (anchoredConeField (ginibreFrameClosedAnchoredReadout x))
    let w (p : (J→M)×T) := by
      classical
      exact if p.1∈C then ginibreSchurGramSoftRetainedMoment z qRad D n χ p.1 p.2 else (0:ℂ)
    ‖((schurFlagFiniteDividedDensity d p z).toReal:ℂ)-
      (((schurFlagReferenceVolumeFactor N (k+1)*((W:ℝ)/Real.pi)^((k+1)*N)*K.toReal)*
        Real.exp (-(W:ℝ)*q*(k+1:ℝ)*(l+1:ℝ))*P.toReal:ℝ):ℂ)*
      ∫ x,ginibreSchurMassShiftedTriangularIntegral W q z w (B x)
        ∂ginibreFrameNormalizedTrueTangentMeasure k l W q‖ₑ≤ginibreSchurHaarSoftGramError d p z qRad r D χ := by
  classical
  intro W N K P C B w
  let Ω := ComplexUnitary R×T
  let σ : ℝ≥0 := ((6*(W:ℝ≥0))⁻¹)
  let S := schurFlagReindexedRingSupport d
  let c := schurFlagReferenceVolumeFactor N (k+1)
  let μ := complexUnitaryHaar R
  let ρ (x : Ω) := schurFlagRowConstraintDensity S p σ
    (schurFlagUnitaryColumns x.1) (schurFlagUpperOfSpectral z x.2)
  let det (x : Ω) := schurFlagHaarDetMoment S p σ x.1 z x.2
  let A (u : ComplexUnitary R) := schurFlagRingBlockMass d (schurFlagUnitaryColumns u)
  let g (x : Ω) := w (A x.1,x.2)
  let E (x : Ω) := ρ x*‖((det x).toReal:ℂ)-g x‖ₑ
  have hW : 0<W := by unfold W; omega
  have hc : 0<c := by unfold c schurFlagReferenceVolumeFactor; positivity
  have hU : Measurable (schurFlagUnitaryColumns (k:=k+1) (m:=m)) :=
    (continuous_subtype_val.matrix_submatrix id Sum.inl).measurable
  have hA : Measurable A := (measurable_schurFlagRingBlockMass_field d).comp hU
  have hC : MeasurableSet C := measurableSet_ginibreGramIncrementChart r
  have hg : Measurable g := by
    have hw : Measurable w := Measurable.ite (measurable_fst hC)
      (measurable_ginibreSchurGramSoftRetainedMoment z qRad D n χ hχ) measurable_const
    exact hw.comp ((hA.comp measurable_fst).prodMk measurable_snd)
  have hρ : Measurable ρ := (measurable_schurFlagRowConstraintDensity S p σ).comp
    ((hU.comp measurable_fst).prodMk
      (continuous_schurFlagUpperOfSpectral.measurable.comp (measurable_const.prodMk measurable_snd)))
  have hdet : Measurable det := (measurable_schurFlagHaarDetMoment S p σ).comp
    ((measurable_fst.prodMk measurable_const).prodMk measurable_snd)
  have hE : Measurable E := hρ.mul ((Complex.measurable_ofReal.comp hdet.ennreal_toReal).sub hg).enorm
  have hMass : ENNReal.ofReal c*(∫⁻ x,E x ∂μ.prod volume)=
      ginibreSchurHaarSoftGramError d p z qRad r D χ := by
    rw [lintegral_prod E hE.aemeasurable]
    rfl
  have hE' : (∫⁻ x,E x ∂μ.prod volume)≠⊤ := by
    intro he
    rw [he,ENNReal.mul_top (ENNReal.ofReal_pos.mpr hc).ne'] at hMass
    exact hErr hMass.symm
  have hBound := (enorm_schurFlagFiniteDividedDensity_sub_signed_le d p hW hN z hFin g hg hE').2
  rw [hMass] at hBound
  have hw : Measurable w := Measurable.ite (measurable_fst hC)
    (measurable_ginibreSchurGramSoftRetainedMoment z qRad D n χ hχ) measurable_const
  have hT := integral_ginibreHaarGram_eq_normalizedTangent
    d p hL hq hδ hδ' hBulk z w hw hν₀ hν₁
  dsimp only at hT
  change (∫ u,(∫ v : T,((ρ (u,v)).toReal:ℂ)*g (u,v)) ∂μ)=_ at hT
  rw [hT] at hBound
  simpa only [mul_assoc,Complex.ofReal_mul,c] using hBound

end NHBandPoisson
