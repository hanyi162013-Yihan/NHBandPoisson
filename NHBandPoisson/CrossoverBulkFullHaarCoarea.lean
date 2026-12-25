module

public import NHBandPoisson.GinibreSignedDividedDensity
public import NHBandPoisson.GinibreSoftRetainedGramTangent

/-! Exact coarea for the finite bulk density before any Gram or angular
restriction, using the square Wishart polar law. -/

@[expose] public noncomputable section

open MeasureTheory Set Matrix
open scoped ENNReal NNReal ComplexOrder MatrixOrder

namespace NHBandPoisson

variable {k l n m : ℕ}
local notation "F" => Fin (k+1)
local notation "J" => Fin (l+1)
local notation "M" => Matrix F F ℂ
local notation "R" => F⊕Fin m
local notation "U" => (J→ComplexUnitary F)
local notation "T" => FlagLowerEntry (k+1)→ℂ
local notation "Ω" => (J→M)×U
local notation "X" => GinibreHermitianComponent (k+1) → RingIncrements (l+1)

attribute [local irreducible] schurFlagHaarDetMoment schurFlagRowConstraintDensity
  ginibreGramBlockAmplitude ginibreGramBlockComplement ginibreRingCanonicalAmplitude ginibreRingCanonicalComplement
  ginibreSchurGramSoftRetainedMoment

set_option maxHeartbeats 1800000 in
theorem coe_toReal_schurFlagHaarDetMoment_eq_fullGram
    (d : R≃Site (k+1+n) (l+1))
    (p : SchurFlagSupportedPivots (k:=k+1) (schurFlagReindexedRingSupport d))
    (u : ComplexUnitary R) (hMass : ∀ i,(schurFlagRingBlockMass d (schurFlagUnitaryColumns u) i).PosDef)
    (hPivot : ∀ r,(schurFlagRowPivotBlock (schurFlagSupportedPivotEmbedding
      (schurFlagReindexedRingSupport d) p) (schurFlagUnitaryColumns u) r).det≠0)
    (z : F→ℂ) (v : T) :
    let W := k+1+n
    let B := schurFlagRingBlockMass d (schurFlagUnitaryColumns u)
    let G (x : Ω) := ginibreRingRedistributedIntegrand z (schurFlagUpperOfSpectral z v)
      (ginibreRingCanonicalAmplitude d u) (ginibreRingCanonicalComplement d u) x.1 x.2 n
    let μ := Measure.pi (fun _ : J ↦ ginibreScaledWishartLaw (W:ℝ) (k+1) (k+1))
    let ν := Measure.pi (fun _ : J ↦ complexUnitaryHaar F)
    Integrable G (μ.prod ν) →
      ((schurFlagHaarDetMoment (schurFlagReindexedRingSupport d) p ((6*(W:ℝ≥0))⁻¹) u z v).toReal:ℂ) =
        ginibreSchurGramSoftRetainedMoment z 0 ∅ n (fun _ ↦ 1) B v := by
  intro W B G μ ν hI
  have hW : 0<W := by unfold W; omega
  have hFull := coe_toReal_schurFlagHaarDetMoment_eq_redistributed_canonical d p hW u hMass hPivot z v
  change ((schurFlagHaarDetMoment (schurFlagReindexedRingSupport d) p ((6*(W:ℝ≥0))⁻¹) u z v).toReal:ℂ) =
    ∫ x,∫ y,G (x,y) ∂ν ∂μ at hFull
  let _ : IsProbabilityMeasure (ginibreScaledWishartLaw (W:ℝ) (k+1) (k+1)) := by
    unfold ginibreScaledWishartLaw
    exact (Measure.isProbabilityMeasure_map_iff
      ((continuous_id.const_smul (W:ℝ)⁻¹).measurable.aemeasurable)).mpr inferInstance
  let _ : IsProbabilityMeasure μ := by unfold μ; infer_instance
  let _ : IsProbabilityMeasure ν := by unfold ν; infer_instance
  rw [← integral_prod G hI] at hFull
  have hQ : ginibreGramBlockAmplitude B=ginibreRingCanonicalAmplitude d u := by
    unfold ginibreGramBlockAmplitude ginibreRingCanonicalAmplitude ginibreRingFrameBlockRoot B
    rfl
  have hV : ginibreGramBlockComplement B=ginibreRingCanonicalComplement d u := by
    unfold ginibreGramBlockComplement ginibreRingCanonicalComplement
    rw [hQ]
  have hUniv : ginibreRadialRetainedField (l:=l) (k:=k) 0 (∅ : Set M)=univ := by
    ext x
    simp [ginibreRadialRetainedField]
  unfold ginibreSchurGramSoftRetainedMoment
  simp only [hUniv,Measure.restrict_univ,hQ,hV]
  simpa only [Complex.ofReal_one,one_mul,W,G,μ,ν] using hFull

set_option maxHeartbeats 2800000 in
theorem coe_toReal_schurFlagFiniteDividedDensity_eq_fullGramCoarea
    (d : R≃Site (k+1+n) (l+1))
    (p : SchurFlagSupportedPivots (k:=k+1) (schurFlagReindexedRingSupport d))
    (hN : k+1+m=(k+1+n)*(l+1)) (z : F→ℂ) (hFin : schurFlagFiniteDividedDensity d p z≠⊤)
    (hInt : let W : ℝ := ((k+1+n:ℕ):ℝ)
      let μ := Measure.pi (fun _ : J ↦ ginibreScaledWishartLaw W (k+1) (k+1))
      let ν := Measure.pi (fun _ : J ↦ complexUnitaryHaar F)
      ∀ᵐ u : ComplexUnitary R ∂complexUnitaryHaar R,∀ v : T,
        Integrable (fun x : Ω ↦ ginibreRingRedistributedIntegrand z (schurFlagUpperOfSpectral z v)
          (ginibreRingCanonicalAmplitude d u) (ginibreRingCanonicalComplement d u) x.1 x.2 n)
          (μ.prod ν)) :
    let W := k+1+n
    let S := schurFlagReindexedRingSupport d
    let σ : ℝ≥0 := (6*(W:ℝ≥0))⁻¹
    let B (u : ComplexUnitary R) := schurFlagRingBlockMass d (schurFlagUnitaryColumns u)
    ((schurFlagFiniteDividedDensity d p z).toReal:ℂ) =
      (schurFlagReferenceVolumeFactor (W*(l+1)) (k+1):ℂ) *
        ∫ u : ComplexUnitary R,(∫ v : T,
          ((schurFlagRowConstraintDensity S p σ (schurFlagUnitaryColumns u)
            (schurFlagUpperOfSpectral z v)).toReal:ℂ) *
            ginibreSchurGramSoftRetainedMoment z 0 ∅ n (fun _ ↦ 1) (B u) v) ∂complexUnitaryHaar R := by
  classical
  intro W S σ B
  let g (x : ComplexUnitary R×T) := ginibreSchurGramSoftRetainedMoment z 0 ∅ n (fun _ ↦ 1) (B x.1) x.2
  let ρ (x : ComplexUnitary R×T) := schurFlagRowConstraintDensity S p σ (schurFlagUnitaryColumns x.1)
    (schurFlagUpperOfSpectral z x.2)
  let D (x : ComplexUnitary R×T) := schurFlagHaarDetMoment S p σ x.1 z x.2
  have hW : 0<W := by unfold W; omega
  have hg : Measurable g :=
    (measurable_ginibreSchurGramSoftRetainedMoment z 0 ∅ n (fun _ : U ↦ 1) measurable_const).comp
      (((measurable_schurFlagRingBlockMass_field d).comp
        ((continuous_subtype_val.matrix_submatrix id Sum.inl).measurable.comp measurable_fst)).prodMk measurable_snd)
  have hAE : ∀ᵐ u : ComplexUnitary R ∂complexUnitaryHaar R,∀ v : T, ((D (u,v)).toReal:ℂ)=g (u,v) := by
    filter_upwards [ae_schurFlagRingBlockMass_posDef d hW (Nat.le_add_right (k+1) n),
      ae_haarFlag_rowPivots_ne_zero (schurFlagSupportedPivotEmbedding S p),hInt] with u hM hP hI
    intro v
    exact coe_toReal_schurFlagHaarDetMoment_eq_fullGram d p u hM hP z v (hI v)
  have hMeas : Measurable (fun x : ComplexUnitary R×T ↦ ((D x).toReal:ℂ)) :=
    Complex.measurable_ofReal.comp
      ((measurable_schurFlagHaarDetMoment S p σ).comp
        ((measurable_fst.prodMk measurable_const).prodMk measurable_snd)).ennreal_toReal
  have hA : ∀ᵐ x ∂(complexUnitaryHaar R).prod (volume:Measure T), ((D x).toReal:ℂ)=g x :=
    (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun hMeas hg)).mpr
      (hAE.mono fun u hu ↦ ae_of_all (volume:Measure T) hu)
  have hZero : (∫⁻ x,ρ x*‖((D x).toReal:ℂ)-g x‖ₑ ∂(complexUnitaryHaar R).prod volume)=0 := by
    rw [← lintegral_zero]
    apply lintegral_congr_ae
    filter_upwards [hA] with x hx
    rw [hx,sub_self,enorm_zero,mul_zero]
  have h := (enorm_schurFlagFiniteDividedDensity_sub_signed_le d p hW hN z hFin g hg
    (show _ ≠ ⊤ by rw [hZero]; exact ENNReal.zero_ne_top)).2
  dsimp only at h
  rw [hZero,mul_zero,nonpos_iff_eq_zero,enorm_eq_zero,sub_eq_zero] at h
  exact h

set_option maxHeartbeats 2800000 in
theorem coe_toReal_schurFlagFiniteDividedDensity_eq_fullTangentCoarea
    (d : R≃Site (k+1+n) (l+1))
    (p : SchurFlagSupportedPivots (k:=k+1) (schurFlagReindexedRingSupport d))
    (hN : k+1+m=(k+1+n)*(l+1)) (hL : 3≤l+1) {q δ : ℝ}
    (hq : 0≤q) (hδ : 0<δ) (hδ' : δ≤1) (hBulk : q≤1-δ)
    (z : F→ℂ) (hFin : schurFlagFiniteDividedDensity d p z≠⊤)
    (hν₀ : ginibreFrameTrueTangentMeasure k l (k+1+n) q univ≠0)
    (hν₁ : ginibreFrameTrueTangentMeasure k l (k+1+n) q univ≠⊤)
    (hInt : let W : ℝ := ((k+1+n:ℕ):ℝ)
      let μ := Measure.pi (fun _ : J ↦ ginibreScaledWishartLaw W (k+1) (k+1))
      let ν := Measure.pi (fun _ : J ↦ complexUnitaryHaar F)
      ∀ᵐ u : ComplexUnitary R ∂complexUnitaryHaar R,∀ v : T,
        Integrable (fun x : Ω ↦ ginibreRingRedistributedIntegrand z (schurFlagUpperOfSpectral z v)
          (ginibreRingCanonicalAmplitude d u) (ginibreRingCanonicalComplement d u) x.1 x.2 n)
          (μ.prod ν)) :
    let W := k+1+n
    let N := W*(l+1)
    let K := (complexWishartDensityConstant (k+1) n)^(l+1)*
      (complexWishartDensityConstant (k+1) (N-(k+1)))⁻¹
    let P := ginibrePositiveFramePartition (k:=k+1) (n:=l) W q
    let ν := ginibreFrameNormalizedTrueTangentMeasure k l W q
    let c : ℝ := schurFlagReferenceVolumeFactor N (k+1)*(((W:ℝ)/Real.pi)^((k+1)*N)*K.toReal)*
      Real.exp (-(W:ℝ)*q*(k+1:ℝ)*(l+1:ℝ))*P.toReal
    ((schurFlagFiniteDividedDensity d p z).toReal:ℂ) = (c:ℂ)*
      ∫ x : X,ginibreSchurMassShiftedTriangularIntegral W q z
        (fun p : (J→M)×T ↦ ginibreSchurGramSoftRetainedMoment z 0 ∅ n (fun _ ↦ 1) p.1 p.2)
        (ginibreNormalizeSchurMassField (anchoredConeField (ginibreFrameClosedAnchoredReadout x))) ∂ν := by
  classical
  intro W N K P ν c
  rw [coe_toReal_schurFlagFiniteDividedDensity_eq_fullGramCoarea d p hN z hFin hInt]
  let f (p : (J→M)×T) := ginibreSchurGramSoftRetainedMoment z 0 ∅ n (fun _ ↦ 1) p.1 p.2
  have hf : Measurable f := measurable_ginibreSchurGramSoftRetainedMoment z 0 ∅ n (fun _ : U ↦ 1) measurable_const
  have hW : 0<W := by unfold W; omega
  have hMain := integral_schurFlagHaarRowDensity_eq_simplex_for_complex_gram_test d p hW hL z f hf
  dsimp only at hMain
  change (schurFlagReferenceVolumeFactor N (k+1):ℂ) *
    (∫ u : ComplexUnitary R,(∫ v : T,
      (schurFlagRowConstraintDensity (schurFlagReindexedRingSupport d) p ((6*(W:ℝ≥0))⁻¹)
        (schurFlagUnitaryColumns u) (schurFlagUpperOfSpectral z v)).toReal •
        f (schurFlagRingBlockMass d (schurFlagUnitaryColumns u),v)) ∂complexUnitaryHaar R) = _
  rw [hMain,integral_ginibreSchurSimplex_recenter_eq_tangent k l W hq hδ hδ' hBulk hW z f hf]
  let μ₀ := ginibreFrameTrueTangentMeasure k l W q
  let Z := ginibreFrameTangentFreePartition (k+1) l q W
  have hP : P=Z*μ₀ univ := by
    unfold μ₀ ginibreFrameTrueTangentMeasure
    rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
    exact ginibrePositiveFramePartition_eq_tangentPartition_mul_closedLikelihood W hq hδ hδ' hBulk hW
  have hν : μ₀=(μ₀ univ) • ν := by
    change μ₀=(μ₀ univ) • ((μ₀ univ)⁻¹ • μ₀)
    rw [smul_smul,ENNReal.mul_inv_cancel hν₀ hν₁,one_smul]
  have hν' : ginibreFrameTrueTangentMeasure k l W q=(μ₀ univ) • ν := hν
  conv_lhs => rw [hν',integral_smul_measure]
  simp only [c,hP,K,ENNReal.toReal_mul,Complex.real_smul,Complex.ofReal_mul]
  ring

end NHBandPoisson
