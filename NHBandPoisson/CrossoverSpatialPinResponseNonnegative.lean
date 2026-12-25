module

public import NHBandPoisson.CrossoverSpatialMicroscopicHaarTestTransport
public import NHBandPoisson.CrossoverSpatialNormalizedMarkedCoarea

/-! The complex polar integral is the Gaussian conditional squared
determinant. Its real part is nonnegative almost everywhere under the
normalized frame and strict measure. -/

@[expose] public noncomputable section

open Filter Matrix MeasureTheory Set
open scoped ENNReal NNReal ComplexOrder Matrix.Norms.L2Operator BigOperators

namespace NHBandPoisson

local notation "F[" k "]" => Fin (k+1)
local notation "J[" l "]" => Fin (l+1)
local notation "M[" k "]" => Matrix F[k] F[k] ℂ
local notation "R[" k "," m "]" => F[k] ⊕ Fin m
local notation "G[" k "," l "]" => (J[l]→M[k]) × (FlagLowerEntry (k+1)→ℂ)
local notation "C[" k "," l "]" => (J[l]→HermitianMatrixCoordinates (k+1)) × (J[l]→ComplexUnitary F[k])

set_option maxHeartbeats 7600000 in
theorem integral_crossoverSpatialCanonicalRawPolarPin_nonneg_at_Haar
    {k l m p : ℕ} (d : R[k,m] ≃ Site ((k+1)+p) (l+1))
    (u : ComplexUnitary R[k,m])
    (hMass : ∀ i, (schurFlagRingBlockMass d (schurFlagUnitaryColumns u) i).PosDef)
    (hPivot : ∀ j, (schurFlagRowPivotBlock (schurFlagSupportedPivotEmbedding
      (schurFlagReindexedRingSupport d)
      (schurFlagRingPivots d (Nat.le_add_right (k+1) p))) (schurFlagUnitaryColumns u) j).det≠0)
    (ξ : F[k]→ℂ) (v : FlagLowerEntry (k+1)→ℂ) (a : J[l]→ℂ) :
    let W := (k+1)+p
    let G i := schurFlagRingBlockMass d (schurFlagUnitaryColumns u) i
    let ν := Measure.pi (fun _ : J[l] ↦ ginibreScaledWishartLaw (W:ℝ) (k+1) (k+1))
    let μ := Measure.pi (fun _ : J[l] ↦ complexUnitaryHaar F[k])
    0≤(∫ X : J[l]→M[k],∫ Y : J[l]→ComplexUnitary F[k],
        crossoverSpatialCanonicalRawPolarPin W G ξ (schurFlagUpperOfSpectral ξ v) a X Y ∂μ ∂ν) := by
  intro W G ν μ
  have hW : 0<W := by unfold W; omega
  let z (j : F[k]) := crossoverSpatialMicroscopicScale l W * ξ j
  let δ (i : J[l]) := crossoverSpatialMicroscopicScale l W * a i
  let b := schurFlagRingShiftedSpectralMatrices
    (schurFlagUpperOfSpectral z (crossoverSpatialMicroscopicScale l W • v)) δ
  let q := schurFlagRingPivots d (Nat.le_add_right (k+1) p)
  have h := (integrable_and_coe_integral_schurFlagSpatialHaarComplementDet_eq_ginibreDualityAt
    d q hW u b δ z hPivot).2
  dsimp only at h
  rw [integral_schurFlagRingSpatialGinibreDualityMatrixAt_eq_canonicalPolar d u hW hMass b δ z] at h
  rw [integral_complex_ofReal] at h
  refine (Complex.nonneg_iff.mpr ⟨?_,?_⟩).trans_eq (h.trans ?_)
  · rw [Complex.ofReal_re]
    exact integral_nonneg (fun _ ↦ Finset.prod_nonneg (fun _ _ ↦ sq_nonneg _))
  · exact (Complex.ofReal_im _).symm
  · apply integral_congr_ae
    refine .of_forall fun X ↦ integral_congr_ae (.of_forall fun Y ↦ ?_)
    exact (crossoverSpatialCanonicalRawPolarPin_eq_microscopic d u ξ v a X Y).symm

set_option maxHeartbeats 7600000 in
theorem re_integral_crossoverSpatialCanonicalRawPolarPin_nonneg_at_Haar
    {k l m p : ℕ} (d : R[k,m] ≃ Site ((k+1)+p) (l+1))
    (u : ComplexUnitary R[k,m])
    (hMass : ∀ i, (schurFlagRingBlockMass d (schurFlagUnitaryColumns u) i).PosDef)
    (hPivot : ∀ j, (schurFlagRowPivotBlock (schurFlagSupportedPivotEmbedding
      (schurFlagReindexedRingSupport d)
      (schurFlagRingPivots d (Nat.le_add_right (k+1) p))) (schurFlagUnitaryColumns u) j).det≠0)
    (ξ : F[k]→ℂ) (v : FlagLowerEntry (k+1)→ℂ) (a : J[l]→ℂ) :
    let W := (k+1)+p
    let G i := schurFlagRingBlockMass d (schurFlagUnitaryColumns u) i
    let ν := Measure.pi (fun _ : J[l] ↦ ginibreScaledWishartLaw (W:ℝ) (k+1) (k+1))
    let μ := Measure.pi (fun _ : J[l] ↦ complexUnitaryHaar F[k])
    0≤(∫ X : J[l]→M[k],∫ Y : J[l]→ComplexUnitary F[k],
        crossoverSpatialCanonicalRawPolarPin W G ξ (schurFlagUpperOfSpectral ξ v) a X Y ∂μ ∂ν).re :=
  (Complex.nonneg_iff.mp (integral_crossoverSpatialCanonicalRawPolarPin_nonneg_at_Haar
    d u hMass hPivot ξ v a)).1

theorem crossoverSpatialCenteredHaarPinNormalization_ne_zero (k l p : ℕ)
    (hMass : ginibreFrameTrueTangentMeasure k l ((k+1)+p) 0 univ ≠ 0) :
    crossoverSpatialCenteredHaarPinNormalization k l p≠0 := by
  let W := (k+1)+p
  have hW : 0<(W:ℝ) := Nat.cast_pos.mpr (by unfold W; omega)
  obtain ⟨hZ,_,_⟩ := ginibreFrameTangentFreeDensity (k:=k+1) (n:=l) (q:=0) (δ:=1)
    le_rfl zero_lt_one le_rfl (by norm_num) hW
  unfold crossoverSpatialCenteredHaarPinNormalization
  refine mul_ne_zero (ENNReal.ofReal_pos.mpr (by positivity)).ne'
    (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (pow_ne_zero _ (complexWishartDensityConstant_ne_zero _ _))
      (ENNReal.inv_ne_zero.mpr (complexWishartDensityConstant_ne_top _ _))) hZ) hMass)

set_option maxHeartbeats 12000000 in
theorem ae_integral_crossoverSpatialPinCoordinateWeight_nonneg
    {k l m p : ℕ} (hp : 0<p) (d : R[k,m] ≃ Site ((k+1)+p) (l+1)) (hL : 3≤l+1)
    (hMass₀ : ginibreFrameTrueTangentMeasure k l ((k+1)+p) 0 univ≠0)
    (hMassF : ginibreFrameTrueTangentMeasure k l ((k+1)+p) 0 univ≠⊤)
    (ξ : F[k]→ℂ) (a : J[l]→ℂ)
    (hInt : Integrable (crossoverSpatialPinCoordinateWeight k l ((k+1)+p) ξ a)
      (crossoverSpatialPinProductMeasure k l ((k+1)+p))) :
    let W := (k+1)+p
    ∀ᵐ v ∂crossoverSpatialFrameStrictMeasure k l W,
      0≤(∫ y : C[k,l],crossoverSpatialPinCoordinateWeight k l W ξ a (v.1,v.2,y)
        ∂crossoverSpatialFullRadialAngularMeasure k l W) := by
  intro W
  have hW : 0<W := by unfold W; omega
  have hWp : k+1<W := by unfold W; omega
  let Q := complexUnitaryHaar R[k,m]
  let P := crossoverSpatialCenteredHaarMeasure k l m p d
  let S := crossoverSpatialStrictMeasure k
  let ρ := crossoverSpatialFullRadialAngularMeasure k l W
  let G (u : ComplexUnitary R[k,m]) := fun i ↦ schurFlagRingBlockMass d (schurFlagUnitaryColumns u) i
  let f (v : G[k,l]) := ∫ y : C[k,l],crossoverSpatialGramCoordinateWeight k l W ξ a (v,y) ∂ρ
  let T (v : ComplexUnitary R[k,m]×(FlagLowerEntry (k+1)→ℂ)) : G[k,l] := (G v.1,v.2)
  have hf : Measurable f :=
    (measurable_crossoverSpatialGramCoordinateWeight k l W ξ a).stronglyMeasurable.integral_prod_right'.measurable
  have hSet : MeasurableSet {v | 0≤f v} := by
    simp_rw [Complex.nonneg_iff]
    exact (measurableSet_le measurable_const (Complex.continuous_re.measurable.comp hf)).inter
      (measurableSet_eq_fun measurable_const (Complex.continuous_im.measurable.comp hf))
  have hG : Measurable G := (measurable_schurFlagRingBlockMass_field d).comp
    (continuous_subtype_val.matrix_submatrix id Sum.inl).measurable
  have hT : Measurable T := hG.prodMap measurable_id
  have hAC : P ≪ Q := withDensity_absolutelyContinuous _ _
  have hPos : ∀ᵐ u ∂P, ∀ i,(G u i).PosDef := hAC.ae_le
    (ae_schurFlagRingBlockMass_posDef d hW (Nat.le_add_right (k+1) p))
  have hPiv : ∀ᵐ u ∂P, ∀ j,
      (schurFlagRowPivotBlock (schurFlagSupportedPivotEmbedding
        (schurFlagReindexedRingSupport d)
        (schurFlagRingPivots d (Nat.le_add_right (k+1) p))) (schurFlagUnitaryColumns u) j).det≠0 :=
    hAC.ae_le (ae_haarFlag_rowPivots_ne_zero _)
  have hIntegrable := ae_integrable_crossoverSpatialGramCoordinateWeight_haar
    k l m p d hL hMass₀ hMassF ξ a hInt
  have hGood : ∀ᵐ v ∂P.prod S, 0≤f (T v) := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hPos,
      Measure.quasiMeasurePreserving_fst.ae hPiv,hIntegrable] with v hv hpv hIv
    have h := integral_crossoverSpatialCanonicalGramPinWeight_eq_polar W hWp (G v.1) ξ
      (schurFlagUpperOfSpectral ξ v.2) a hIv
    dsimp only at h
    unfold f T
    change 0≤(∫ y : C[k,l],crossoverSpatialCanonicalGramPinWeight W (G v.1) ξ
      (schurFlagUpperOfSpectral ξ v.2) a (crossoverSpatialRadialRead k l y.1) y.2 ∂ρ)
    rw [h]
    let D := (ginibreTangentFourierDeterminant l 0)^Fintype.card (F[k]×F[k])
    let c := crossoverSpatialCanonicalGramGaussianPin W (G v.1) (schurFlagUpperOfSpectral ξ v.2) a
    have hD : 0<D := pow_pos (ginibreTangentFourierDeterminant_pos (q:=0) le_rfl (δ:=1)
      zero_lt_one le_rfl (by norm_num) l) _
    have hc : 0≤c := Real.exp_nonneg _
    rw [show ((ginibreTangentFourierDeterminant l 0:ℂ)^Fintype.card (F[k]×F[k])) = (D:ℂ) from
      (Complex.ofReal_pow _ _).symm,← Complex.ofReal_div,← Complex.ofReal_mul]
    refine mul_nonneg (Complex.nonneg_iff.mpr ⟨?_,(Complex.ofReal_im _).symm⟩)
      (integral_crossoverSpatialCanonicalRawPolarPin_nonneg_at_Haar d v.1 hv hpv ξ v.2 a)
    rw [Complex.ofReal_re]
    exact mul_nonneg ENNReal.toReal_nonneg (div_nonneg hc hD.le)
  have hMap : ∀ᵐ v ∂(P.prod S).map T, 0≤f v := (ae_map_iff hT.aemeasurable hSet).mpr hGood
  let n := crossoverSpatialCenteredHaarPinNormalization k l p
  have hn₀ : n≠0 := crossoverSpatialCenteredHaarPinNormalization_ne_zero k l p hMass₀
  have hnF : n≠⊤ := crossoverSpatialCenteredHaarPinNormalization_ne_top k l p hMassF
  rw [show (P.prod S).map T=_ from map_crossoverSpatialCenteredHaarStrict_eq k l m p d hL hMass₀ hMassF] at hMap
  change ∀ᵐ v ∂n • _, 0≤f v at hMap
  have hMap' := Measure.ae_smul_measure hMap n⁻¹
  rw [smul_smul,ENNReal.inv_mul_cancel hn₀ hnF,one_smul] at hMap'
  have hPre := (ae_map_iff ((measurable_crossoverSpatialFrameGram k l).prodMap measurable_id).aemeasurable hSet).mp hMap'
  filter_upwards [hPre] with v hv
  change 0≤(∫ y : C[k,l],crossoverSpatialGramCoordinateWeight k l W ξ a
    ((crossoverSpatialFrameGram k l v.1,v.2),y) ∂ρ) at hv
  simpa only [crossoverSpatialGramCoordinateWeight_eq] using hv

set_option maxHeartbeats 12000000 in
theorem ae_re_integral_crossoverSpatialPinCoordinateWeight_nonneg
    {k l m p : ℕ} (hp : 0<p) (d : R[k,m] ≃ Site ((k+1)+p) (l+1)) (hL : 3≤l+1)
    (hMass₀ : ginibreFrameTrueTangentMeasure k l ((k+1)+p) 0 univ≠0)
    (hMassF : ginibreFrameTrueTangentMeasure k l ((k+1)+p) 0 univ≠⊤)
    (ξ : F[k]→ℂ) (a : J[l]→ℂ)
    (hInt : Integrable (crossoverSpatialPinCoordinateWeight k l ((k+1)+p) ξ a)
      (crossoverSpatialPinProductMeasure k l ((k+1)+p))) :
    let W := (k+1)+p
    ∀ᵐ v ∂crossoverSpatialFrameStrictMeasure k l W,
      0≤(∫ y : C[k,l],crossoverSpatialPinCoordinateWeight k l W ξ a (v.1,v.2,y)
        ∂crossoverSpatialFullRadialAngularMeasure k l W).re :=
  (ae_integral_crossoverSpatialPinCoordinateWeight_nonneg hp d hL hMass₀ hMassF ξ a hInt).mono
    (fun _ h ↦ (Complex.nonneg_iff.mp h).1)

set_option maxHeartbeats 6500000 in
theorem crossoverSpatialDividedResponseTest_one_eq_integral_re
    {k l m p : ℕ} (hp : 0<p) (d : R[k,m] ≃ Site ((k+1)+p) (l+1)) (hL : 3≤l+1)
    (hMass₀ : ginibreFrameTrueTangentMeasure k l ((k+1)+p) 0 univ≠0)
    (hMassF : ginibreFrameTrueTangentMeasure k l ((k+1)+p) 0 univ≠⊤)
    (ξ : F[k]→ℂ) (a : J[l]→ℂ)
    (hInt : Integrable (crossoverSpatialPinCoordinateWeight k l ((k+1)+p) ξ a)
      (crossoverSpatialPinProductMeasure k l ((k+1)+p))) :
    let W := (k+1)+p
    crossoverSpatialDividedResponseTest k l W ξ a 1 =
      ENNReal.ofReal (∫ y,crossoverSpatialPinCoordinateWeight k l W ξ a y
        ∂crossoverSpatialPinProductMeasure k l W).re := by
  intro W
  let μ := crossoverSpatialFrameStrictMeasure k l W
  let ν := crossoverSpatialFullRadialAngularMeasure k l W
  let : IsFiniteMeasure (ginibreFrameNormalizedTrueTangentMeasure k l W 0) :=
    ⟨(ginibreFrameNormalizedTrueTangentMeasure_univ_le_one k l W 0).trans_lt ENNReal.one_lt_top⟩
  let : SFinite μ := by unfold μ crossoverSpatialFrameStrictMeasure; infer_instance
  let f := crossoverSpatialPinCoordinateWeight k l W ξ a
  let X := GinibreHermitianComponent (k+1) → RingIncrements (l+1)
  let S := FlagLowerEntry (k+1) → ℂ
  let e : (X×S)×C[k,l] ≃ᵐ X×(S×C[k,l]) := MeasurableEquiv.prodAssoc
  let g := f ∘ e
  have hm := measurePreserving_crossoverSpatialPinProductAssoc k l W
  have hg : Integrable g (μ.prod ν) := hm.integrable_comp_of_integrable hInt
  have hI : Integrable (fun v ↦ (∫ y,g (v,y) ∂ν).re) μ := hg.integral_prod_left.re
  have hNonneg := ae_re_integral_crossoverSpatialPinCoordinateWeight_nonneg hp d hL hMass₀ hMassF ξ a hInt
  rw [crossoverSpatialDividedResponseTest]
  change (∫⁻ v, 1*ENNReal.ofReal (∫ y,g (v,y) ∂ν).re ∂μ) = _
  simp only [one_mul]
  rw [← ofReal_integral_eq_lintegral_ofReal hI hNonneg]
  congr 1
  calc
    _ = (∫ v,∫ y,g (v,y) ∂ν ∂μ).re := integral_re hg.integral_prod_left
    _ = (∫ z,g z ∂μ.prod ν).re := congrArg Complex.re (integral_prod g hg).symm
    _ = _ := congrArg Complex.re (hm.integral_comp e.measurableEmbedding f)

set_option maxHeartbeats 5500000 in
theorem integral_crossoverSpatialPinCoordinateWeight_nonneg
    {k l m p : ℕ} (hp : 0<p) (d : R[k,m] ≃ Site ((k+1)+p) (l+1)) (hL : 3≤l+1)
    (hMass₀ : ginibreFrameTrueTangentMeasure k l ((k+1)+p) 0 univ≠0)
    (hMassF : ginibreFrameTrueTangentMeasure k l ((k+1)+p) 0 univ≠⊤)
    (ξ : F[k]→ℂ) (a : J[l]→ℂ)
    (hInt : Integrable (crossoverSpatialPinCoordinateWeight k l ((k+1)+p) ξ a)
      (crossoverSpatialPinProductMeasure k l ((k+1)+p))) :
    let W := (k+1)+p
    0≤(∫ y,crossoverSpatialPinCoordinateWeight k l W ξ a y
      ∂crossoverSpatialPinProductMeasure k l W) := by
  intro W
  let μ := crossoverSpatialFrameStrictMeasure k l W
  let ν := crossoverSpatialFullRadialAngularMeasure k l W
  let : IsFiniteMeasure (ginibreFrameNormalizedTrueTangentMeasure k l W 0) :=
    ⟨(ginibreFrameNormalizedTrueTangentMeasure_univ_le_one k l W 0).trans_lt ENNReal.one_lt_top⟩
  let : SFinite μ := by unfold μ crossoverSpatialFrameStrictMeasure; infer_instance
  let f := crossoverSpatialPinCoordinateWeight k l W ξ a
  let X := GinibreHermitianComponent (k+1) → RingIncrements (l+1)
  let S := FlagLowerEntry (k+1) → ℂ
  let e : (X×S)×C[k,l] ≃ᵐ X×(S×C[k,l]) := MeasurableEquiv.prodAssoc
  let g := f ∘ e
  have hm := measurePreserving_crossoverSpatialPinProductAssoc k l W
  have hg : Integrable g (μ.prod ν) := hm.integrable_comp_of_integrable hInt
  have hNonneg := ae_integral_crossoverSpatialPinCoordinateWeight_nonneg hp d hL hMass₀ hMassF ξ a hInt
  rw [← hm.integral_comp e.measurableEmbedding f]
  change 0≤(∫ z,g z ∂μ.prod ν)
  rw [integral_prod g hg,Complex.nonneg_iff]
  constructor
  · have hRe := integral_re hg.integral_prod_left
    change (∫ v,(∫ y,g (v,y) ∂ν).re ∂μ)=(∫ v,∫ y,g (v,y) ∂ν ∂μ).re at hRe
    rw [← hRe]
    exact integral_nonneg_of_ae (hNonneg.mono fun _ h ↦ (Complex.nonneg_iff.mp h).1)
  · have hIm := integral_im hg.integral_prod_left
    change (∫ v,(∫ y,g (v,y) ∂ν).im ∂μ)=(∫ v,∫ y,g (v,y) ∂ν ∂μ).im at hIm
    rw [← hIm]
    have hZero : (∫ v,(∫ y,g (v,y) ∂ν).im ∂μ) = ∫ _ : X×S, (0:ℝ) ∂μ :=
      integral_congr_ae (hNonneg.mono fun _ h ↦ (Complex.nonneg_iff.mp h).2.symm)
    rw [hZero,integral_zero]


end NHBandPoisson
