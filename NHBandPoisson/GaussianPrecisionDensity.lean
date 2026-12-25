module

public import NHBandPoisson.EuclideanGaussianDensity

/-! A nondegenerate centered Gaussian density is the exponential of
the quadratic form of its precision, up to its normalizing factor. -/

@[expose] public noncomputable section

open Function MeasureTheory ProbabilityTheory WithLp
open scoped BigOperators ENNReal Matrix MatrixOrder

namespace NHBandPoisson

set_option maxHeartbeats 6500000 in
theorem multivariateGaussian_zero_eq_precisionDensity {I : Type*} [Fintype I] [DecidableEq I]
    {K : Matrix I I ℝ} (hK : K.PosDef) :
    multivariateGaussian (0 : EuclideanSpace ℝ I) K =
      volume.withDensity (fun x : EuclideanSpace ℝ I ↦
        ENNReal.ofReal (((Real.sqrt K.det)⁻¹*(Real.sqrt (2*Real.pi))⁻¹^Fintype.card I)*
          Real.exp (-(x ⬝ᵥ K⁻¹ *ᵥ x)/2))) := by
  let V := EuclideanSpace ℝ I
  let A := CFC.sqrt K
  let L := Matrix.toEuclideanCLM (𝕜:=ℝ) A
  let Kc : GaussianCovarianceCone I := ⟨K,hK.posSemidef⟩
  have hAUnit : IsUnit A := (CFC.isUnit_sqrt_iff K hK.posSemidef.nonneg).mpr hK.isUnit
  have hADet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hAUnit
  have hKDet : IsUnit K.det := (Matrix.isUnit_iff_isUnit_det K).mp hK.isUnit
  have hAA : A*A = K := CFC.sqrt_mul_sqrt_self K hK.posSemidef.nonneg
  have hASym : Aᵀ = A := by
    have hA : A.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg K)
    exact Matrix.isHermitian_iff_isSymm.mp hA.isHermitian
  have hSurj : Surjective L := surjective_sampleGaussianAtCovariance (K:=Kc) hK
  have hBij : Bijective L :=
    ⟨LinearMap.injective_iff_surjective.mpr hSurj,hSurj⟩
  let e : V ≃L[ℝ] V := (LinearEquiv.ofBijective L.toLinearMap hBij).toContinuousLinearEquiv
  have hDet : L.det ≠ 0 := by
    intro hd
    exact (LinearMap.range_lt_top_of_det_eq_zero hd).ne (LinearMap.range_eq_top.mpr hSurj)
  let J := |L.det⁻¹|
  have hJ : 0 < J := abs_pos.mpr (inv_ne_zero hDet)
  let C := (Real.sqrt (2*Real.pi))⁻¹ ^ Fintype.card I
  have hC : 0 < C := by unfold C; positivity
  let g (x : V) := ENNReal.ofReal (C*Real.exp (-(x ⬝ᵥ K⁻¹ *ᵥ x)/2))
  have hg : Measurable g := by
    unfold g V dotProduct Matrix.mulVec
    fun_prop
  have hVol : MeasurePreserving e (volume : Measure V) (ENNReal.ofReal J • volume) :=
    ⟨e.continuous.measurable,Measure.map_linearMap_addHaar_eq_smul_addHaar (volume : Measure V) hDet⟩
  have hInvA : K⁻¹*A = A⁻¹ := by
    calc
      _ = (K⁻¹*A)*(A*A⁻¹) := by rw [A.mul_nonsing_inv hADet,Matrix.mul_one]
      _ = (K⁻¹*(A*A))*A⁻¹ := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hAA,K.nonsing_inv_mul hKDet,Matrix.one_mul]
  have hX (x : V) : A *ᵥ x.ofLp = (e x).ofLp := by
    change A *ᵥ x.ofLp = (L (WithLp.toLp 2 x.ofLp)).ofLp
    rw [show L (WithLp.toLp 2 x.ofLp) = WithLp.toLp 2 (A *ᵥ x.ofLp) from Matrix.toEuclideanCLM_toLp _ _]
  have hQuad (x : V) : (e x) ⬝ᵥ K⁻¹ *ᵥ (e x) = ∑ i, x i^2 := by
    rw [← hX x,Matrix.mulVec_mulVec,hInvA,
      dotProduct_comm (A *ᵥ x.ofLp),
      ← Matrix.dotProduct_transpose_mulVec A x.ofLp (A⁻¹ *ᵥ x.ofLp),
      hASym,Matrix.mulVec_mulVec,A.mul_nonsing_inv hADet,Matrix.one_mulVec]
    simp only [dotProduct,pow_two]
  have hAD : 0<A.det := ((Matrix.nonneg_iff_posSemidef.mp
    (CFC.sqrt_nonneg K)).posDef_iff_det_ne_zero.mpr hADet.ne_zero).det_pos
  have hJD : J=(Real.sqrt K.det)⁻¹ := by
    have hL : L.det=A.det := LinearMap.det_toLpLin 2 A
    have hK' : Real.sqrt K.det=A.det := by
      rw [← hAA,Matrix.det_mul,← pow_two,Real.sqrt_sq hAD.le]
    unfold J
    rw [hL,hK',abs_of_nonneg (inv_nonneg.mpr hAD.le)]
  rw [← hJD]
  change multivariateGaussian (0 : V) K =
    volume.withDensity (fun x : V ↦ ENNReal.ofReal ((J*C)*Real.exp (-(x ⬝ᵥ K⁻¹ *ᵥ x)/2)))
  rw [← map_stdGaussian_sampleGaussianAtCovariance Kc]
  change (stdGaussian V).map e = _
  rw [stdGaussian_euclidean_eq_withDensity]
  have he : (fun x : V ↦ ENNReal.ofReal (C*Real.exp (-(∑ i, x i^2)/2))) = g ∘ e := by
    funext x
    change _ = ENNReal.ofReal (C*Real.exp ( -((e x) ⬝ᵥ K⁻¹ *ᵥ (e x))/2))
    rw [hQuad]
  change (volume.withDensity (fun x : V ↦ ENNReal.ofReal (C*Real.exp (-(∑ i, x i^2)/2)))).map e = _
  rw [he,map_withDensity_comp_of_measurePreserving hVol hg,withDensity_smul_measure,
    ← withDensity_smul _ hg]
  congr 1
  funext x
  change ENNReal.ofReal J * ENNReal.ofReal (C*Real.exp (-(x ⬝ᵥ K⁻¹ *ᵥ x)/2)) = _
  rw [← ENNReal.ofReal_mul hJ.le,mul_assoc]

theorem exists_multivariateGaussian_zero_eq_precisionDensity {I : Type*} [Fintype I] [DecidableEq I]
    {K : Matrix I I ℝ} (hK : K.PosDef) :
    ∃ C > (0:ℝ), multivariateGaussian (0 : EuclideanSpace ℝ I) K =
      volume.withDensity (fun x : EuclideanSpace ℝ I ↦
        ENNReal.ofReal (C*Real.exp (-(x ⬝ᵥ K⁻¹ *ᵥ x)/2))) :=
  ⟨(Real.sqrt K.det)⁻¹*(Real.sqrt (2*Real.pi))⁻¹^Fintype.card I,
    by have h := hK.det_pos; positivity,multivariateGaussian_zero_eq_precisionDensity hK⟩

end NHBandPoisson
