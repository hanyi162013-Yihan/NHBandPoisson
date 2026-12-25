module

public import NHBandPoisson.GinibreWeightedHaarFrameIntegral
public import NHBandPoisson.SchurFlagPolarColumns

/-! Exact Haar-to-simplex transport for arbitrary measurable functions
of the normalized block Gram field. -/

@[expose] public noncomputable section

open Filter Matrix MeasureTheory Set
open scoped MatrixOrder Matrix.Norms.L2Operator NNReal ENNReal ComplexOrder BigOperators

namespace NHBandPoisson

variable {k l m : ℕ}
local notation "J" => Fin (l+1)
local notation "F" => Fin k
local notation "R" => F⊕Fin m
local notation "M" => Matrix F F ℂ
local notation "V" => Matrix R F ℂ
local notation "X" => HermitianMatrixCoordinates k

def ginibreNormalizeSchurMassField (A : J→M) : J→M :=
  let S := CFC.sqrt (∑ i,A i)
  fun i ↦ S⁻¹*A i*S⁻¹

theorem measurable_ginibreNormalizeSchurMassField :
    Measurable (ginibreNormalizeSchurMassField (k:=k) (l:=l)) := by
  have hSum : Measurable (fun A : J→M ↦ ∑ i,A i) :=
    Finset.measurable_fun_sum _ (fun i _ ↦ measurable_pi_apply i)
  have hInv : Measurable (fun A : M ↦ A⁻¹) :=
    ginibreMeasurable_matrix_inv_of_continuous continuous_id
  have hS := hInv.comp (CFC.measurable_sqrt.comp hSum)
  exact measurable_pi_iff.mpr (fun i ↦ ginibreMeasurable_matrix_mul
    (ginibreMeasurable_matrix_mul hS (measurable_pi_apply i)) hS)

theorem ginibreNormalizeSchurMassField_of_sum_eq_one (A : J→M) (hA : (∑ i,A i)=1) :
    ginibreNormalizeSchurMassField A=A := by
  have hI : (1:M)⁻¹=1 := Matrix.inv_eq_left_inv (by simp)
  funext i
  simp only [ginibreNormalizeSchurMassField,hA,CFC.sqrt_one,hI,Matrix.one_mul,Matrix.mul_one]

theorem ginibreNormalizeSchurMassField_congruence_of_sum_eq_one
    (A : J→M) (hA : (∑ i,A i)=1) {T : M} (hT : T.PosDef) :
    ginibreNormalizeSchurMassField (fun i ↦ T*A i*Tᴴ)=A := by
  have hSum : (∑ i,T*A i*Tᴴ)=T*T := by
    rw [← Matrix.sum_mul,← Matrix.mul_sum,hA,Matrix.mul_one,hT.isHermitian]
  have hU := (Matrix.isUnit_iff_isUnit_det T).mp hT.isUnit
  funext i
  unfold ginibreNormalizeSchurMassField
  dsimp only
  rw [hSum,CFC.sqrt_mul_self T hT.posSemidef.nonneg,hT.isHermitian]
  calc
    _ = (T⁻¹*T)*A i*(T*T⁻¹) := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [Matrix.nonsing_inv_mul _ hU,Matrix.mul_nonsing_inv _ hU,
      Matrix.one_mul,Matrix.mul_one]

set_option maxHeartbeats 4300000 in
theorem lintegral_schurFlagHaarCovarianceReciprocal_eq_simplex_for_gram_test
    (p : ℕ) (d : R≃Site (k+p) (l+1)) (hL : 3≤l+1)
    (g : (J→M)→ℝ≥0∞) (hg : Measurable g) :
    let W := k+p
    let N := W*(l+1)
    let C := (complexWishartDensityConstant k p)^(l+1)*
      (complexWishartDensityConstant k (N-k))⁻¹
    (∫⁻ u,schurFlagHaarCovarianceReciprocal d u*
      g (fun i ↦ schurFlagRingBlockMass d (schurFlagUnitaryColumns u) i)
        ∂complexUnitaryHaar R)=
      C*ginibreConeSimplexPartition (fun A ↦ schurFlagConeActionWeight W A*g A) := by
  intro W N C
  let B (v : V) (i : J) := schurFlagRingBlockMass d v i
  let f (v : V) := schurFlagGaussianCovarianceReciprocal d v*g (B v)
  let μ := circularGaussianRowArrayLaw R F (1/2)
  have hf : Measurable f := (measurable_schurFlagGaussianCovarianceReciprocal d).mul
    (hg.comp (measurable_schurFlagRingBlockMass_field d))
  have hHaar : (∫⁻ u,schurFlagHaarCovarianceReciprocal d u*g (B (schurFlagUnitaryColumns u))
      ∂complexUnitaryHaar R)=(∫⁻ v,f (schurFlagPolarColumns v) ∂μ) := by
    rw [lintegral_gaussianColumns_polar_eq_haarFlag (by norm_num : (1/2:ℝ≥0)≠0) f hf]
    apply lintegral_congr
    intro u
    unfold f schurFlagGaussianCovarianceReciprocal schurFlagHaarCovarianceReciprocal
    rw [schurFlagUnitaryColumns_gram,Matrix.det_one,Complex.one_re,one_pow,one_div]
  let F₀ (A : J→M) := schurFlagWishartCovarianceReciprocal W A*
    g (ginibreNormalizeSchurMassField A)
  have hF₀ : Measurable F₀ :=
    (measurable_schurFlagWishartCovarianceReciprocal W (l+1) k).mul
      (hg.comp measurable_ginibreNormalizeSchurMassField)
  have hPolar : ∀ᵐ v : V ∂μ,f (schurFlagPolarColumns v)=F₀ (B v) := by
    filter_upwards [ae_gaussianColumns_gram_det_ne_zero (k:=k) (m:=m) (by norm_num : (1/2:ℝ≥0)≠0)]
      with v hv
    let G := vᴴ*v
    let T := CFC.sqrt G
    have hG : G.PosSemidef := Matrix.posSemidef_conjTranspose_mul_self v
    have hSq : T*T=G := CFC.sqrt_mul_sqrt_self G hG.nonneg
    have hT : IsUnit T.det := by
      have h := isUnit_iff_ne_zero.mpr hv
      change IsUnit G.det at h
      rw [← hSq,Matrix.det_mul] at h
      exact isUnit_of_mul_isUnit_left h
    have hInv := Matrix.isUnit_det_of_left_inverse (Matrix.mul_nonsing_inv T hT)
    have hHerm : (T⁻¹)ᴴ=T⁻¹ := by
      rw [Matrix.conjTranspose_nonsing_inv]
      exact congrArg (fun U : M ↦ U⁻¹) (CFC.sqrt_nonneg G).isSelfAdjoint
    have hB : B (schurFlagPolarColumns v)=ginibreNormalizeSchurMassField (B v) := by
      funext i
      unfold B schurFlagPolarColumns ginibreNormalizeSchurMassField
      rw [sum_schurFlagRingBlockMass d,schurFlagRingBlockMass_mul_right]
      change (T⁻¹)ᴴ*schurFlagRingBlockMass d v i*T⁻¹=T⁻¹*schurFlagRingBlockMass d v i*T⁻¹
      rw [hHerm]
    unfold f F₀
    rw [hB]
    change schurFlagGaussianCovarianceReciprocal d (v*T⁻¹)*_ = _
    rw [schurFlagGaussianCovarianceReciprocal_mul_right d v T⁻¹ hInv.ne_zero,
      schurFlagGaussianCovarianceReciprocal_eq_wishart hL d]
  rw [hHaar,lintegral_congr_ae hPolar]
  rw [(measurePreserving_schurFlagGaussianBlockMasses d).lintegral_comp hF₀,
    lintegral_complexWishart_field_eq_weighted_cone (l+1) k p F₀ hF₀]
  let ν := Measure.pi (fun _ : J ↦ hermitianConeMeasure k)
  let S (xs : J→X) := fun i ↦ hermitianMatrixOfCoordinates (xs i)
  let H (A : J→M) := schurFlagConeActionWeight W A*g (ginibreNormalizeSchurMassField A)
  let D := (complexWishartDensityConstant k p)^(l+1)
  have hD : D≠⊤ := ENNReal.pow_ne_top (complexWishartDensityConstant_ne_top _ _)
  have hHm : Measurable H := (measurable_schurFlagConeActionWeight W).mul
    (hg.comp measurable_ginibreNormalizeSchurMassField)
  have hPoint : ∀ᵐ xs : J→X ∂ν,
      (∏ i,complexWishartDensityConstant k p*complexWishartConeWeight W (S xs i))*F₀ (S xs) =
        D*(complexWishartConeWeight N (∑ i,S xs i)*H (S xs)) := by
    filter_upwards [ae_hermitianConeMeasure_pi_posDef (l+1) k] with xs hx
    unfold F₀ H D
    rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin,
      mul_assoc,← mul_assoc (∏ i,complexWishartConeWeight W (S xs i)),
      schurFlagWishartCovarianceReciprocal_mul_coneWeights W _ hx]
    ac_rfl
  have hCong (T : M) (hT : T.PosDef) (A : J→M)
      (hA : ∀ i,(A i).PosDef) (hSum : (∑ i,A i)=1) :
      H (fun i ↦ T*A i*Tᴴ)=H A := by
    unfold H
    rw [schurFlagConeActionWeight_congruence hT W A hA,
      ginibreNormalizeSchurMassField_congruence_of_sum_eq_one A hSum hT,
      ginibreNormalizeSchurMassField_of_sum_eq_one A hSum]
  have hPart : ginibreConeSimplexPartition H=
      ginibreConeSimplexPartition (fun A ↦ schurFlagConeActionWeight W A*g A) := by
    unfold ginibreConeSimplexPartition
    apply lintegral_congr
    intro y
    let u := hermitianMatrixReadout (1:M)
    let A (i : J) := hermitianMatrixOfCoordinates (ginibreConeSumSlice u y i)
    let Q := hermitianMatrixOfCoordinatesLinear k
    have hS : (∑ i,A i)=1 := by
      change (∑ i,Q (ginibreConeSumSlice u y i))=1
      rw [← _root_.map_sum Q,sum_ginibreConeSumSlice]
      exact hermitianMatrixOfCoordinates_readout _ isHermitian_one
    unfold ginibreConeTupleDensity H
    change _*(schurFlagConeActionWeight W A*g (ginibreNormalizeSchurMassField A))=
      _*(schurFlagConeActionWeight W A*g A)
    rw [ginibreNormalizeSchurMassField_of_sum_eq_one A hS]
  rw [lintegral_congr_ae hPoint,lintegral_const_mul' _ _ hD,
    lintegral_ginibreConeSimplex_disintegration_of_normalized_congruence N hHm hCong,hPart]
  have hN : k≤N := (Nat.le_add_right k p).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  have hMass := lintegral_complexWishartConeWeight_eq_inv k (N-k)
  rw [Nat.add_sub_of_le hN] at hMass
  rw [hMass]
  unfold C
  rw [mul_assoc]

end NHBandPoisson
