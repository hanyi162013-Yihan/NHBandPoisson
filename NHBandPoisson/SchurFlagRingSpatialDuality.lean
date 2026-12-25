module

public import NHBandPoisson.SchurFlagRingSpatialHaarCoarea
public import NHBandPoisson.SchurFlagRingDuality
public import NHBandPoisson.CrossoverArcSpatialMeanBlocks
public import NHBandPoisson.CircularGaussianMixedPolynomial

/-! The spatial Schur regression has the same Gaussian covariance
channels as the original band. Its deterministic mean carries the
spatial row targets and the diagonal potential. -/

@[expose] public noncomputable section

open Matrix MeasureTheory
open scoped Matrix.Norms.Elementwise ComplexConjugate ComplexOrder NNReal ENNReal BigOperators

namespace NHBandPoisson

variable {W L k m : ℕ}
local notation "R" => Fin k ⊕ Fin m
local notation "M" => Matrix (Fin m) (Fin m) ℂ
local notation "V" => Matrix R (Fin k) ℂ
local notation "A" => Matrix (Fin k) (Fin k) ℂ
local notation "H" => Matrix R R ℂ
local notation "J" => Fin L
local notation "Z" => Fin k → ℂ
local notation "U" => ComplexUnitary R

section BlockRegression

variable (S : (Fin k ⊕ Fin m) → (Fin k ⊕ Fin m) → Prop) [DecidableRel S]
variable (q : SchurFlagSupportedPivots (k := k) S)

private theorem schurFlagSpatialRegressionMatrix_ambient (Q : V) (C : V) (B : A) (r : R)
    (hC : C r = (Q * B) r) (x : H) :
    schurFlagSpatialRegressionMatrix S q Q C (schurFlagSplitAmbientNoise S q x) r =
      schurFlagSplitRowsMatrix S q (schurFlagIntrinsicRegressionMap S q (Q, B)
        (schurFlagSplitAmbientNoise S q x)) r := by
  unfold schurFlagSpatialRegressionMatrix
  simp only [schurFlagSplitRowsMatrix_eq_rowInsertion]
  simp only [schurFlagSpatialRegressionRows, schurFlagIntrinsicRegressionMap, hC]

theorem schurFlagSpatialRegressionMatrix_eq_blockMean_add_zeroRegression
    (b : R → J) (P : J → H) (hP : ∀ r, schurFlagRowSupportProjection S r = P (b r))
    (Q : V) (a : J → A) (x : H) :
    let C : V := fun r ↦ (Q * a (b r)) r
    let E := schurFlagBlockProjection b
    let G := ginibreSpatialProjectedFlagMean E P Q (1 : H) 1 a 0
    let y := schurFlagSplitAmbientNoise S q x
    schurFlagSpatialRegressionMatrix S q Q C y = G + schurFlagSpatialRegressionMatrix S q Q 0 y := by
  intro C E G y
  have hRow (r : R) : G r = (Q * a (b r)) r ᵥ*
      ((flagConstraintCovariance (P (b r)) Q)⁻¹ * Qᴴ * P (b r)) := by
    funext j
    let N (i : J) := (Q * a i) * ((flagConstraintCovariance (P i) Q)⁻¹ * Qᴴ * P i)
    have hDiag (i : J) : (E i * (Q * a i) * ((flagConstraintCovariance (P i) Q)⁻¹ * Qᴴ * P i)) r j =
        if b r = i then N i r j else 0 := by
      rw [Matrix.mul_assoc]
      unfold E schurFlagBlockProjection
      rw [Matrix.diagonal_mul]
      split_ifs <;> simp [N]
    simp only [G, ginibreSpatialProjectedFlagMean, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one,
      sub_zero, Matrix.sum_apply, hDiag, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rfl
  ext r j
  have hs := schurFlagSpatialRegressionMatrix_ambient S q Q C (a (b r)) r rfl x
  have h0 := schurFlagSpatialRegressionMatrix_ambient S q Q 0 0 r (by rw [Matrix.mul_zero]) x
  change (schurFlagSpatialRegressionMatrix S q Q C y) r j =
    G r j + (schurFlagSpatialRegressionMatrix S q Q 0 y) r j
  rw [congrFun hs j, congrFun h0 j,
    congrFun (schurFlagSplitRowsMatrix_intrinsicRegression_ambient S q Q (a (b r)) x r) j,
    congrFun (schurFlagSplitRowsMatrix_intrinsicRegression_ambient S q Q 0 x r) j,
    hRow, hP, Matrix.mul_zero, show (0 : V) r = (0 : Fin k → ℂ) from rfl, Matrix.zero_vecMul]
  simp only [Pi.add_apply, Pi.zero_apply, add_zero, add_comm]

end BlockRegression

def schurFlagRingSpatialGinibreDualityMatrixAt (d : R ≃ Site W L) (u : U)
    (a : J → A) (δ : J → ℂ) (z : Z) (ξ : J × (Fin k × Fin k) → ℂ) :
    Matrix (GinibreDualityFlavorIndex m k) (GinibreDualityFlavorIndex m k) ℂ :=
  let Q := schurFlagUnitaryColumns u
  let U₀ := schurFlagComplementColumns u
  let b (r : R) := (d r).1
  let E := schurFlagBlockProjection b
  let P := schurFlagRingNormalizedProjection d
  let D := ginibreSpatialProjectedFlagMean E P Q U₀ U₀ a (Matrix.diagonal (fun r ↦ -δ (b r)))
  ginibreDualityFlavorCovarianceMatrix D z (fun i ↦ U₀ᴴ * E i * U₀)
    (fun i ↦ flagComplementCovariance (P i) Q U₀) ξ

private theorem integrable_gaussianAffineMatrix_det {I : Type*} [Fintype I] {r : ℕ}
    (D : Matrix (Fin r) (Fin r) ℂ) (B C : I → Matrix (Fin r) (Fin r) ℂ) (σ : I → ℝ≥0) :
    Integrable (fun x : I → ℂ ↦ (gaussianAffineMatrix D B C x).det)
      (Measure.pi (fun i ↦ circularGaussian (σ i))) := by
  let P : Matrix (Fin r) (Fin r) (MvPolynomial (Bool × I) ℂ) := Matrix.of fun a b ↦
    MvPolynomial.C (D a b) + ∑ i,
      (MvPolynomial.X (true, i) * MvPolynomial.C (B i a b) +
        MvPolynomial.X (false, i) * MvPolynomial.C (C i a b))
  refine (integrable_circularGaussianMixedPolynomial σ (Equiv.refl I) P.det).congr ?_
  refine Filter.Eventually.of_forall fun x ↦ ?_
  change MvPolynomial.eval (circularGaussianMixedCoordinates (Equiv.refl I) x) P.det = _
  rw [RingHom.map_det]
  congr 1
  ext a b
  change MvPolynomial.eval (circularGaussianMixedCoordinates (Equiv.refl I) x) (P a b) = _
  simp only [P, Matrix.of_apply, map_add, map_sum, map_mul, MvPolynomial.eval_C,
    MvPolynomial.eval_X, circularGaussianMixedCoordinates, Equiv.refl_apply, Bool.false_eq_true, ite_false,
    ite_true, gaussianAffineMatrix, Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]

set_option maxHeartbeats 3400000 in
theorem integrable_and_coe_integral_schurFlagSpatialHaarComplementDet_eq_ginibreDualityAt
    (d : R ≃ Site W L) (q : SchurFlagSupportedPivots (k := k) (schurFlagReindexedRingSupport d))
    (hW : 0 < W) (u : U) (a : J → A) (δ : J → ℂ) (z : Z)
    (hV : ∀ r, (schurFlagRowPivotBlock (schurFlagSupportedPivotEmbedding
      (schurFlagReindexedRingSupport d) q) (schurFlagUnitaryColumns u) r).det ≠ 0) :
    let S := schurFlagReindexedRingSupport d
    let Q := schurFlagUnitaryColumns u
    let U₀ := schurFlagComplementColumns u
    let C := schurFlagRingSpatialRowTargets d Q a
    let Δ := Matrix.diagonal (fun r : R ↦ δ (d r).1)
    let F (x : SchurFlagSplitRows S q) := ∏ j : Fin k,
      ‖(U₀ᴴ * (schurFlagSpatialRegressionMatrix S q Q C x + Δ) * U₀ - z j • (1 : M)).det‖ ^ 2
    Integrable F (schurFlagRegressionSampleLaw S q (6 * (W : ℝ≥0))⁻¹) ∧
    (∫ x, (F x : ℂ) ∂schurFlagRegressionSampleLaw S q (6 * (W : ℝ≥0))⁻¹) =
      ∫ ξ : J × (Fin k × Fin k) → ℂ, (schurFlagRingSpatialGinibreDualityMatrixAt d u a δ z ξ).det
        ∂Measure.pi (fun _ : J × (Fin k × Fin k) ↦ circularGaussian (2 * (W : ℝ≥0))⁻¹) := by
  intro S Q U₀ C Δ F
  let Y := SchurFlagSplitRows S q
  let b (r : R) := (d r).1
  let E := schurFlagBlockProjection b
  let P := schurFlagRingActiveProjection d
  let P₀ := schurFlagRingNormalizedProjection d
  let G := ginibreSpatialProjectedFlagMean E P Q (1 : H) 1 a 0
  let D := U₀ᴴ * (G + Δ) * U₀
  let c := (Real.sqrt 3)⁻¹
  let σ : ℝ≥0 := (2 * (W : ℝ≥0))⁻¹
  let τ : ℝ≥0 := (6 * (W : ℝ≥0))⁻¹
  let μ := schurFlagRegressionSampleLaw S q τ
  let left := schurFlagLeftNoiseChannel b U₀
  let right := schurFlagRightNoiseChannel P Q U₀ c
  have hc : c ^ 2 = 1 / 3 := by
    unfold c
    rw [inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    norm_num
  have hVariance : (show ℝ≥0 from ⟨c ^ 2, sq_nonneg c⟩) * σ = τ := by
    apply NNReal.eq
    change c ^ 2 * ((2 : ℝ) * (W : ℝ))⁻¹ = ((6 : ℝ) * (W : ℝ))⁻¹
    rw [hc]
    have hW' : (W : ℝ) ≠ 0 := by exact_mod_cast hW.ne'
    field_simp
    norm_num
  have hGauss := measurePreserving_schurFlagSplitBandGaussian S q b c σ
  rw [hVariance] at hGauss
  have hMeasF : Measurable F := by
    unfold F
    apply Finset.measurable_prod
    intro j _
    let X (x : Y) := schurFlagSpatialRegressionMatrix S q Q C x + Δ
    have hX : Measurable X := (continuous_id.add continuous_const).measurable.comp
      (measurable_schurFlagSpatialRegressionMatrix S q Q C)
    have hDet : Continuous (fun X : H ↦ ‖(U₀ᴴ * X * U₀ - z j • (1 : M)).det‖ ^ 2) :=
      ((((continuous_const.matrix_mul continuous_id).matrix_mul continuous_const).sub
        continuous_const).matrix_det.norm).pow _
    exact hDet.measurable.comp hX
  have hP (r : R) : schurFlagRowSupportProjection S r = P (b r) := by
    change schurFlagRowSupportProjection S r = schurFlagRingActiveProjection d (b r)
    rw [schurFlagRingActiveProjection_diagonal]
    rfl
  have hCov (i : J) : (flagConstraintCovariance (P i) Q).PosDef :=
    schurFlagRingRawBlockCovariance_posDef d q hW Q hV i
  have hE := ginibreDualityGram_schurFlagLeftNoiseChannel b U₀
  have hB (i : J) := ginibreDualityGram_schurFlagRightNoiseChannel P Q U₀ i c
    (by rw [← pow_two, hc]) (schurFlagRingActiveProjection_posSemidef d i)
    (schurFlagRingActiveProjection_mul_self d i) (hCov i)
  have hMean : G = ginibreSpatialProjectedFlagMean E P₀ Q (1 : H) 1 a 0 := by
    unfold G ginibreSpatialProjectedFlagMean
    simp only [Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one, sub_zero]
    apply Finset.sum_congr rfl
    intro i _
    have hInv := flagConstraintCovariance_inv_oneThird (P i) Q (hCov i)
    change E i * (Q * a i) * ((flagConstraintCovariance (P i) Q)⁻¹ * Qᴴ * P i) =
      E i * (Q * a i) * ((flagConstraintCovariance ((1 / 3 : ℂ) • P i) Q)⁻¹ * Qᴴ * ((1 / 3 : ℂ) • P i))
    simp only [hInv, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    norm_num
  have hD : D = ginibreSpatialProjectedFlagMean E P₀ Q U₀ U₀ a
      (Matrix.diagonal (fun r : R ↦ -δ (b r))) := by
    have hNeg : Matrix.diagonal (fun r : R ↦ -δ (b r)) = -Δ := by
      unfold Δ b
      exact (Matrix.diagonal_neg (fun r : R ↦ δ (d r).1)).symm
    unfold D
    rw [hNeg, hMean]
    simp only [ginibreSpatialProjectedFlagMean, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one,
      sub_zero, sub_neg_eq_add, Matrix.mul_assoc]
  have hDual (ξ : J × (Fin k × Fin k) → ℂ) : ginibreDualityFlavorMatrix D z left right ξ =
      schurFlagRingSpatialGinibreDualityMatrixAt d u a δ z ξ := by
    unfold left right ginibreDualityFlavorMatrix schurFlagRingSpatialGinibreDualityMatrixAt
    simp only [hD, hE, hB]
    rfl
  have hRows (g : J × (R × R) → ℂ) :
      let x := schurFlagBandGaussianArray b c g
      let y := schurFlagSplitAmbientNoise S q x
      U₀ᴴ * (schurFlagSpatialRegressionMatrix S q Q C y + Δ) * U₀ =
        D + ginibreDualitySpatialNoise left right g := by
    intro x y
    have hReg := schurFlagSpatialRegressionMatrix_eq_blockMean_add_zeroRegression S q b P hP Q a x
    change schurFlagSpatialRegressionMatrix S q Q C y = G + schurFlagSpatialRegressionMatrix S q Q 0 y at hReg
    have hZero := schurFlagSpatialRegressionRows_const_target S q Q (0 : A) y
    rw [Matrix.mul_zero] at hZero
    have hNoise := schurFlagComplement_intrinsicRegression_eq_rankOneNoise S q b P hP Q U₀ 0 c g
    rw [← hZero] at hNoise
    simp only [schurFlagBlockRegressionMean, Matrix.mul_zero, Matrix.zero_mul, Finset.sum_const_zero,
      zero_add] at hNoise
    have hZero' : U₀ᴴ * schurFlagSpatialRegressionMatrix S q Q 0 y * U₀ =
        ginibreDualitySpatialNoise left right g := hNoise
    rw [hReg]
    simp only [D, Matrix.mul_add, Matrix.add_mul, hZero']
    abel
  have hF (g : J × (R × R) → ℂ) :
      F (schurFlagSplitAmbientNoise S q (schurFlagBandGaussianArray b c g)) =
        ∏ j : Fin k, ‖(D + ginibreDualitySpatialNoise left right g - z j • (1 : M)).det‖ ^ 2 := by
    unfold F
    rw [hRows]
  let e := ginibreDualityFlavorEquiv m k
  let B₀ := (ginibreDualityFlavorDiagonal D z).submatrix e e
  let L₀ := gaussianPrimalFirstChannel (ginibreDualityFirstRow (k := k) left) (ginibreDualitySecondCol right)
  let R₀ := gaussianPrimalSecondChannel (ginibreDualitySecondRow (k := k) right) (ginibreDualityFirstCol left)
  have hPrimal (g : J × (R × R) → ℂ) : (gaussianAffineMatrix B₀ L₀ R₀ g).det =
      ((∏ j : Fin k, ‖(D + ginibreDualitySpatialNoise left right g - z j • (1 : M)).det‖ ^ 2 : ℝ) : ℂ) := by
    unfold B₀ L₀ R₀ e
    rw [ginibreDualityPrimalChannels_eq D z left right g, Matrix.det_submatrix_equiv_self,
      det_ginibreDualityFlavorDiagonal]
  have hRaw := integrable_gaussianAffineMatrix_det B₀ L₀ R₀ (fun _ ↦ σ)
  simp_rw [hPrimal, ← hF] at hRaw
  have hMeasC : Measurable (fun x : Y ↦ (F x : ℂ)) := Complex.continuous_ofReal.measurable.comp hMeasF
  have hIntC : Integrable (fun x : Y ↦ (F x : ℂ)) μ := by
    unfold μ
    rw [← hGauss.map_eq]
    exact (integrable_map_measure hMeasC.aestronglyMeasurable hGauss.measurable.aemeasurable).mpr hRaw
  have hInt : Integrable F μ := by
    change Integrable (fun x : Y ↦ ((F x : ℂ)).re) μ
    exact Complex.reCLM.integrable_comp hIntC
  have hDet := integral_ginibreFiniteGaussianDuality D z (fun _ : J ↦ σ) left right
  simp_rw [hDual] at hDet
  refine ⟨hInt, ?_⟩
  change (∫ x, (F x : ℂ) ∂μ) = _
  unfold μ
  have hMap := integral_map (μ := Measure.pi (fun _ : J × (R × R) ↦ circularGaussian σ))
    (f := fun x : Y ↦ (F x : ℂ)) hGauss.measurable.aemeasurable
    (Complex.continuous_ofReal.measurable.comp hMeasF).aestronglyMeasurable
  rw [← hGauss.map_eq, hMap]
  simp_rw [Function.comp_apply, hF]
  exact hDet

theorem lintegral_schurFlagSpatialHaarComplementDet_eq_ginibreDualityAt
    (d : R ≃ Site W L) (q : SchurFlagSupportedPivots (k := k) (schurFlagReindexedRingSupport d))
    (hW : 0 < W) (u : U) (a : J → A) (δ : J → ℂ) (z : Z)
    (hV : ∀ r, (schurFlagRowPivotBlock (schurFlagSupportedPivotEmbedding
      (schurFlagReindexedRingSupport d) q) (schurFlagUnitaryColumns u) r).det ≠ 0) :
    let S := schurFlagReindexedRingSupport d
    let Q := schurFlagUnitaryColumns u
    let C := schurFlagRingSpatialRowTargets d Q a
    let Δ := Matrix.diagonal (fun r : R ↦ δ (d r).1)
    (∫⁻ x, schurFlagUnitaryComplementDetWeight u z (schurFlagSpatialRegressionMatrix S q Q C x + Δ)
      ∂schurFlagRegressionSampleLaw S q (6 * (W : ℝ≥0))⁻¹) =
      ENNReal.ofReal (∫ ξ : J × (Fin k × Fin k) → ℂ, (schurFlagRingSpatialGinibreDualityMatrixAt d u a δ z ξ).det
        ∂Measure.pi (fun _ : J × (Fin k × Fin k) ↦ circularGaussian (2 * (W : ℝ≥0))⁻¹)).re := by
  intro S Q C Δ
  let U₀ := schurFlagComplementColumns u
  let F (x : SchurFlagSplitRows S q) := ∏ j : Fin k,
    ‖(U₀ᴴ * (schurFlagSpatialRegressionMatrix S q Q C x + Δ) * U₀ - z j • (1 : M)).det‖ ^ 2
  have hF (x : SchurFlagSplitRows S q) : schurFlagUnitaryComplementDetWeight u z
      (schurFlagSpatialRegressionMatrix S q Q C x + Δ) = ENNReal.ofReal (F x) := by
    unfold schurFlagUnitaryComplementDetWeight F U₀
    simp only [schurFlagComplementColumns_compress]
  obtain ⟨hInt, hDual⟩ := integrable_and_coe_integral_schurFlagSpatialHaarComplementDet_eq_ginibreDualityAt
    d q hW u a δ z hV
  have hNonneg (x : SchurFlagSplitRows S q) : 0 ≤ F x := Finset.prod_nonneg fun _ _ ↦ sq_nonneg _
  simp_rw [hF]
  rw [← ofReal_integral_eq_lintegral_ofReal hInt (ae_of_all _ hNonneg)]
  rw [integral_complex_ofReal] at hDual
  exact congrArg (fun z : ℂ ↦ ENNReal.ofReal z.re) hDual

set_option maxHeartbeats 2700000 in
theorem lintegral_ringShiftedSpectralFactorialIntensity_eq_spatialFlagDuality
    {n : ℕ} (h : L * W = n + 1) (hkm : k + m = n + 1) (hW : 0 < W) (hk : k ≤ W)
    (δ : J → ℂ) (g : Z → ℝ≥0∞) (hg : Measurable g) :
    let d := schurFlagRingLayout h hkm
    let q := schurFlagRingPivots d hk
    let σ : ℝ≥0 := (6 * (W : ℝ≥0))⁻¹
    let μ := (matrixLaw W L).map (fun X : BandMatrix W L ↦
      X + Matrix.diagonal (fun i : Site W L ↦ δ i.1))
    (∫⁻ z, g z ∂bandSpectralFactorialIntensity μ k 1 0) =
      ENNReal.ofReal (schurFlagReferenceVolumeFactor (k + m) k) *
        ∫⁻ u : U, (∫⁻ z : Z, ∫⁻ v : FlagLowerEntry k → ℂ,
          let a := schurFlagRingShiftedSpectralMatrices (schurFlagUpperOfSpectral z v) δ
          ENNReal.ofReal (‖(Matrix.vandermonde z).det‖ ^ 2) *
            (schurFlagRingSpatialConstraintDensity d q σ (schurFlagUnitaryColumns u) a *
              ENNReal.ofReal (∫ ξ : J × (Fin k × Fin k) → ℂ,
                (schurFlagRingSpatialGinibreDualityMatrixAt d u a δ z ξ).det
                ∂Measure.pi (fun _ : J × (Fin k × Fin k) ↦ circularGaussian (2 * (W : ℝ≥0))⁻¹)).re) * g z)
          ∂complexUnitaryHaar R := by
  intro d q σ μ
  let S := schurFlagReindexedRingSupport d
  rw [lintegral_ringShiftedSpectralFactorialIntensity_eq_spatialHaarSchurRegression h hkm hW hk δ g hg]
  apply congrArg (ENNReal.ofReal (schurFlagReferenceVolumeFactor (k + m) k) * ·)
  apply lintegral_congr_ae
  filter_upwards [ae_haarFlag_rowPivots_ne_zero (schurFlagSupportedPivotEmbedding S q)] with u hu
  apply lintegral_congr
  intro z
  apply lintegral_congr
  intro v
  let Q := schurFlagUnitaryColumns u
  let a := schurFlagRingShiftedSpectralMatrices (schurFlagUpperOfSpectral z v) δ
  let C := schurFlagRingSpatialRowTargets d Q a
  let Δ := Matrix.diagonal (fun r : R ↦ δ (d r).1)
  let ν := schurFlagRegressionSampleLaw S q σ
  let Y := SchurFlagSplitRows S q
  let X (x : Y) := schurFlagSpatialRegressionMatrix S q Q C x + Δ
  let F (x : Y) := schurFlagUnitaryComplementDetWeight u z (X x)
  let F₀ (x : Y) := ∏ j : Fin k,
    ‖((schurFlagComplementColumns u)ᴴ * X x * schurFlagComplementColumns u - z j • (1 : M)).det‖ ^ 2
  have hF (x : Y) : F x = ENNReal.ofReal (F₀ x) := by
    simp only [F, F₀, schurFlagUnitaryComplementDetWeight, schurFlagComplementColumns_compress]
  have hInt : Integrable F₀ ν := (integrable_and_coe_integral_schurFlagSpatialHaarComplementDet_eq_ginibreDualityAt
    d q hW u a δ z hu).1
  have hm : AEMeasurable F ν := by
    exact (ENNReal.measurable_ofReal.comp_aemeasurable hInt.aemeasurable).congr
      (ae_of_all _ fun x ↦ (hF x).symm)
  have hDual := lintegral_schurFlagSpatialHaarComplementDet_eq_ginibreDualityAt d q hW u a δ z hu
  change (∫⁻ x, F x ∂ν) = _ at hDual
  unfold schurFlagRingSpatialHaarWeight
  change ENNReal.ofReal (‖(Matrix.vandermonde z).det‖ ^ 2) *
    (schurFlagRingSpatialConstraintDensity d q σ Q a * ∫⁻ x, F x * g z ∂ν) = _
  rw [lintegral_mul_const'' _ hm, hDual]
  simp only [mul_assoc]
  rfl

end NHBandPoisson
