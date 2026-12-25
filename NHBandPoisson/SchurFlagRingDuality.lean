module

public import NHBandPoisson.SchurFlagRegressionProjector
public import NHBandPoisson.SchurFlagComplementMomentBound
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Equation (10.2) for the actual conditional determinant moment of the ring band ensemble. -/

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

/-- Projector onto the three active blocks, before scaling by one third. -/
def schurFlagRingActiveProjection (d : R ≃ Site W L) (i : Fin L) : H :=
  let e := schurFlagRingActiveEmbedding d i
  (flagActiveRows e)ᴴ * flagActiveRows e

theorem schurFlagRingActiveProjection_diagonal (d : R ≃ Site W L) (i : Fin L) :
    schurFlagRingActiveProjection d i =
      Matrix.diagonal (fun r ↦ if Adjacent i (d r).1 then 1 else 0) := by
  classical
  unfold schurFlagRingActiveProjection
  rw [conjTranspose_mul_flagActiveRows]
  congr 1
  funext r
  have h : r ∈ Set.range (schurFlagRingActiveEmbedding d i) ↔ Adjacent i (d r).1 := by
    constructor
    · rintro ⟨p,rfl⟩
      change Adjacent i (d (d.symm p.val)).1
      rw [d.apply_symm_apply]
      exact p.property
    · intro hr
      exact ⟨⟨d r,hr⟩,d.symm_apply_apply r⟩
  simp only [h]

theorem schurFlagRingActiveProjection_mul_self (d : R ≃ Site W L) (i : Fin L) :
    schurFlagRingActiveProjection d i * schurFlagRingActiveProjection d i =
      schurFlagRingActiveProjection d i := by
  rw [schurFlagRingActiveProjection_diagonal,Matrix.diagonal_mul_diagonal]
  congr 1
  funext r
  split_ifs <;> simp

theorem schurFlagRingActiveProjection_posSemidef (d : R ≃ Site W L) (i : Fin L) :
    (schurFlagRingActiveProjection d i).PosSemidef :=
  Matrix.posSemidef_conjTranspose_mul_self _

def schurFlagRingNormalizedProjection (d : R ≃ Site W L) (i : Fin L) : H :=
  (1/3 : ℂ) • schurFlagRingActiveProjection d i

def schurFlagRingComplementMean (d : R ≃ Site W L) (Q : V) (U : Matrix R (Fin m) ℂ)
    (B : A) : M :=
  Uᴴ * schurFlagBlockRegressionMean (fun r ↦ (d r).1)
    (schurFlagRingNormalizedProjection d) Q B * U

private theorem schurFlagRingBlockRegressionMean_eq_scaled (d : R ≃ Site W L) (Q : V) (B : A)
    (hG : ∀ i, (schurFlagRingRawBlockCovariance d Q i).PosDef) :
    schurFlagBlockRegressionMean (fun r ↦ (d r).1) (schurFlagRingActiveProjection d) Q B =
      schurFlagBlockRegressionMean (fun r ↦ (d r).1) (schurFlagRingNormalizedProjection d) Q B := by
  unfold schurFlagBlockRegressionMean
  apply Finset.sum_congr rfl
  intro i _
  have h := flagConstraintCovariance_inv_oneThird (schurFlagRingActiveProjection d i) Q (hG i)
  simp only [schurFlagRingNormalizedProjection,h,Matrix.smul_mul,Matrix.mul_smul,smul_smul]
  norm_num

def schurFlagRingGinibreDualityMatrixAt (d : R ≃ Site W L) (u : ComplexUnitary R)
    (B : A) (z : Fin k → ℂ) (ξ : Fin L × (Fin k × Fin k) → ℂ) :
    Matrix (GinibreDualityFlavorIndex m k) (GinibreDualityFlavorIndex m k) ℂ :=
  let Q := schurFlagUnitaryColumns u
  let U := schurFlagComplementColumns u
  ginibreDualityFlavorCovarianceMatrix
    (schurFlagRingComplementMean d Q U B) z
    (fun i ↦ Uᴴ * schurFlagBlockProjection (fun r ↦ (d r).1) i * U)
    (fun i ↦ flagComplementCovariance (schurFlagRingNormalizedProjection d i) Q U) ξ

def schurFlagRingGinibreDualityMatrix (d : R ≃ Site W L) (u : ComplexUnitary R)
    (z : Fin k → ℂ) (v : FlagLowerEntry k → ℂ) (ξ : Fin L × (Fin k × Fin k) → ℂ) :
    Matrix (GinibreDualityFlavorIndex m k) (GinibreDualityFlavorIndex m k) ℂ :=
  schurFlagRingGinibreDualityMatrixAt d u (schurFlagUpperOfSpectral z v) z ξ

private theorem ginibreDualityScale_sq : ((Real.sqrt 3)⁻¹)^2 = 1/3 := by
  rw [inv_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  norm_num

private theorem ginibreDualityScale_variance (hW : 0 < W) :
    (show ℝ≥0 from ⟨((Real.sqrt 3)⁻¹)^2,sq_nonneg _⟩) * (2*(W : ℝ≥0))⁻¹ =
      (6*(W : ℝ≥0))⁻¹ := by
  apply NNReal.eq
  change ((Real.sqrt 3)⁻¹)^2 * ((2:ℝ)*(W:ℝ))⁻¹ = ((6:ℝ)*(W:ℝ))⁻¹
  rw [ginibreDualityScale_sq]
  have hW' : (W : ℝ) ≠ 0 := by exact_mod_cast hW.ne'
  field_simp
  norm_num

set_option maxHeartbeats 3200000 in
/-- The finite dual expectation with independent Schur and determinant-test
sources. The regression mean is determined by the prescribed Schur block. -/
theorem coe_integral_schurFlagHaarComplementDet_eq_ginibreDualityAt
    (d : R ≃ Site W L) (q : SchurFlagSupportedPivots (k := k) (schurFlagReindexedRingSupport d))
    (hW : 0 < W) (u : ComplexUnitary R) (B : A) (z : Fin k → ℂ)
    (hV : ∀ r, (schurFlagRowPivotBlock (schurFlagSupportedPivotEmbedding
      (schurFlagReindexedRingSupport d) q) (schurFlagUnitaryColumns u) r).det ≠ 0) :
    let S := schurFlagReindexedRingSupport d
    let Q := schurFlagUnitaryColumns u
    let U := schurFlagComplementColumns u
    let F (x : SchurFlagSplitRows S q) := ∏ j : Fin k,
      ‖(Uᴴ * schurFlagSplitRowsMatrix S q (schurFlagIntrinsicRegressionMap S q (Q,B) x) * U -
        z j • (1:M)).det‖^2
    (∫ x, (F x:ℂ) ∂schurFlagRegressionSampleLaw S q (6*(W : ℝ≥0))⁻¹) =
      ∫ ξ : Fin L × (Fin k × Fin k) → ℂ, (schurFlagRingGinibreDualityMatrixAt d u B z ξ).det
        ∂Measure.pi (fun _ : Fin L × (Fin k × Fin k) ↦ circularGaussian (2*(W : ℝ≥0))⁻¹) := by
  intro S Q U F
  let Y := SchurFlagSplitRows S q
  let b (r : R) := (d r).1
  let P := schurFlagRingActiveProjection d
  let c := (Real.sqrt 3)⁻¹
  let σ : ℝ≥0 := (2*(W : ℝ≥0))⁻¹
  let τ : ℝ≥0 := (6*(W : ℝ≥0))⁻¹
  let μ := schurFlagRegressionSampleLaw S q τ
  let D := Uᴴ * schurFlagBlockRegressionMean b P Q B * U
  have hGauss := measurePreserving_schurFlagSplitBandGaussian S q b c σ
  have hVariance : (show ℝ≥0 from ⟨c^2,sq_nonneg c⟩)*σ = τ := ginibreDualityScale_variance hW
  rw [hVariance] at hGauss
  have hMeasF : Measurable F := by
    unfold F
    apply Finset.measurable_prod
    intro j _
    have hX := (measurable_schurFlagSplitRowsMatrix S q).comp
      ((measurable_schurFlagIntrinsicRegressionMap S q).comp ((measurable_const (a := (Q,B))).prodMk measurable_id))
    have hC : Continuous (fun X : H ↦ ‖(Uᴴ*X*U-z j • (1:M)).det‖^2) :=
      ((((continuous_const.matrix_mul continuous_id).matrix_mul continuous_const).sub
        continuous_const).matrix_det.norm).pow _
    exact hC.measurable.comp hX
  have hP (r : R) : schurFlagRowSupportProjection S r = P (b r) := by
    change schurFlagRowSupportProjection S r = schurFlagRingActiveProjection d (b r)
    rw [schurFlagRingActiveProjection_diagonal]
    rfl
  have hG (i : Fin L) : (flagConstraintCovariance (P i) Q).PosDef :=
    schurFlagRingRawBlockCovariance_posDef d q hW Q hV i
  have hDet := integral_ginibreFiniteGaussianDuality D z (fun _ : Fin L ↦ σ)
    (schurFlagLeftNoiseChannel b U) (schurFlagRightNoiseChannel P Q U c)
  have hE := ginibreDualityGram_schurFlagLeftNoiseChannel b U
  have hB (i : Fin L) := ginibreDualityGram_schurFlagRightNoiseChannel P Q U i c
    (show c*c=1/3 by rw [← pow_two]; exact ginibreDualityScale_sq)
    (schurFlagRingActiveProjection_posSemidef d i) (schurFlagRingActiveProjection_mul_self d i) (hG i)
  have hD : D = schurFlagRingComplementMean d Q U B := by
    unfold D schurFlagRingComplementMean
    rw [schurFlagRingBlockRegressionMean_eq_scaled d Q B hG]
  have hDual (ξ : Fin L × (Fin k × Fin k) → ℂ) :
      ginibreDualityFlavorMatrix D z (schurFlagLeftNoiseChannel b U)
        (schurFlagRightNoiseChannel P Q U c) ξ = schurFlagRingGinibreDualityMatrixAt d u B z ξ := by
    unfold ginibreDualityFlavorMatrix schurFlagRingGinibreDualityMatrixAt
    rw [hD]
    simp only [hE,hB]
    rfl
  simp_rw [hDual] at hDet
  have hF (g : Fin L × (R × R) → ℂ) :
      F (schurFlagSplitAmbientNoise S q (schurFlagBandGaussianArray b c g)) =
        ∏ j : Fin k, ‖(D + ginibreDualitySpatialNoise (schurFlagLeftNoiseChannel b U)
          (schurFlagRightNoiseChannel P Q U c) g - z j • (1:M)).det‖^2 := by
    unfold F
    rw [schurFlagComplement_intrinsicRegression_eq_rankOneNoise S q b P hP Q U B c g]
  change (∫ x, (F x:ℂ) ∂μ) = _
  unfold μ
  have hMap := integral_map (μ := Measure.pi (fun _ : Fin L × (R × R) ↦ circularGaussian σ))
    (f := fun x : Y ↦ (F x : ℂ)) hGauss.measurable.aemeasurable
    (Complex.continuous_ofReal.measurable.comp hMeasF).aestronglyMeasurable
  rw [← hGauss.map_eq,hMap]
  simp_rw [Function.comp_apply,hF]
  exact hDet

set_option maxHeartbeats 1900000 in
/-- The finite dual integrand for the matched moment in Proposition 10.2. -/
theorem coe_toReal_schurFlagHaarDetMoment_eq_ginibreDuality
    (d : R ≃ Site W L) (q : SchurFlagSupportedPivots (k := k) (schurFlagReindexedRingSupport d))
    (hW : 0 < W) (u : ComplexUnitary R) (z : Fin k → ℂ) (v : FlagLowerEntry k → ℂ)
    (hV : ∀ r, (schurFlagRowPivotBlock (schurFlagSupportedPivotEmbedding
      (schurFlagReindexedRingSupport d) q) (schurFlagUnitaryColumns u) r).det ≠ 0) :
    ((schurFlagHaarDetMoment (schurFlagReindexedRingSupport d) q (6*(W : ℝ≥0))⁻¹ u z v).toReal : ℂ) =
      ∫ ξ : Fin L × (Fin k × Fin k) → ℂ, (schurFlagRingGinibreDualityMatrix d u z v ξ).det
        ∂Measure.pi (fun _ : Fin L × (Fin k × Fin k) ↦ circularGaussian (2*(W : ℝ≥0))⁻¹) := by
  let S := schurFlagReindexedRingSupport d
  let Y := SchurFlagSplitRows S q
  let Q := schurFlagUnitaryColumns u
  let U := schurFlagComplementColumns u
  let B := schurFlagUpperOfSpectral z v
  let τ : ℝ≥0 := (6*(W : ℝ≥0))⁻¹
  let μ := schurFlagRegressionSampleLaw S q τ
  let f (x : Y) := schurFlagIntrinsicRegressionMap S q (Q,B) x
  let F (x : Y) := (schurFlagUnitaryComplementDetWeight u z (schurFlagSplitRowsMatrix S q (f x))).toReal
  have hF (x : Y) : F x = ∏ j : Fin k, ‖(Uᴴ * schurFlagSplitRowsMatrix S q (f x) * U -
      z j • (1:M)).det‖^2 := by
    unfold F schurFlagUnitaryComplementDetWeight
    rw [ENNReal.toReal_ofReal (Finset.prod_nonneg fun _ _ ↦ sq_nonneg _)]
    simp only [schurFlagComplementColumns_compress]
    rfl
  have hMeasF : Measurable F := by
    let g (x : Y) : (ComplexUnitary R × (Fin k → ℂ)) × H := ((u,z),schurFlagSplitRowsMatrix S q (f x))
    have hf : Measurable f := (measurable_schurFlagIntrinsicRegressionMap S q).comp
      (measurable_const.prodMk measurable_id)
    have hg : Measurable g := measurable_const.prodMk ((measurable_schurFlagSplitRowsMatrix S q).comp hf)
    exact (measurable_schurFlagUnitaryComplementDetWeight.comp hg).ennreal_toReal
  have hNonneg (x : Y) : 0≤F x := ENNReal.toReal_nonneg
  have hLin : schurFlagHaarDetMoment S q τ u z v = ∫⁻ x, ENNReal.ofReal (F x) ∂μ := by
    apply lintegral_congr
    intro x
    unfold F schurFlagUnitaryComplementDetWeight
    rw [ENNReal.ofReal_toReal ENNReal.ofReal_ne_top]
  have hBound := schurFlagHaarDetMoment_le_poly_cost d q hW τ u z v hV
  have hFinite := ne_top_of_le_ne_top
    (ENNReal.mul_ne_top (schurFlagComplementGaussianMoment_ne_top S q τ) ENNReal.ofReal_ne_top) hBound
  rw [hLin] at hFinite
  have hInt : Integrable F μ := (lintegral_ofReal_ne_top_iff_integrable
    hMeasF.aestronglyMeasurable (ae_of_all _ hNonneg)).mp hFinite
  have hIntEq := coe_integral_schurFlagHaarComplementDet_eq_ginibreDualityAt d q hW u B z hV
  change (∫ x,((∏ j : Fin k, ‖(Uᴴ * schurFlagSplitRowsMatrix S q (f x) * U -
    z j • (1:M)).det‖^2:ℝ):ℂ) ∂μ) = _ at hIntEq
  simp_rw [← hF] at hIntEq
  rw [integral_complex_ofReal] at hIntEq
  rw [hLin,← ofReal_integral_eq_lintegral_ofReal hInt (ae_of_all _ hNonneg),
    ENNReal.toReal_ofReal (integral_nonneg hNonneg)]
  exact hIntEq

theorem schurFlagHaarDetMoment_eq_ginibreDuality
    (d : R ≃ Site W L) (q : SchurFlagSupportedPivots (k := k) (schurFlagReindexedRingSupport d))
    (hW : 0 < W) (u : ComplexUnitary R) (z : Fin k → ℂ) (v : FlagLowerEntry k → ℂ)
    (hV : ∀ r, (schurFlagRowPivotBlock (schurFlagSupportedPivotEmbedding
      (schurFlagReindexedRingSupport d) q) (schurFlagUnitaryColumns u) r).det ≠ 0) :
    schurFlagHaarDetMoment (schurFlagReindexedRingSupport d) q (6*(W : ℝ≥0))⁻¹ u z v =
      ENNReal.ofReal (∫ ξ : Fin L × (Fin k × Fin k) → ℂ,
        (schurFlagRingGinibreDualityMatrix d u z v ξ).det
        ∂Measure.pi (fun _ : Fin L × (Fin k × Fin k) ↦ circularGaussian (2*(W : ℝ≥0))⁻¹)).re := by
  let S := schurFlagReindexedRingSupport d
  let τ : ℝ≥0 := (6*(W : ℝ≥0))⁻¹
  have hFinite : schurFlagHaarDetMoment S q τ u z v ≠ ⊤ := ne_top_of_le_ne_top
    (ENNReal.mul_ne_top (schurFlagComplementGaussianMoment_ne_top S q τ) ENNReal.ofReal_ne_top)
    (schurFlagHaarDetMoment_le_poly_cost d q hW τ u z v hV)
  have h := congrArg (fun x : ℂ ↦ ENNReal.ofReal x.re)
    (coe_toReal_schurFlagHaarDetMoment_eq_ginibreDuality d q hW u z v hV)
  rw [Complex.ofReal_re,ENNReal.ofReal_toReal hFinite] at h
  exact h

end NHBandPoisson
