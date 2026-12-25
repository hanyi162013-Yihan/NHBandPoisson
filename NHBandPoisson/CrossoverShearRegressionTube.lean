module

public import NHBandPoisson.CrossoverCoupledShearEndpointMoments

/-! An inverse bound for the mean closing weight suffices for the
inverse-square-root bound on each real regression coefficient. -/

@[expose] public noncomputable section

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

namespace NHBandPoisson

variable {k n : ℕ}
local notation "I" => Fin k
local notation "J" => Fin (n + 1)
local notation "M" => Matrix I I ℂ

private theorem gram_lower_of_inv_norm_le
    (A : M) (hA : IsUnit A.det) {D : ℝ} (hD : 0 < D) (hInv : ‖A⁻¹‖ ≤ D) :
    ((((D ^ 2)⁻¹ : ℝ) : ℂ) • (1 : M)) ≤ Aᴴ * A := by
  have hs : ‖A⁻¹‖ ^ 2 ≤ D ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hInv 2
  have hC : (A⁻¹)ᴴ * A⁻¹ ≤ ((D ^ 2 : ℝ) : ℂ) • (1 : M) := by
    have h := CStarAlgebra.star_mul_le_algebraMap_norm_sq (A⁻¹)
    rw [Algebra.algebraMap_eq_smul_one] at h
    refine h.trans (Matrix.le_iff.mpr ?_)
    change (((D ^ 2 : ℝ) : ℂ) • (1 : M) - ((‖A⁻¹‖ ^ 2 : ℝ) : ℂ) • 1).PosSemidef
    rw [← sub_smul, ← Complex.ofReal_sub]
    exact Matrix.PosSemidef.one.smul (α := ℝ) (sub_nonneg.mpr hs)
  have h := (Matrix.le_iff.mp hC).conjTranspose_mul_mul_same A
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one] at h
  have hUnit : Aᴴ * ((A⁻¹)ᴴ * A⁻¹) * A = 1 := by
    rw [← Matrix.mul_assoc Aᴴ, ← Matrix.conjTranspose_mul, Matrix.nonsing_inv_mul _ hA,
      Matrix.conjTranspose_one, Matrix.one_mul, Matrix.nonsing_inv_mul _ hA]
  rw [hUnit] at h
  have hScaled := h.smul (inv_nonneg.mpr (sq_nonneg D))
  change (((((D ^ 2)⁻¹ : ℝ) : ℂ) •
    (((D ^ 2 : ℝ) : ℂ) • (Aᴴ * A) - (1 : M)))).PosSemidef at hScaled
  rw [smul_sub, smul_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ (pow_ne_zero 2 hD.ne'),
    Complex.ofReal_one, one_smul] at hScaled
  exact Matrix.le_iff.mpr hScaled

theorem abs_crossoverCoupledShearRegression_entry_le
    {q δ W H D : ℝ} (hq : 0 ≤ q) (hδ : 0 < δ) (hδ' : δ ≤ 1) (hBulk : q ≤ 1 - δ)
    (hk : 0 < k) (hn : 1 ≤ n) (hW : 0 < W) (hH : 0 ≤ H) (hD : 0 < D)
    (a : Fin n → ℝ) (x : Fin n → HermitianMatrixCoordinates k)
    (hE : ∀ i, ‖ginibreFrameClosingRowWeight a x i‖ ≤ H)
    (hInv : ‖(ginibreFrameMeanWeight (ginibreFrameClosingRowWeight a x))⁻¹‖ ≤ D)
    (i : J) (b j : I × Fin 2) :
    let E := ginibreFrameClosingRowWeight a x
    |gaussianComplexMatrixRealification
        ((Real.sqrt (n + 1 : ℝ) : ℂ) •
          crossoverShearSiteRegression (ginibreCyclicComplexRowCovariance n q W) E i) b j| ≤
      (12 / δ ^ 2) ^ 2 * H / ((3 / 2 * (D ^ 2)⁻¹) * Real.sqrt (n + 1 : ℝ)) := by
  intro E
  let K := ginibreCyclicComplexRowCovariance n q 1
  have hGram : let B := ((Fintype.card J : ℂ)⁻¹) • (∑ i, E i)
      ((((D ^ 2)⁻¹ : ℝ) : ℂ) • 1 : M) ≤ Bᴴ * B := by
    intro B
    have hB : B = ginibreFrameMeanWeight E := by
      unfold B ginibreFrameMeanWeight
      rw [Fintype.card_fin, Nat.cast_succ, Complex.ofReal_inv, Complex.ofReal_add, Complex.ofReal_natCast,
        Complex.ofReal_one]
    rw [hB]
    exact gram_lower_of_inv_norm_le _ (isUnit_ginibreFrameMeanWeight_det E
      (isUnit_det_sum_ginibreFrameClosingRowWeight a x)) hD hInv
  have hh : 0 < (D ^ 2)⁻¹ := inv_pos.mpr (pow_pos hD 2)
  have hNorm := norm_crossoverCyclicShearSiteRegression_scaled_le
    hk hn hq hδ hδ' hBulk hh hH E hE hGram i
  rw [show crossoverShearSiteRegression (ginibreCyclicComplexRowCovariance n q W) E i =
    crossoverShearSiteRegression K E i from
      crossoverShearSiteRegression_cyclic_eq_at_one hq hδ hBulk hW a x i]
  let C := (Real.sqrt (n + 1 : ℝ) : ℂ) • crossoverShearSiteRegression K E i
  have hEntry : |gaussianComplexMatrixRealification C b j| ≤ ‖C b.1 j.1‖ := by
    unfold gaussianComplexMatrixRealification
    split_ifs
    · exact Complex.abs_re_le_norm _
    · rw [abs_neg]
      exact Complex.abs_im_le_norm _
    · exact Complex.abs_im_le_norm _
  exact hEntry.trans ((norm_entry_le_ginibreL2OperatorNorm C _ _).trans hNorm)

end NHBandPoisson
