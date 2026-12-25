module

public import NHBandPoisson.PolynomialProbeBound
public import NHBandPoisson.AlignedRowMoments

/-! Bound the Jacobian at every spectral point by fixed probes of full intensity. -/

@[expose] public section

open MeasureTheory
open scoped BigOperators ENNReal Matrix Polynomial

namespace NHBandPoisson

variable {W ℓ : ℕ}

/-- With the vector fixed, the exact Gaussian constraint mean is linear
in the spectral parameter. -/
theorem matrixRegression_spectral_affine (v : BandVector W ℓ) (A : BandMatrix W ℓ) (z : ℂ) :
    matrixRegression v (z • v) A = matrixRegression v 0 A + z • matrixRegression v v 0 := by
  have h (b : Fin ℓ) :
      actionCorrectionTerm b v (z • v - A *ᵥ v) =
        actionCorrectionTerm b v (0 - A *ᵥ v) + z • actionCorrectionTerm b v v := by
    ext i j
    by_cases hi : i.1 = b
    · simp only [actionCorrectionTerm, Matrix.vecMulVec_apply, keepBlocks, hi, ite_true,
        Matrix.add_apply, Matrix.smul_apply, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul]
      ring
    · simp [actionCorrectionTerm, Matrix.vecMulVec_apply, keepBlocks, hi]
  simp only [matrixRegression, h, Matrix.zero_mulVec, sub_zero, zero_add, Finset.sum_add_distrib,
    ← Finset.smul_sum, add_assoc]

/-- Constant part of the pinned Jacobian, with the profile fixed. -/
noncomputable def regressedJacobianBase (v : BandVector W ℓ) (i : Site W ℓ) (A : BandMatrix W ℓ) :=
  matrixRegression v 0 A * pinnedTangentMatrix i - Matrix.vecMulVec v (Pi.single i 1)

/-- Linear part of the pinned Jacobian in the spectral variable. -/
noncomputable def regressedJacobianSlope (v : BandVector W ℓ) (i : Site W ℓ) :=
  (matrixRegression v v 0 - (1 : BandMatrix W ℓ)) * pinnedTangentMatrix i

theorem pinnedResidualJacobianMatrix_spectral_affine (i : Site W ℓ) (x : BandVector W ℓ)
    (A : BandMatrix W ℓ) :
    let v := pinnedVector i x
    pinnedResidualJacobianMatrix (matrixRegression v (x i • v) A) i x =
      regressedJacobianBase v i A + x i • regressedJacobianSlope v i := by
  dsimp only
  rw [pinnedResidualJacobianMatrix, matrixRegression_spectral_affine, add_sub_assoc, ← smul_sub,
    Matrix.add_mul, Matrix.smul_mul]
  unfold regressedJacobianBase regressedJacobianSlope
  abel

/-- Interpolating the finite-dimensional Jacobian pencil bounds the
conditional squared determinant by a finite sum at fixed probe points. -/
theorem expectedInvariantJacobian_le_probe_sum (a : Fin W) (b : Fin ℓ) (μ : Fin ℓ → ℝ)
    (hμ : ∀ k, 0 < μ k) (hb : μ b = 1)
    (w : Fin (Fintype.card (Site W ℓ) + 1) → ℂ) (hw : Function.Injective w) (z : ℂ) :
    expectedInvariantJacobian z (alignedVector a μ) ≤
      ENNReal.ofReal (Fintype.card (Site W ℓ) + 1 : ℝ) *
        ∑ j, ENNReal.ofReal (‖(Lagrange.basis Finset.univ w j).eval z‖ ^ 2) *
          expectedInvariantJacobian (w j) (alignedVector a μ) := by
  let v := alignedVector a μ
  let i : Site W ℓ := (b, a)
  let d := Fintype.card (Site W ℓ)
  let A (r : BandRows W ℓ) := regressedJacobianBase v i (matrixFromRows r)
  let B := regressedJacobianSlope v i
  let p (r : BandRows W ℓ) := affineDetPolynomial (A r) B
  let f (z : ℂ) (r : BandRows W ℓ) := ENNReal.ofReal (‖(p r).eval z‖ ^ 2)
  let C (j : Fin (d + 1)) := ENNReal.ofReal (‖(Lagrange.basis Finset.univ w j).eval z‖ ^ 2)
  have hJac (q : ℂ) : expectedInvariantJacobian q v = ∫⁻ r, f q r ∂rowsLaw W ℓ := by
    let x := alignedPinnedParameter b a q μ
    have hv : pinnedVector i x = v := pinnedVector_alignedPinnedParameter b a q μ hb
    have hx : x i = q := alignedPinnedParameter_at_pin b a q μ
    have hnorm (r : Site W ℓ) : 0 < ∑ j, ‖rowCoefficients (pinnedVector i x) r j‖ ^ 2 := by
      rw [hv]
      exact rowCoefficients_norm_sq_pos_aligned a μ hμ r
    have he := expectedPinnedSquaredJacobian_eq_invariant_of_row_norm_pos i x hnorm
    rw [hv, hx] at he
    rw [← he, expectedPinnedSquaredJacobian]
    apply lintegral_congr
    intro r
    rw [← matrixRegression_matrixFromRows, pinnedResidualJacobianMatrix_spectral_affine]
    simp only [hv, hx, f, p, eval_affineDetPolynomial, A, B]
  have hf (q : ℂ) : Measurable (f q) := by
    have hA : Measurable A := by
      unfold A regressedJacobianBase
      exact (((continuous_matrixRegression v 0).measurable.comp (measurable_matrixFromRows W ℓ)).mul_const _).sub_const _
    have hdet : Measurable (fun r ↦ (A r + q • B).det) :=
      continuous_id.matrix_det.measurable.comp (hA.add_const _)
    simp only [f, p, eval_affineDetPolynomial]
    exact ENNReal.measurable_ofReal.comp (hdet.norm.pow_const 2)
  change expectedInvariantJacobian z v ≤ ENNReal.ofReal (d + 1 : ℝ) *
    ∑ j, C j * expectedInvariantJacobian (w j) v
  simp only [hJac]
  have hp (r : BandRows W ℓ) : f z r ≤ ENNReal.ofReal (d + 1 : ℝ) * ∑ j, C j * f (w j) r := by
    have h := ENNReal.ofReal_le_ofReal (norm_eval_sq_le_lagrange_sum
      (p r) (natDegree_affineDetPolynomial_le (A r) B) w hw z)
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ by positivity)] at h
    simpa only [C, f, ENNReal.ofReal_mul (sq_nonneg _)] using h
  refine (lintegral_mono hp).trans_eq ?_
  have hC (j : Fin (d + 1)) : Measurable (fun r : BandRows W ℓ ↦ C j * f (w j) r) :=
    measurable_const.mul (hf (w j))
  have hS : Measurable (fun r : BandRows W ℓ ↦ ∑ j, C j * f (w j) r) :=
    Finset.measurable_fun_sum _ fun j _ ↦ hC j
  rw [lintegral_const_mul _ hS, lintegral_finsetSum _ (fun j _ ↦ hC j)]
  simp only [lintegral_const_mul _ (hf _)]

end NHBandPoisson
