module

public import NHBandPoisson.KacRice
public import NHBandPoisson.InvariantJacobian
public import NHBandPoisson.UnitaryEigenlines
public import NHBandPoisson.UnitaryDirection

/-! Covariance of the exact eigenpair regression under block unitary conjugation. -/

@[expose] public section

open MeasureTheory
open scoped BigOperators ENNReal Matrix ComplexConjugate

namespace NHBandPoisson

variable {W ℓ : ℕ}

/-- Keep precisely the indicated blocks of a vector. -/
def keepBlocks (p : Fin ℓ → Prop) [DecidablePred p] (v : BandVector W ℓ) : BandVector W ℓ :=
  fun i ↦ if p i.1 then v i else 0

theorem keepBlocks_diagonalBlockMatrix_mulVec (V : Fin ℓ → Matrix (Fin W) (Fin W) ℂ)
    (p : Fin ℓ → Prop) [DecidablePred p] (v : BandVector W ℓ) :
    keepBlocks p (diagonalBlockMatrix V *ᵥ v) = diagonalBlockMatrix V *ᵥ keepBlocks p v := by
  funext i
  rcases i with ⟨b, a⟩
  by_cases hb : p b
  · simp [keepBlocks, diagonalBlockMatrix_mulVec_block, hb]
  · simp only [keepBlocks, hb, ite_false, diagonalBlockMatrix_mulVec_block]
    change 0 = (V b *ᵥ (0 : Fin W → ℂ)) a
    rw [Matrix.mulVec_zero, Pi.zero_apply]

theorem directionLengthSq_keepBlocks_eq_rowCoefficients (v : BandVector W ℓ) (r : Site W ℓ) :
    directionLengthSq (keepBlocks (Adjacent r.1) v) = ∑ j, ‖rowCoefficients v r j‖ ^ 2 := by
  unfold directionLengthSq
  have h (j : Site W ℓ) : ‖keepBlocks (Adjacent r.1) v j‖ ^ 2 =
      if Adjacent r.1 j.1 then ‖v j‖ ^ 2 else 0 := by
    by_cases hj : Adjacent r.1 j.1 <;> simp [keepBlocks, hj]
  simp_rw [h, ← Finset.sum_filter]
  exact Finset.sum_subtype _ (fun j ↦ by simp) (fun j ↦ ‖v j‖ ^ 2)

/-- Rank-one correction for the prescribed actions in a single block of rows. -/
noncomputable def actionCorrectionTerm (b : Fin ℓ) (v : BandVector W ℓ)
    (u : BandVector W ℓ) : BandMatrix W ℓ :=
  let w := keepBlocks (Adjacent b) v
  Matrix.vecMulVec (((directionLengthSq w : ℂ)⁻¹) • keepBlocks (fun j ↦ j = b) u) (fun j ↦ conj (w j))

/-- Implement the Gaussian row regression directly in matrix coordinates. -/
noncomputable def matrixRegression (v s : BandVector W ℓ) (A : BandMatrix W ℓ) : BandMatrix W ℓ :=
  A + ∑ b, actionCorrectionTerm b v (s - A *ᵥ v)

theorem continuous_matrixRegression (v s : BandVector W ℓ) :
    Continuous (matrixRegression v s) := by
  unfold matrixRegression
  apply continuous_id.add
  apply continuous_finsetSum
  intro b _
  apply continuous_matrix
  intro i j
  unfold actionCorrectionTerm keepBlocks
  by_cases h : i.1 = b
  · simp only [Matrix.vecMulVec_apply, Pi.smul_apply, ite_eq_left h, Pi.sub_apply]
    fun_prop
  · simpa [Matrix.vecMulVec_apply, h] using (continuous_const : Continuous (fun _ : BandMatrix W ℓ ↦ (0 : ℂ)))

theorem matrixRegression_matrixFromRows (v s : BandVector W ℓ) (x : BandRows W ℓ) :
    matrixRegression v s (matrixFromRows x) = conditionedMatrix v s x := by
  ext r c
  have hc (b : Fin ℓ) :
      actionCorrectionTerm b v (s - matrixFromRows x *ᵥ v) r c =
        if r.1 = b then actionCorrectionTerm r.1 v (s - matrixFromRows x *ᵥ v) r c else 0 := by
    by_cases hb : r.1 = b
    · subst b
      simp
    · simp [actionCorrectionTerm, Matrix.vecMulVec_apply, keepBlocks, hb]
  have hsum : (∑ b, actionCorrectionTerm b v (s - matrixFromRows x *ᵥ v) r c) =
      actionCorrectionTerm r.1 v (s - matrixFromRows x *ᵥ v) r c := by
    refine Finset.sum_eq_single r.1 (fun b _ hb ↦ ?_) (by simp)
    simpa only [ite_eq_right (Ne.symm hb)] using hc b
  rw [matrixRegression, Matrix.add_apply, Matrix.sum_apply, hsum]
  dsimp only [actionCorrectionTerm]
  rw [directionLengthSq_keepBlocks_eq_rowCoefficients _ r]
  by_cases hj : Adjacent r.1 c.1
  · simp only [conditionedMatrix, matrixFromRows_apply, hj, dite_eq_left, restoreRows, residualRows,
      gaussianRowResidual, gaussianRowLift, Pi.add_apply, Pi.sub_apply, rowCoefficients,
      Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul, keepBlocks, ite_true,
      matrixFromRows_mulVec]
    ring
  · simp [conditionedMatrix, matrixFromRows_apply, hj, Matrix.vecMulVec_apply, keepBlocks]

theorem mixedProjector_mulVec (D : BandMatrix W ℓ) (v w : BandVector W ℓ) :
    D * Matrix.vecMulVec v (fun j ↦ conj (w j)) * Dᴴ =
      Matrix.vecMulVec (D *ᵥ v) (fun j ↦ conj ((D *ᵥ w) j)) := by
  rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul]
  congr 1
  funext j
  simp only [Matrix.mulVec, Matrix.vecMul, dotProduct, map_sum, map_mul, Matrix.conjTranspose_apply]
  exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _

theorem matrixRegression_diagonalBlock_conjugation
    (V : Fin ℓ → Matrix (Fin W) (Fin W) ℂ) (hV : ∀ b, (V b)ᴴ * V b = 1)
    (v s : BandVector W ℓ) (A : BandMatrix W ℓ) :
    let D := diagonalBlockMatrix V
    matrixRegression (D *ᵥ v) (D *ᵥ s) (D * A * Dᴴ) = D * matrixRegression v s A * Dᴴ := by
  let D := diagonalBlockMatrix V
  change matrixRegression (D *ᵥ v) (D *ᵥ s) (D * A * Dᴴ) = D * matrixRegression v s A * Dᴴ
  have hD : Dᴴ * D = 1 := diagonalBlockMatrix_conjTranspose_mul V hV
  have hmove : D *ᵥ s - (D * A * Dᴴ) *ᵥ (D *ᵥ v) = D *ᵥ (s - A *ᵥ v) := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_assoc (D * A), hD, Matrix.mul_one,
      ← Matrix.mulVec_mulVec, Matrix.mulVec_sub]
  have hterm (b : Fin ℓ) :
      actionCorrectionTerm b (D *ᵥ v) (D *ᵥ (s - A *ᵥ v)) =
        D * actionCorrectionTerm b v (s - A *ᵥ v) * Dᴴ := by
    dsimp only [actionCorrectionTerm]
    rw [keepBlocks_diagonalBlockMatrix_mulVec, keepBlocks_diagonalBlockMatrix_mulVec,
      show directionLengthSq (D *ᵥ keepBlocks (Adjacent b) v) =
        directionLengthSq (keepBlocks (Adjacent b) v) from
          sum_norm_sq_mulVec_of_conjTranspose_mul_eq_one D hD _,
      mixedProjector_mulVec, Matrix.mulVec_smul]
  unfold matrixRegression
  rw [hmove]
  simp only [mul_add, add_mul, Finset.mul_sum, Finset.sum_mul, hterm]

/-- The invariant squared eigenvalue Jacobian, averaged under exact Gaussian
regression at the constraint. This version takes an arbitrary vector. -/
noncomputable def expectedInvariantJacobian (z : ℂ) (v : BandVector W ℓ) : ℝ≥0∞ :=
  ∫⁻ A, ENNReal.ofReal (‖(matrixRegression v (z • v) A - z • 1).charpoly.coeff 1‖ ^ 2) ∂matrixLaw W ℓ

private theorem measurable_invariantJacobian_regression (z : ℂ) (v : BandVector W ℓ) :
    Measurable (fun A : BandMatrix W ℓ ↦
      ENNReal.ofReal (‖(matrixRegression v (z • v) A - z • 1).charpoly.coeff 1‖ ^ 2)) :=
  ENNReal.measurable_ofReal.comp
    (((continuous_charpoly_coeff 1).comp ((continuous_matrixRegression v (z • v)).sub continuous_const)).norm.pow 2).measurable

theorem expectedPinnedSquaredJacobian_eq_invariant_of_row_norm_pos
    (i : Site W ℓ) (x : BandVector W ℓ)
    (hx : ∀ r, 0 < ∑ j, ‖rowCoefficients (pinnedVector i x) r j‖ ^ 2) :
    expectedPinnedSquaredJacobian i x = expectedInvariantJacobian (x i) (pinnedVector i x) := by
  let v := pinnedVector i x
  let z := x i
  unfold expectedPinnedSquaredJacobian expectedInvariantJacobian
  rw [← rowsLaw_map_matrixFromRows, lintegral_map
    (measurable_invariantJacobian_regression z v) (measurable_matrixFromRows W ℓ)]
  apply lintegral_congr
  intro y
  rw [matrixRegression_matrixFromRows, norm_det_pinnedResidualJacobian_eq_charpoly_coeff]
  exact conditionedMatrix_mulVec_of_row_norm_pos v (z • v) hx y

theorem expectedPinnedSquaredJacobian_eq_invariant (i : Site W ℓ) {x : BandVector W ℓ}
    (hx : x ∈ pinnedDomain i) :
    expectedPinnedSquaredJacobian i x = expectedInvariantJacobian (x i) (pinnedVector i x) :=
  expectedPinnedSquaredJacobian_eq_invariant_of_row_norm_pos i x
    (rowCoefficients_norm_sq_pos (pinnedVector i x) hx)

/-- The invariant Jacobian expectation is preserved by a change of orthonormal
coordinates inside each block. -/
theorem expectedInvariantJacobian_diagonalBlock_mulVec (z : ℂ)
    (V : Fin ℓ → Matrix (Fin W) (Fin W) ℂ) (hV : ∀ b, V b * (V b)ᴴ = 1)
    (hV' : ∀ b, (V b)ᴴ * V b = 1) (v : BandVector W ℓ) :
    expectedInvariantJacobian z (diagonalBlockMatrix V *ᵥ v) = expectedInvariantJacobian z v := by
  let D := diagonalBlockMatrix V
  let C (A : BandMatrix W ℓ) := D * A * Dᴴ
  have hC : Measurable C := ((continuous_const.mul continuous_id).mul continuous_const).measurable
  have hmap : (matrixLaw W ℓ).map C = matrixLaw W ℓ := matrixLaw_map_diagonalBlock_conjugation V hV
  have hD : D * Dᴴ = 1 := diagonalBlockMatrix_mul_conjTranspose V hV
  have hD' : Dᴴ * D = 1 := diagonalBlockMatrix_conjTranspose_mul V hV'
  unfold expectedInvariantJacobian
  nth_rw 1 [← hmap]
  rw [lintegral_map (measurable_invariantJacobian_regression z (D *ᵥ v)) hC]
  apply lintegral_congr
  intro A
  change ENNReal.ofReal (‖(matrixRegression (D *ᵥ v) (z • (D *ᵥ v)) (D * A * Dᴴ) - z • 1).charpoly.coeff 1‖ ^ 2) = _
  rw [← Matrix.mulVec_smul, matrixRegression_diagonalBlock_conjugation V hV']
  have he (B : BandMatrix W ℓ) : D * B * Dᴴ - z • 1 = D * (B - z • 1) * Dᴴ := by
    rw [mul_sub, sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hD]
  rw [he, charpoly_unitary_conjugation D _ hD']

end NHBandPoisson
