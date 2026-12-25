module

public import NHBandPoisson.SchurFlagGaussianFibre
public import NHBandPoisson.SchurFlagRegressionBasis

/-! The Schur row law depends on the flag and its prescribed action.
An upper basis change only contributes the real determinant of the
row action change of coordinates. -/

@[expose] public noncomputable section

open Matrix MeasureTheory
open scoped Matrix.Norms.Elementwise NNReal ENNReal BigOperators

namespace NHBandPoisson

variable {k m : ℕ}
local notation "R" => Fin k ⊕ Fin m
local notation "V" => Matrix R (Fin k) ℂ
variable (S : (Fin k ⊕ Fin m) → (Fin k ⊕ Fin m) → Prop) [DecidableRel S]
variable (q : SchurFlagSupportedPivots (k := k) S)

def schurFlagSplitConstraint (Q : V) (r : R) :
    Matrix (Fin k) (Fin k ⊕ SchurFlagFreeLabel S q r) ℂ :=
  constraintPivotMatrix (schurFlagRowPivotBlock (schurFlagSupportedPivotEmbedding S q) Q r)
    (schurFlagFreeRowAction S q Q r)

theorem schurFlagRowPivotBlock_mul (a : R → Fin k ↪ R) (Q : V)
    (T : Matrix (Fin k) (Fin k) ℂ) (r : R) :
    schurFlagRowPivotBlock a (Q*T) r = Tᵀ * schurFlagRowPivotBlock a Q r := by
  ext j i
  change (Q*T) (a r i) j = (Tᵀ * schurFlagRowPivotBlock a Q r) j i
  simp only [Matrix.mul_apply,Matrix.transpose_apply,schurFlagRowPivotBlock,Matrix.of_apply]
  exact Finset.sum_congr rfl (fun _ _ ↦ mul_comm _ _)

omit [DecidableRel S] in
theorem schurFlagSplitConstraint_mul (Q : V) (T : Matrix (Fin k) (Fin k) ℂ) (r : R) :
    schurFlagSplitConstraint S q (Q*T) r = Tᵀ * schurFlagSplitConstraint S q Q r := by
  ext j (i|i)
  · change (Q*T) (schurFlagSupportedPivotEmbedding S q r i) j = _
    simp only [Matrix.mul_apply,Matrix.transpose_apply,schurFlagSplitConstraint,
      constraintPivotMatrix,Matrix.of_apply,Sum.elim_inl,schurFlagRowPivotBlock]
    exact Finset.sum_congr rfl (fun _ _ ↦ mul_comm _ _)
  · change (Q*T) i.val.val j = _
    simp only [Matrix.mul_apply,Matrix.transpose_apply,schurFlagSplitConstraint,
      constraintPivotMatrix,Matrix.of_apply,Sum.elim_inr,schurFlagFreeRowAction]
    exact Finset.sum_congr rfl (fun _ _ ↦ mul_comm _ _)

theorem schurFlagSplitConstraint_gram_ne_zero (Q : V) (r : R)
    (hV : (schurFlagRowPivotBlock (schurFlagSupportedPivotEmbedding S q) Q r).det ≠ 0) :
    ((schurFlagSplitConstraint S q Q r) * (schurFlagSplitConstraint S q Q r)ᴴ).det ≠ 0 := by
  let P := schurFlagRowPivotBlock (schurFlagSupportedPivotEmbedding S q) Q r
  let C := schurFlagFreeRowAction S q Q r
  have hM : P * (P⁻¹ * C) = C := by
    rw [← Matrix.mul_assoc,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hV),Matrix.one_mul]
  have h := det_constraintPivotMatrix_gram_ne_zero P (P⁻¹*C) hV
  dsimp only at h
  rwa [hM] at h

theorem schurFlagRowRegression_eq_intrinsic (σ : ℝ≥0) (Q : V) (A : Matrix (Fin k) (Fin k) ℂ)
    (hQ : ∀ r, (schurFlagRowPivotBlock (schurFlagSupportedPivotEmbedding S q) Q r).det ≠ 0) :
    schurFlagRowRegression S q (σ := σ) Q A =
      (Measure.pi (fun r : R ↦ Measure.pi (fun _ : Fin k ⊕ SchurFlagFreeLabel S q r ↦ circularGaussian σ))).map
        (fun (u : SchurFlagSplitRows S q) r ↦
          u r - gaussianConstraintLift (schurFlagSplitConstraint S q Q r)
            (schurFlagSplitConstraint S q Q r *ᵥ u r) +
          gaussianConstraintLift (schurFlagSplitConstraint S q Q r) ((Q*A) r)) := by
  unfold schurFlagRowRegression
  dsimp only
  congr 1
  funext u r
  let P := schurFlagRowPivotBlock (schurFlagSupportedPivotEmbedding S q) Q r
  let C := schurFlagFreeRowAction S q Q r
  let B := P⁻¹*C
  have hM : P * B = C := by
    change P * (P⁻¹*C) = C
    rw [← Matrix.mul_assoc,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (hQ r)),Matrix.one_mul]
  have h := kernelCoordinateProjection_constraintKernelGraph P B (hQ r) (u r)
  dsimp only at h
  change _ + gaussianConstraintLift (constraintPivotMatrix P (P*B)) ((Q*A) r) = _
  rw [h,hM]
  rfl

theorem schurFlagRowBasis_target (Q : V) (A T : Matrix (Fin k) (Fin k) ℂ)
    (hT : T.det ≠ 0) (r : R) :
    ((Q*T)*A) r = Tᵀ *ᵥ ((Q*((T*A)*T⁻¹)) r) := by
  have hM : (Q*((T*A)*T⁻¹))*T = (Q*T)*A := by
    rw [Matrix.mul_assoc Q,Matrix.nonsing_inv_mul_cancel_right T (T*A) (isUnit_iff_ne_zero.mpr hT),
      ← Matrix.mul_assoc]
  rw [← hM]
  funext j
  simp only [Matrix.mul_apply,Matrix.mulVec,dotProduct,Matrix.transpose_apply]
  exact Finset.sum_congr rfl (fun _ _ ↦ mul_comm _ _)

theorem schurFlagRowRegression_mul (σ : ℝ≥0) (Q : V) (A T : Matrix (Fin k) (Fin k) ℂ)
    (hT : T.det ≠ 0)
    (hQ : ∀ r, (schurFlagRowPivotBlock (schurFlagSupportedPivotEmbedding S q) Q r).det ≠ 0) :
    schurFlagRowRegression S q (σ := σ) (Q*T) A =
      schurFlagRowRegression S q (σ := σ) Q ((T*A)*T⁻¹) := by
  have hQ' (r : R) : (schurFlagRowPivotBlock (schurFlagSupportedPivotEmbedding S q) (Q*T) r).det ≠ 0 := by
    rw [schurFlagRowPivotBlock_mul,Matrix.det_mul,Matrix.det_transpose]
    exact mul_ne_zero hT (hQ r)
  rw [schurFlagRowRegression_eq_intrinsic S q σ (Q*T) A hQ',
    schurFlagRowRegression_eq_intrinsic S q σ Q _ hQ]
  congr 1
  funext u r
  rw [schurFlagSplitConstraint_mul,schurFlagRowBasis_target Q A T hT r]
  exact gaussianConstraintRegression_left_mul Tᵀ (schurFlagSplitConstraint S q Q r)
    (by rwa [Matrix.det_transpose]) (((Q*((T*A)*T⁻¹)) r)) (u r)

theorem schurFlagRowConstraintDensity_mul (σ : ℝ≥0) (Q : V) (A T : Matrix (Fin k) (Fin k) ℂ)
    (hT : T.det ≠ 0)
    (hQ : ∀ r, (schurFlagRowPivotBlock (schurFlagSupportedPivotEmbedding S q) Q r).det ≠ 0) :
    schurFlagRowConstraintDensity S q σ (Q*T) A =
      (ENNReal.ofReal (‖T.det‖ ^ (2*(k+m))))⁻¹ *
        schurFlagRowConstraintDensity S q σ Q ((T*A)*T⁻¹) := by
  unfold schurFlagRowConstraintDensity
  change (∏ r : R, gaussianConstraintRowDensity σ (schurFlagSplitConstraint S q (Q*T) r) (((Q*T)*A) r)) =
    (ENNReal.ofReal (‖T.det‖ ^ (2*(k+m))))⁻¹ *
      ∏ r : R, gaussianConstraintRowDensity σ (schurFlagSplitConstraint S q Q r) ((Q*((T*A)*T⁻¹)) r)
  have h (r : R) := gaussianConstraintRowDensity_left_mul (σ := σ) Tᵀ
    (schurFlagSplitConstraint S q Q r) (by rwa [Matrix.det_transpose])
    (schurFlagSplitConstraint_gram_ne_zero S q Q r (hQ r)) ((Q*((T*A)*T⁻¹)) r)
  simp_rw [schurFlagSplitConstraint_mul S q Q T,schurFlagRowBasis_target Q A T hT,h,Matrix.det_transpose]
  rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_sum]
  simp only [Fintype.card_fin]
  rw [← ENNReal.inv_pow,pow_mul,ENNReal.ofReal_pow (sq_nonneg _)]

end NHBandPoisson
