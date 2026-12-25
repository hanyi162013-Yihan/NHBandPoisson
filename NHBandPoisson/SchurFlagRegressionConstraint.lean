module

public import NHBandPoisson.SchurFlagRowBasisChange
public import NHBandPoisson.SchurFlagRingRegressionCoarea

/-! The affine Gaussian regression draw satisfies every prescribed Schur
row equation. -/

@[expose] public noncomputable section

open Matrix MeasureTheory
open scoped Matrix.Norms.Elementwise NNReal ENNReal

namespace NHBandPoisson

variable {k m : ℕ}
local notation "R" => Fin k ⊕ Fin m
local notation "V" => Matrix R (Fin k) ℂ
variable (S : (Fin k ⊕ Fin m) → (Fin k ⊕ Fin m) → Prop) [DecidableRel S]
variable (q : SchurFlagSupportedPivots (k := k) S)

theorem schurFlagSplitRowsMatrix_mul (Q : V) (x : SchurFlagSplitRows S q) (r : R) :
    (schurFlagSplitRowsMatrix S q x * Q) r = schurFlagSplitConstraint S q Q r *ᵥ x r := by
  let a := schurFlagSupportedPivotEmbedding S q
  let p (r : R) (j : Fin k) := x r (.inl j)
  let b (r : R) (j : SchurFlagFreeLabel S q r) := x r (.inr j)
  have h : schurFlagSplitRowsMatrix S q x = schurFlagFreeMatrix S q b + schurFlagInsertPivots a p := by
    unfold schurFlagSplitRowsMatrix schurFlagSplitMatrix
    rw [LinearEquiv.symm_apply_apply]
  rw [h,Matrix.add_mul,schurFlagInsertPivots_mul]
  change (schurFlagFreeMatrix S q b * Q) r + (schurFlagRowPivotBlock a Q r) *ᵥ p r = _
  rw [schurFlagFreeMatrix_mul_apply]
  have hC : schurFlagSplitConstraint S q Q r =
      Matrix.fromCols (schurFlagRowPivotBlock a Q r) (schurFlagFreeRowAction S q Q r) := rfl
  rw [hC,Matrix.fromCols_mulVec]
  change _ = (schurFlagRowPivotBlock a Q r) *ᵥ p r + schurFlagFreeRowAction S q Q r *ᵥ b r
  exact add_comm _ _

theorem ae_schurFlagRowRegression_constraints (σ : ℝ≥0) (Q : V) (A : Matrix (Fin k) (Fin k) ℂ)
    (hQ : ∀ r, (schurFlagRowPivotBlock (schurFlagSupportedPivotEmbedding S q) Q r).det ≠ 0) :
    ∀ᵐ y ∂schurFlagRowRegression S q (σ := σ) Q A, schurFlagSplitRowsMatrix S q y * Q = Q * A := by
  rw [schurFlagRowRegression_eq_intrinsic S q σ Q A hQ]
  let C (r : R) := schurFlagSplitConstraint S q Q r
  let H (u : SchurFlagSplitRows S q) (r : R) :=
    u r - gaussianConstraintLift (C r) (C r *ᵥ u r) + gaussianConstraintLift (C r) ((Q*A) r)
  have hH : Measurable H := by
    apply Measurable.of_eval
    intro r
    have h₁ : Continuous (fun u : SchurFlagSplitRows S q ↦ u r) := continuous_apply r
    have h₂ : Continuous (fun v : Fin k → ℂ ↦ gaussianConstraintLift (C r) v) :=
      continuous_const.matrix_mulVec (continuous_const.matrix_mulVec continuous_id)
    exact ((h₁.sub (h₂.comp (continuous_const.matrix_mulVec h₁))).add continuous_const).measurable
  let μ := Measure.pi (fun r : R ↦ Measure.pi (fun _ : Fin k ⊕ SchurFlagFreeLabel S q r ↦ circularGaussian σ))
  have hMeas : MeasurableSet {y : SchurFlagSplitRows S q | schurFlagSplitRowsMatrix S q y * Q = Q * A} := by
    have hM : Measurable (fun y : SchurFlagSplitRows S q ↦ schurFlagSplitRowsMatrix S q y * Q) :=
      (continuous_id.matrix_mul continuous_const).measurable.comp (measurable_schurFlagSplitRowsMatrix S q)
    rw [show {y : SchurFlagSplitRows S q | schurFlagSplitRowsMatrix S q y * Q = Q * A} =
      ⋂ r : R, ⋂ i : Fin k, {y | (schurFlagSplitRowsMatrix S q y * Q) r i = (Q*A) r i}
      by ext y; simp only [Set.mem_ofPred_eq,Set.mem_iInter]; exact Matrix.ext_iff.symm]
    exact MeasurableSet.iInter (fun r ↦ MeasurableSet.iInter (fun i ↦
      measurableSet_eq_fun (hM.eval_matrix (i := r) (j := i)) measurable_const))
  change ∀ᵐ y ∂μ.map H, schurFlagSplitRowsMatrix S q y * Q = Q * A
  rw [ae_map_iff hH.aemeasurable hMeas]
  apply Filter.Eventually.of_forall
  intro u
  ext r j
  have hGram := schurFlagSplitConstraint_gram_ne_zero S q Q r (hQ r)
  have hu : C r *ᵥ H u r = (Q*A) r := by
    unfold H
    rw [Matrix.mulVec_add,Matrix.mulVec_sub,
      gaussianConstraintLift_right_inverse _ hGram,gaussianConstraintLift_right_inverse _ hGram,
      sub_self,zero_add]
  exact congrFun ((schurFlagSplitRowsMatrix_mul S q Q (H u) r).trans hu) j

end NHBandPoisson
