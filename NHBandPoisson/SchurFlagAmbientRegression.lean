module

public import NHBandPoisson.SchurFlagHaarIntensityDensity
public import NHBandPoisson.SchurFlagCovariance
public import NHBandPoisson.EntryMarginals
public import NHBandPoisson.RingVarianceProfile

/-! Ambient row formulas for the affine Gaussian regression in the Schur flag. -/

@[expose] public noncomputable section

open Matrix MeasureTheory
open scoped Matrix.Norms.Elementwise NNReal BigOperators ComplexConjugate

namespace NHBandPoisson

variable {k m : ℕ}
local notation "R" => Fin k ⊕ Fin m
local notation "V" => Matrix R (Fin k) ℂ
local notation "A" => Matrix (Fin k) (Fin k) ℂ
variable (S : (Fin k ⊕ Fin m) → (Fin k ⊕ Fin m) → Prop) [DecidableRel S]
variable (q : SchurFlagSupportedPivots (k := k) S)
local notation "Label[" r "]" => (Fin k ⊕ SchurFlagFreeLabel S q r)

def schurFlagRowSupportProjection (r : R) : Matrix R R ℂ :=
  Matrix.diagonal (fun j ↦ if S r j then 1 else 0)

def schurFlagRowInsertion (r : R) : Matrix R Label[r] ℂ :=
  Matrix.of (fun j a ↦ if j = (schurFlagSupportedRowEquiv S q r a).val then 1 else 0)

private theorem schurFlagRowInsertion_mulVec (r : R) (y : Label[r] → ℂ) (j : R) :
    (schurFlagRowInsertion S q r *ᵥ y) j =
      if h : S r j then y ((schurFlagSupportedRowEquiv S q r).symm ⟨j,h⟩) else 0 := by
  classical
  rw [Matrix.mulVec,dotProduct]
  by_cases hj : S r j
  · let e := schurFlagSupportedRowEquiv S q r
    let a := e.symm ⟨j,hj⟩
    have ha : e a = ⟨j,hj⟩ := e.apply_symm_apply _
    rw [dite_eq_left hj,Finset.sum_eq_single a]
    · have hval : (e a).val = j := congrArg Subtype.val ha
      change (if j = (e a).val then 1 else 0) * y a = y a
      rw [hval,ite_eq_left rfl,one_mul]
    · intro b _ hb
      have hne : j ≠ (e b).val := by
        intro h
        exact hb (e.injective ((Subtype.ext h.symm).trans ha.symm))
      simp [schurFlagRowInsertion,e,hne]
    · simp
  · rw [dite_eq_right hj]
    apply Finset.sum_eq_zero
    intro a _
    have hne : j ≠ (schurFlagSupportedRowEquiv S q r a).val := by
      rintro rfl
      exact hj (schurFlagSupportedRowEquiv S q r a).property
    simp [schurFlagRowInsertion,hne]

omit [DecidableRel S] in
theorem schurFlagRowInsertion_transpose_mulVec (r : R) (x : R → ℂ) :
    (schurFlagRowInsertion S q r)ᵀ *ᵥ x =
      fun a ↦ x (schurFlagSupportedRowEquiv S q r a).val := by
  funext a
  simp [Matrix.mulVec,dotProduct,schurFlagRowInsertion]

omit [DecidableRel S] in
theorem schurFlagRowInsertion_conjTranspose (r : R) :
    (schurFlagRowInsertion S q r)ᴴ = (schurFlagRowInsertion S q r)ᵀ := by
  ext a j
  simp only [Matrix.conjTranspose_apply,Matrix.transpose_apply,schurFlagRowInsertion,Matrix.of_apply]
  split_ifs <;> simp

theorem schurFlagRowInsertion_mul_transpose (r : R) :
    schurFlagRowInsertion S q r * (schurFlagRowInsertion S q r)ᵀ =
      schurFlagRowSupportProjection S r := by
  ext j l
  change ((schurFlagRowInsertion S q r * (schurFlagRowInsertion S q r)ᵀ).col l) j = _
  rw [← Matrix.mulVec_single_one,← Matrix.mulVec_mulVec,schurFlagRowInsertion_transpose_mulVec,
    schurFlagRowInsertion_mulVec]
  by_cases h : S r j
  · simp [h,schurFlagRowSupportProjection,Matrix.diagonal_apply,Pi.single_apply]
  · simp [h,schurFlagRowSupportProjection,Matrix.diagonal_apply]

theorem schurFlagRowSupportProjection_transpose (r : R) :
    (schurFlagRowSupportProjection S r)ᵀ = schurFlagRowSupportProjection S r := by
  exact Matrix.diagonal_transpose _

theorem schurFlagSplitRowsMatrix_eq_rowInsertion (y : SchurFlagSplitRows S q) (r : R) :
    schurFlagSplitRowsMatrix S q y r = schurFlagRowInsertion S q r *ᵥ y r := by
  funext j
  rw [schurFlagRowInsertion_mulVec]
  unfold schurFlagSplitRowsMatrix schurFlagSplitMatrix
  rw [LinearEquiv.symm_apply_apply]
  let p : SchurFlagRows R k × SchurFlagFreeRows S q :=
    (fun r a ↦ y r (.inl a),fun r a ↦ y r (.inr a))
  change (schurFlagFreeMatrix S q p.2 + schurFlagInsertPivots
    (schurFlagSupportedPivotEmbedding S q) p.1) r j = _
  rw [← assembleSchurFlagSupportedRows_join]
  simp only [assembleSchurFlagSupportedRows,Matrix.of_apply]
  by_cases h : S r j
  · simp only [dite_eq_left h]
    change Sum.elim (fun a ↦ y r (.inl a)) (fun a ↦ y r (.inr a))
      ((schurFlagSupportedRowEquiv S q r).symm ⟨j,h⟩) = _
    cases (schurFlagSupportedRowEquiv S q r).symm (⟨j,h⟩ : SchurFlagActiveLabel S r) <;> rfl
  · simp [h]

omit [DecidableRel S] in
theorem schurFlagSplitConstraint_eq_rowInsertion (Q : V) (r : R) :
    schurFlagSplitConstraint S q Q r = Qᵀ * schurFlagRowInsertion S q r := by
  ext a b
  rw [Matrix.mul_apply]
  simp only [Matrix.transpose_apply,schurFlagRowInsertion,Matrix.of_apply,mul_ite,mul_one,mul_zero,
    Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  cases b <;> rfl

def schurFlagSplitAmbientNoise (x : Matrix R R ℂ) : SchurFlagSplitRows S q :=
  fun r a ↦ x r (schurFlagSupportedRowEquiv S q r a).val

/-- The actual affine regression under a full array of ambient iid coordinates.
The row formula uses the same band covariance as the coarea weight. -/
theorem schurFlagSplitRowsMatrix_intrinsicRegression_ambient (Q : V) (B : A) (x : Matrix R R ℂ) (r : R) :
    schurFlagSplitRowsMatrix S q (schurFlagIntrinsicRegressionMap S q (Q,B)
        (schurFlagSplitAmbientNoise S q x)) r =
      (x r ᵥ* flagRowResidualCovariance (schurFlagRowSupportProjection S r) Q) +
      ((Q*B) r ᵥ* ((flagConstraintCovariance (schurFlagRowSupportProjection S r) Q)⁻¹ *
        Qᴴ * schurFlagRowSupportProjection S r)) := by
  let E := schurFlagRowInsertion S q r
  let P := schurFlagRowSupportProjection S r
  let C := schurFlagSplitConstraint S q Q r
  let G := flagConstraintCovariance P Q
  have hE : E * Eᵀ = P := schurFlagRowInsertion_mul_transpose S q r
  have hC : C = Qᵀ * E := schurFlagSplitConstraint_eq_rowInsertion S q Q r
  have hP : Pᵀ = P := schurFlagRowSupportProjection_transpose S r
  have hRight : C * Eᵀ = (P * Q)ᵀ := by rw [hC, Matrix.mul_assoc, hE, Matrix.transpose_mul, hP]
  have hLeft : E * Cᴴ = (Qᴴ * P)ᵀ := by
    rw [hC,Matrix.conjTranspose_mul,← Matrix.mul_assoc,
      schurFlagRowInsertion_conjTranspose S q r,hE,Matrix.transpose_mul,hP]
    rfl
  have hGram : C * Cᴴ = Gᵀ := by
    conv_lhs => arg 1; rw [hC]
    rw [Matrix.mul_assoc,hLeft]
    unfold G flagConstraintCovariance
    simp only [Matrix.transpose_mul,Matrix.mul_assoc]
  have hNoise : schurFlagSplitAmbientNoise S q x r = Eᵀ *ᵥ x r :=
    (schurFlagRowInsertion_transpose_mulVec S q r (x r)).symm
  rw [schurFlagSplitRowsMatrix_eq_rowInsertion]
  change E *ᵥ (_ - gaussianConstraintLift C (C *ᵥ _) + gaussianConstraintLift C ((Q*B) r)) = _
  simp only [hNoise,gaussianConstraintLift,Matrix.mulVec_add,Matrix.mulVec_sub,Matrix.mulVec_mulVec]
  simp only [hE,← Matrix.mul_assoc E Cᴴ,hLeft,hGram,hRight]
  simp only [← Matrix.transpose_nonsing_inv,← Matrix.transpose_mul,Matrix.mul_assoc,
    ← Matrix.vecMul_transpose, Matrix.transpose_transpose, hP]
  rw [flagRowResidualCovariance,Matrix.vecMul_sub]
  simp only [P,G,Matrix.mul_assoc]

section BlockNoise

variable {J : Type*} [Fintype J]

def schurFlagBandGaussianArray (b : R → J) (c : ℝ) (g : J × (R × R) → ℂ) :
    Matrix R R ℂ :=
  Matrix.of (fun r j ↦ (c : ℂ) * g (b r,(r,j)))

theorem measurePreserving_schurFlagSplitBandGaussian
    (b : R → J) (c : ℝ) (σ : ℝ≥0) :
    MeasurePreserving (schurFlagSplitAmbientNoise S q ∘ schurFlagBandGaussianArray b c)
      (Measure.pi (fun _ : J × (R × R) ↦ circularGaussian σ))
      (schurFlagRegressionSampleLaw S q (⟨c^2,sq_nonneg c⟩ * σ)) := by
  let I := Σ r : R, Label[r]
  let e : I ↪ J × (R × R) := {
    toFun := fun a ↦ (b a.1,(a.1,(schurFlagSupportedRowEquiv S q a.1 a.2).val))
    inj' := by
      rintro ⟨r,i⟩ ⟨r',j⟩ h
      have hr := congrArg (fun p : J × (R × R) ↦ p.2.1) h
      change r = r' at hr
      subst r'
      have hj := congrArg (fun p : J × (R × R) ↦ p.2.2) h
      have hLabel := (schurFlagSupportedRowEquiv S q r).injective (Subtype.ext hj)
      cases hLabel
      rfl
  }
  have hE := measurePreserving_pi_restrict_embedding e (circularGaussian σ)
  let scale (x : I → ℂ) (a : I) := (c : ℂ) * x a
  have hMeas : Measurable (fun x : ℂ ↦ (c : ℂ) * x) :=
    (continuous_const.mul continuous_id).measurable
  have hScale : MeasurePreserving scale (Measure.pi (fun _ : I ↦ circularGaussian σ))
      (Measure.pi (fun _ : I ↦ circularGaussian (⟨c^2,sq_nonneg c⟩ * σ))) := by
    refine ⟨Measurable.of_eval (fun a ↦ hMeas.comp (measurable_pi_apply a)),?_⟩
    rw [show (Measure.pi (fun _ : I ↦ circularGaussian σ)).map scale =
      Measure.pi (fun _ : I ↦ (circularGaussian σ).map (fun x : ℂ ↦ (c : ℂ)*x)) from
      Measure.pi_map_pi (fun _ ↦ hMeas.aemeasurable), circularGaussian_map_real_mul]
  have hC := measurePreserving_piCurry
    (fun (r : R) (_ : Label[r]) ↦ circularGaussian (⟨c^2,sq_nonneg c⟩ * σ))
  exact hC.comp (hScale.comp hE)

end BlockNoise

end NHBandPoisson
