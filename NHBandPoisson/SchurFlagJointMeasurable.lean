module

public import NHBandPoisson.SchurFlagRingHaarCoarea

/-! Joint measurability of the Gaussian regression and its determinant
moment in orthonormal Schur coordinates. -/

@[expose] public noncomputable section

open Matrix MeasureTheory
open scoped Matrix.Norms.Elementwise ENNReal NNReal BigOperators

namespace NHBandPoisson

private theorem measurable_matrixProduct {Ω I J K : Type*} [MeasurableSpace Ω] [Fintype J]
    {F : Ω → Matrix I J ℂ} {G : Ω → Matrix J K ℂ} (hF : Measurable F) (hG : Measurable G) :
    Measurable (fun x ↦ F x * G x) := by
  apply Measurable.of_eval_matrix
  intro i k
  simp only [Matrix.mul_apply]
  exact Finset.measurable_fun_sum _ (fun j _ ↦
    (hF.eval_matrix (i := i) (j := j)).mul (hG.eval_matrix (i := j) (j := k)))

private theorem measurable_matrixMulVec {Ω I J : Type*} [MeasurableSpace Ω] [Fintype J]
    {F : Ω → Matrix I J ℂ} {g : Ω → J → ℂ} (hF : Measurable F) (hg : Measurable g) :
    Measurable (fun x ↦ F x *ᵥ g x) := by
  apply Measurable.of_eval
  intro i
  simp only [Matrix.mulVec,dotProduct]
  exact Finset.measurable_fun_sum _ (fun j _ ↦
    (hF.eval_matrix (i := i) (j := j)).mul (hg.eval (a := j)))

theorem measurable_gaussianConstraintLift_family {Ω I J : Type*} [MeasurableSpace Ω]
    [Fintype I] [Fintype J] [DecidableEq I]
    {C : Ω → Matrix I J ℂ} {b : Ω → I → ℂ} (hC : Measurable C) (hb : Measurable b) :
    Measurable (fun x ↦ gaussianConstraintLift (C x) (b x)) := by
  have hCt : Measurable (fun x ↦ (C x)ᴴ) :=
    (continuous_id.matrix_conjTranspose.measurable).comp hC
  have hG := measurable_matrixProduct hC hCt
  exact measurable_matrixMulVec hCt (measurable_matrixMulVec (measurable_complexMatrixInverse.comp hG) hb)

theorem measurable_gaussianConstraintRowDensity_family {Ω I J : Type*} [MeasurableSpace Ω]
    [Fintype I] [Fintype J] [DecidableEq I] (σ : ℝ≥0)
    {C : Ω → Matrix I J ℂ} {b : Ω → I → ℂ} (hC : Measurable C) (hb : Measurable b) :
    Measurable (fun x ↦ gaussianConstraintRowDensity σ (C x) (b x)) := by
  have hCt : Measurable (fun x ↦ (C x)ᴴ) :=
    (continuous_id.matrix_conjTranspose.measurable).comp hC
  have hG := measurable_matrixProduct hC hCt
  have hInv := measurable_matrixMulVec (measurable_complexMatrixInverse.comp hG) hb
  have hA : Measurable (fun x ↦ (star (b x) ⬝ᵥ ((C x * (C x)ᴴ)⁻¹ *ᵥ b x)).re) := by
    apply Complex.continuous_re.measurable.comp
    simp only [dotProduct]
    exact Finset.measurable_fun_sum _ (fun i _ ↦
      (Complex.continuous_conj.measurable.comp (hb.eval (a := i))).mul (hInv.eval (a := i)))
  have hd : Measurable (fun x ↦ (C x * (C x)ᴴ).det.re) :=
    Complex.continuous_re.measurable.comp (continuous_id.matrix_det.measurable.comp hG)
  exact ENNReal.measurable_ofReal.comp
    (((Real.continuous_exp.measurable.comp (hA.neg.div_const _)).const_mul _).div hd)

variable {k m : ℕ}
local notation "R" => Fin k ⊕ Fin m
local notation "V" => Matrix R (Fin k) ℂ
local notation "A" => Matrix (Fin k) (Fin k) ℂ
local notation "Z" => Fin k → ℂ
local notation "P" => FlagLowerEntry k → ℂ
variable (S : (Fin k ⊕ Fin m) → (Fin k ⊕ Fin m) → Prop) [DecidableRel S]
variable (q : SchurFlagSupportedPivots (k := k) S)

omit [DecidableRel S] in
theorem measurable_schurFlagSplitConstraint (r : R) :
    Measurable (fun X : V ↦ schurFlagSplitConstraint S q X r) := by
  apply Measurable.of_eval_matrix
  intro i j
  cases j with
  | inl a =>
    change Measurable (fun X : V ↦ X (schurFlagSupportedPivotEmbedding S q r a) i)
    exact measurable_id.eval_matrix
  | inr b =>
    change Measurable (fun X : V ↦ X b.val.val i)
    exact measurable_id.eval_matrix

theorem measurable_schurFlagRowConstraintDensity (σ : ℝ≥0) :
    Measurable (fun p : V × A ↦ schurFlagRowConstraintDensity S q σ p.1 p.2) := by
  unfold schurFlagRowConstraintDensity
  apply Finset.measurable_fun_prod
  intro r _
  exact measurable_gaussianConstraintRowDensity_family σ
    ((measurable_schurFlagSplitConstraint S q r).comp measurable_fst)
    ((measurable_matrixProduct measurable_fst measurable_snd).eval (a := r))

def schurFlagIntrinsicRegressionMap (p : V × A) (u : SchurFlagSplitRows S q) :
    SchurFlagSplitRows S q :=
  fun r ↦ u r - gaussianConstraintLift (schurFlagSplitConstraint S q p.1 r)
    (schurFlagSplitConstraint S q p.1 r *ᵥ u r) +
      gaussianConstraintLift (schurFlagSplitConstraint S q p.1 r) ((p.1*p.2) r)

theorem measurable_schurFlagIntrinsicRegressionMap :
    Measurable (fun p : (V × A) × SchurFlagSplitRows S q ↦ schurFlagIntrinsicRegressionMap S q p.1 p.2) := by
  apply Measurable.of_eval
  intro r
  let Ω := (V × A) × SchurFlagSplitRows S q
  have hC : Measurable (fun p : Ω ↦ schurFlagSplitConstraint S q p.1.1 r) :=
    (measurable_schurFlagSplitConstraint S q r).comp (measurable_fst.comp measurable_fst)
  have hu : Measurable (fun p : Ω ↦ p.2 r) := (measurable_pi_apply r).comp measurable_snd
  have hT : Measurable (fun p : Ω ↦ (p.1.1*p.1.2) r) :=
    (measurable_matrixProduct (measurable_fst.comp measurable_fst)
      (measurable_snd.comp measurable_fst)).eval (a := r)
  exact (hu.sub (measurable_gaussianConstraintLift_family hC (measurable_matrixMulVec hC hu))).add
    (measurable_gaussianConstraintLift_family hC hT)

theorem measurable_schurFlagUnitaryComplementDetWeight :
    Measurable (fun p : (ComplexUnitary R × Z) × Matrix R R ℂ ↦
      schurFlagUnitaryComplementDetWeight p.1.1 p.1.2 p.2) := by
  let Ω := (ComplexUnitary R × Z) × Matrix R R ℂ
  let U (p : Ω) := p.1.1.val
  let D (p : Ω) := (U p)ᴴ * p.2 * U p
  have hU : Measurable U := measurable_subtype_coe.comp (measurable_fst.comp measurable_fst)
  have hD : Measurable D :=
    measurable_matrixProduct (measurable_matrixProduct (continuous_id.matrix_conjTranspose.measurable.comp hU)
      measurable_snd) hU
  unfold schurFlagUnitaryComplementDetWeight
  apply ENNReal.measurable_ofReal.comp
  apply Finset.measurable_fun_prod
  intro j _
  apply Measurable.pow_const
  apply Measurable.norm
  apply continuous_id.matrix_det.measurable.comp
  apply Measurable.of_eval_matrix
  intro r l
  change Measurable (fun p : Ω ↦ D p (.inr r) (.inr l) -
    p.1.2 j * (1 : Matrix (Fin m) (Fin m) ℂ) r l)
  exact (hD.eval_matrix (i := Sum.inr r) (j := Sum.inr l)).sub
    (((measurable_pi_apply j).comp (measurable_snd.comp measurable_fst)).mul_const _)

end NHBandPoisson
