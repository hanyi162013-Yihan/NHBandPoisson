module

public import NHBandPoisson.CrossoverArcNoncentralRowLikelihood
public import NHBandPoisson.CrossoverRankOneProjectedSpatialLikelihood
public import NHBandPoisson.SchurFlagRingSpatialConstraintDensity

/-! Translation on an ordered Schur fibre at arbitrary rank. The
spatial row targets carry the normal component of the shift, and
the independent Gaussian coordinates absorb the tangential component. -/

@[expose] public noncomputable section

open Matrix MeasureTheory
open scoped ENNReal NNReal BigOperators

namespace NHBandPoisson

variable {k m : ℕ}
local notation "R" => Fin k ⊕ Fin m
local notation "V" => Matrix R (Fin k) ℂ
variable (S : (Fin k ⊕ Fin m) → (Fin k ⊕ Fin m) → Prop) [DecidableRel S]
variable (q : SchurFlagSupportedPivots (k := k) S)
local notation "Y" => SchurFlagSplitRows S q

def schurFlagSpatialRegressionRows (Q : V) (c : V) (x : Y) : Y :=
  fun i ↦
    let C := schurFlagSplitConstraint S q Q i
    x i-gaussianConstraintLift C (C *ᵥ x i)+gaussianConstraintLift C (c i)

def schurFlagSpatialRegressionMatrix (Q : V) (c : V) (x : Y) : Matrix R R ℂ :=
  schurFlagSplitRowsMatrix S q (schurFlagSpatialRegressionRows S q Q c x)

def schurFlagSpatialRowTargetDensity (σ : ℝ≥0) (Q c : V) : ℝ≥0∞ :=
  ∏ i,gaussianConstraintRowDensity σ (schurFlagSplitConstraint S q Q i) (c i)

theorem measurable_schurFlagSpatialRegressionRows (Q c : V) :
    Measurable (schurFlagSpatialRegressionRows S q Q c) := by
  let C (i : R) := schurFlagSplitConstraint S q Q i
  apply Measurable.of_eval
  intro i
  have h₁ : Continuous (fun x : Y ↦ x i) :=
    continuous_apply (A:=fun r : R ↦ (Fin k ⊕ SchurFlagFreeLabel S q r)→ℂ) i
  have h₂ : Continuous (fun v : Fin k→ℂ ↦ gaussianConstraintLift (C i) v) :=
    continuous_const.matrix_mulVec (continuous_const.matrix_mulVec continuous_id)
  exact ((h₁.sub (h₂.comp (continuous_const.matrix_mulVec h₁))).add
    (continuous_const (y:=gaussianConstraintLift (C i) (c i)))).measurable

theorem measurable_schurFlagSpatialRegressionMatrix (Q c : V) :
    Measurable (schurFlagSpatialRegressionMatrix S q Q c) :=
  (measurable_schurFlagSplitRowsMatrix S q).comp (measurable_schurFlagSpatialRegressionRows S q Q c)

theorem schurFlagSpatialRegressionRows_const_target (Q : V) (A : Matrix (Fin k) (Fin k) ℂ) (x : Y) :
    schurFlagSpatialRegressionRows S q Q (Q*A) x=schurFlagIntrinsicRegressionMap S q (Q,A) x := rfl

set_option maxHeartbeats 5000000 in
theorem lintegral_schurFlagSpatialRegression_noncentralShift
    {σ : ℝ≥0} (hσ : 0<σ) (Q c : V) (y : Y)
    (hQ : ∀ i,(schurFlagRowPivotBlock (schurFlagSupportedPivotEmbedding S q) Q i).det≠0)
    (F : Matrix R R ℂ→ℝ≥0∞) (hF : Measurable F) :
    let μ := schurFlagRegressionSampleLaw S q σ
    let Z := schurFlagSplitRowsMatrix S q y
    (∫⁻ x,schurFlagSpatialRowTargetDensity S q σ Q c*
      (schurFlagRegressionShiftLikelihood S q σ y (schurFlagSpatialRegressionRows S q Q c x)*
        F (schurFlagSpatialRegressionMatrix S q Q c x+Z)) ∂μ) =
      schurFlagSpatialRowTargetDensity S q σ Q (c+Z*Q)*
        ∫⁻ x,F (schurFlagSpatialRegressionMatrix S q Q (c+Z*Q) x) ∂μ := by
  intro μ Z
  let C (i : R) := schurFlagSplitConstraint S q Q i
  let P := schurFlagSpatialRegressionRows S q Q 0
  let D (b : V) := schurFlagSpatialRowTargetDensity S q σ Q b
  let L := schurFlagRegressionShiftLikelihood S q σ
  let G (x : Y) := F (schurFlagSpatialRegressionMatrix S q Q (c+Z*Q) x)
  have hGram (i : R) : (C i*(C i)ᴴ).det≠0 :=
    schurFlagSplitConstraint_gram_ne_zero S q Q i (hQ i)
  have hP (x : Y) (i : R) : P x i=x i-gaussianConstraintLift (C i) (C i *ᵥ x i) := by
    change x i-gaussianConstraintLift (C i) (C i *ᵥ x i)+gaussianConstraintLift (C i) 0=_
    simp only [gaussianConstraintLift,Matrix.mulVec_zero,add_zero]
  have hKer (x : Y) (i : R) : C i *ᵥ P x i=0 := by
    rw [hP,Matrix.mulVec_sub,gaussianConstraintLift_right_inverse _ (hGram i),sub_self]
  have hFix : P (P y)=P y := by
    funext i
    rw [hP (P y),hKer]
    simp only [gaussianConstraintLift,Matrix.mulVec_zero,sub_zero]
  have hAdd (x z : Y) : P (x+z)=P x+P z := by
    funext i
    simp only [hP,Pi.add_apply,gaussianConstraintLift,Matrix.mulVec_add]
    abel
  have hCy (i : R) : C i *ᵥ y i=(Z*Q) i :=
    (schurFlagSplitRowsMatrix_mul S q Q y i).symm
  have hRows (b : V) (x : Y) (i : R) :
      schurFlagSpatialRegressionRows S q Q b x i=P x i+gaussianConstraintLift (C i) (b i) := by
    rw [hP]
    rfl
  have hMove (x : Y) : schurFlagSpatialRegressionRows S q Q (c+Z*Q) (x+P y)=
      schurFlagSpatialRegressionRows S q Q c x+y := by
    funext i
    simp only [Pi.add_apply]
    rw [hRows,hRows,hAdd,hFix]
    change P x i+P y i+gaussianConstraintLift (C i) (c i+(Z*Q) i)=
      P x i+gaussianConstraintLift (C i) (c i)+y i
    simp only [gaussianConstraintLift,Matrix.mulVec_add]
    have hPy := hP y i
    rw [hCy] at hPy
    unfold gaussianConstraintLift at hPy
    rw [hPy]
    abel
  have hMoveMatrix (x : Y) : schurFlagSpatialRegressionMatrix S q Q c x+Z=
      schurFlagSpatialRegressionMatrix S q Q (c+Z*Q) (x+P y) := by
    unfold schurFlagSpatialRegressionMatrix
    rw [hMove,schurFlagSplitRowsMatrix_add]
  have hWeight (x : Y) : D c*L y (schurFlagSpatialRegressionRows S q Q c x)=
      D (c+Z*Q)*L (P y) x := by
    unfold D L schurFlagSpatialRowTargetDensity schurFlagRegressionShiftLikelihood
    rw [← Finset.prod_mul_distrib,← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    have h := gaussianConstraintRowDensity_mul_noncentralProjectedShift σ (C i)
      (hGram i) (c i) (y i) (P x i) (hKer x i)
    dsimp only at h
    rw [hCy] at h
    have hProj := prod_circularGaussianShiftLikelihood_eq_projected σ (C i)
      (hGram i) (P y i) (x i) (hKer y i)
    change (∏ j,circularGaussianShiftLikelihood σ (P y i j) (x i j))=
      ∏ j,circularGaussianShiftLikelihood σ (P y i j) ((x i-gaussianConstraintLift (C i) (C i *ᵥ x i)) j) at hProj
    rw [← hP x i] at hProj
    change gaussianConstraintRowDensity σ (C i) (c i)*
      (∏ j,circularGaussianShiftLikelihood σ (y i j) (schurFlagSpatialRegressionRows S q Q c x i j))=
      gaussianConstraintRowDensity σ (C i) (c i+(Z*Q) i)*
        (∏ j,circularGaussianShiftLikelihood σ (P y i j) (x i j))
    rw [hRows,hProj,hP y i,hCy]
    exact h
  have hG : Measurable G := hF.comp (measurable_schurFlagSpatialRegressionMatrix S q Q (c+Z*Q))
  have hT : Measurable (fun x : Y ↦ x+P y) := measurable_id.add measurable_const
  have hT' : Measurable (fun x : Y ↦ x-P y) := measurable_id.sub measurable_const
  have hLik : Measurable (L (P y)) := measurable_schurFlagRegressionShiftLikelihood S q σ (P y)
  have hGShift : Measurable (fun x : Y ↦ G (x+P y)) := hG.comp hT
  have hTranslate : (∫⁻ x,L (P y) x*G (x+P y) ∂μ)=∫⁻ x,G x ∂μ := by
    have hMap := map_schurFlagRegressionSampleLaw_sub_eq_withDensity S q hσ (P y)
    change μ.map (fun x : Y ↦ x-P y)=μ.withDensity (L (P y)) at hMap
    change (∫⁻ x,(L (P y)*(fun z : Y ↦ G (z+P y))) x ∂μ)=_
    rw [← lintegral_withDensity_eq_lintegral_mul μ hLik hGShift,← hMap,lintegral_map hGShift hT']
    apply lintegral_congr
    intro x
    rw [sub_add_cancel]
  calc
    _ = ∫⁻ x,D (c+Z*Q)*(L (P y) x*G (x+P y)) ∂μ := by
      apply lintegral_congr
      intro x
      change D c*(L y (schurFlagSpatialRegressionRows S q Q c x)*
        F (schurFlagSpatialRegressionMatrix S q Q c x+Z))=_
      rw [← mul_assoc,hWeight,hMoveMatrix,mul_assoc]
    _ = _ := by
      have hMeas : Measurable (fun x : Y ↦ L (P y) x*G (x+P y)) := hLik.mul hGShift
      rw [lintegral_const_mul _ hMeas,hTranslate]

end NHBandPoisson
