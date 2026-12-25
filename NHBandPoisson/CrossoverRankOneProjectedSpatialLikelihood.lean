module

public import NHBandPoisson.CrossoverRankOneSpatialLikelihood
public import NHBandPoisson.CircularGaussianProjectedShift

/-! The spatial pin likelihood is a function of the physical centered
regression, since the orthogonal Gaussian components cancel. -/

@[expose] public noncomputable section

open MeasureTheory Matrix
open scoped NNReal ENNReal BigOperators

namespace NHBandPoisson

variable {l k m : ℕ}
local notation "R" => Fin 1 ⊕ Fin m
local notation "U" => ComplexUnitary R
variable (d : (Fin 1 ⊕ Fin m) ≃ Site (1+k) (l+1))
variable (q : SchurFlagSupportedPivots (k:=1) (schurFlagReindexedRingSupport d))
local notation "S" => schurFlagReindexedRingSupport d
local notation "Y" => SchurFlagSplitRows S q

set_option maxHeartbeats 1800000 in
theorem lintegral_crossoverRankOneSpatialRegressedMatrix_eq_projectedLikelihood
    {σ : ℝ≥0} (hσ : 0<σ) (a : R→ℂ) (u : U)
    (hu : ∀ i, (schurFlagRowPivotBlock (schurFlagSupportedPivotEmbedding S q)
      (schurFlagUnitaryColumns u) i).det≠0)
    (F : Matrix R R ℂ→ℝ≥0∞) (hF : Measurable F) :
    let μ := schurFlagRegressionSampleLaw S q σ
    let P := crossoverRankOneSpatialRows d q (fun _ ↦ 0) u
    let y := schurFlagSplitAmbientNoise S q (Matrix.diagonal a)
    (∫⁻ x, F (crossoverRankOneSpatialRegressedMatrix d q a u x-Matrix.diagonal a) ∂μ) =
      ∫⁻ x, schurFlagRegressionShiftLikelihood S q σ (P y) (P x) *
        F (crossoverRankOneRegressedMatrix d q 0 u x) ∂μ := by
  intro μ P y
  let Q : Matrix R (Fin 1) ℂ := schurFlagUnitaryColumns u
  let C (i : R) := schurFlagSplitConstraint S q Q i
  have hGram (i : R) : (C i*(C i)ᴴ).det ≠ 0 :=
    schurFlagSplitConstraint_gram_ne_zero S q Q i (hu i)
  have hP (x : Y) (i : R) : P x i=x i-gaussianConstraintLift (C i) (C i *ᵥ x i) := by
    simp only [P, crossoverRankOneSpatialRows, C, Q, zero_smul, gaussianConstraintLift,
      Matrix.mulVec_zero, add_zero]
  have hKer (x : Y) (i : R) : C i *ᵥ P x i=0 := by
    rw [hP, Matrix.mulVec_sub, gaussianConstraintLift_right_inverse _ (hGram i), sub_self]
  have hFix : P (P y)=P y := by
    funext i
    rw [hP (P y), hKer]
    simp only [gaussianConstraintLift, Matrix.mulVec_zero, sub_zero]
  have hSub (x z : Y) : P (x-z)=P x - P z := by
    funext i
    simp only [hP, Pi.sub_apply, gaussianConstraintLift, Matrix.mulVec_sub]
    abel
  have hShift (x : Y) : crossoverRankOneSpatialRegressedMatrix d q a u x-Matrix.diagonal a =
      crossoverRankOneRegressedMatrix d q 0 u (x-P y) := by
    rw [crossoverRankOneSpatialRegressedMatrix_eq_shifted_rows, add_sub_cancel_right]
    simp only [← crossoverRankOneSpatialRegressedMatrix_const d q 0 u]
    change schurFlagSplitRowsMatrix S q (P (x-y)) = schurFlagSplitRowsMatrix S q (P (x-P y))
    rw [hSub, hSub, hFix]
  have hPair : Measurable (fun x : Y ↦ (u,x)) := measurable_const.prodMk measurable_id
  have hM : Measurable (crossoverRankOneRegressedMatrix d q 0 u) := by
    have h := (measurable_crossoverRankOneRegressedMatrix_at_pin d q 0).comp hPair
    exact h
  have hFM : Measurable (fun x : Y ↦ F (crossoverRankOneRegressedMatrix d q 0 u x)) := hF.comp hM
  have hT : Measurable (fun x : Y ↦ x-P y) := measurable_id.sub measurable_const
  have hLaw := map_schurFlagRegressionSampleLaw_sub_eq_withDensity S q hσ (P y)
  simp only [hShift]
  have hMap : (∫⁻ x : Y, F (crossoverRankOneRegressedMatrix d q 0 u (x-P y)) ∂μ) =
      ∫⁻ x : Y, F (crossoverRankOneRegressedMatrix d q 0 u x) ∂μ.map (fun x ↦ x-P y) :=
    (lintegral_map hFM hT).symm
  rw [hMap, hLaw, lintegral_withDensity_eq_lintegral_mul _
    (measurable_schurFlagRegressionShiftLikelihood S q σ (P y)) hFM]
  apply lintegral_congr
  intro x
  change schurFlagRegressionShiftLikelihood S q σ (P y) x *
    F (crossoverRankOneRegressedMatrix d q 0 u x) = _
  apply congrArg (fun z : ℝ≥0∞ ↦ z*F (crossoverRankOneRegressedMatrix d q 0 u x))
  apply Finset.prod_congr rfl
  intro i _
  rw [hP x i]
  exact prod_circularGaussianShiftLikelihood_eq_projected σ (C i) (hGram i)
    (P y i) (x i) (hKer y i)

end NHBandPoisson
