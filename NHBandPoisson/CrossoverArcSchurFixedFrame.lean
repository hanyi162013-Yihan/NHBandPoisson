module

public import NHBandPoisson.CrossoverRankOneSpatialRegression

/-! At a fixed Schur frame the spatial projection is affine in the
independent Gaussian row coordinates. -/

@[expose] public noncomputable section

open Matrix MeasureTheory
open scoped Matrix.Norms.Elementwise

namespace NHBandPoisson

variable {l k m : ℕ}
local notation "R" => Fin 1 ⊕ Fin m
local notation "U" => ComplexUnitary R
variable (d : (Fin 1 ⊕ Fin m) ≃ Site (1+k) (l+1))
variable (q : SchurFlagSupportedPivots (k:=1) (schurFlagReindexedRingSupport d))
local notation "S" => schurFlagReindexedRingSupport d
local notation "Y" => SchurFlagSplitRows S q

theorem measurable_crossoverRankOneSpatialRows_fixedFrame (a : R→ℂ) (u : U) :
    Measurable (crossoverRankOneSpatialRows d q a u) := by
  let Q : Matrix R (Fin 1) ℂ := schurFlagUnitaryColumns u
  let C (i : R) := schurFlagSplitConstraint S q Q i
  let H (x : Y) (i : R) :=
    x i - gaussianConstraintLift (C i) (C i *ᵥ x i) +
      gaussianConstraintLift (C i) (a i • Q i)
  have hH : Measurable H := by
    apply Measurable.of_eval
    intro i
    have h₁ : Continuous (fun x : Y ↦ x i) :=
      continuous_apply (A:=fun r : R ↦ (Fin 1 ⊕ SchurFlagFreeLabel S q r)→ℂ) i
    have h₂ : Continuous (fun v : Fin 1→ℂ ↦ gaussianConstraintLift (C i) v) :=
      continuous_const.matrix_mulVec (continuous_const.matrix_mulVec continuous_id)
    exact ((h₁.sub (h₂.comp (continuous_const.matrix_mulVec h₁))).add continuous_const).measurable
  exact hH

theorem measurable_crossoverRankOneSpatialRegressedMatrix_fixedFrame (a : R→ℂ) (u : U) :
    Measurable (crossoverRankOneSpatialRegressedMatrix d q a u) :=
  (measurable_schurFlagSplitRowsMatrix S q).comp
    (measurable_crossoverRankOneSpatialRows_fixedFrame d q a u)

theorem measurable_crossoverRankOneRegressedMatrix_fixedFrame (a : ℂ) (u : U) :
    Measurable (crossoverRankOneRegressedMatrix d q a u) := by
  have h : (crossoverRankOneSpatialRegressedMatrix d q (fun _ ↦ a) u) =
      crossoverRankOneRegressedMatrix d q a u :=
    funext (crossoverRankOneSpatialRegressedMatrix_const d q a u)
  simpa only [h] using measurable_crossoverRankOneSpatialRegressedMatrix_fixedFrame d q (fun _ ↦ a) u

end NHBandPoisson
