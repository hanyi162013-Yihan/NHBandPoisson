module

public import NHBandPoisson.CrossoverRankOneCenteredCofactor

/-! A noncentral spectral pin changes the row means by a deterministic
matrix. The centered covariance is exactly the zero-pin covariance. -/

@[expose] public noncomputable section

open Matrix MeasureTheory
open scoped NNReal

namespace NHBandPoisson

variable {l k m : ℕ}
local notation "R" => Fin 1 ⊕ Fin m
local notation "U" => ComplexUnitary R
variable (d : (Fin 1 ⊕ Fin m) ≃ Site (1+k) (l+1))
variable (q : SchurFlagSupportedPivots (k:=1) (schurFlagReindexedRingSupport d))
local notation "S" => schurFlagReindexedRingSupport d
local notation "Y" => SchurFlagSplitRows S q
local notation "J[" i "]" => (Fin 1 ⊕ SchurFlagFreeLabel S q i)

set_option maxHeartbeats 1000000 in
theorem crossoverRankOneRegressedMatrix_eq_center_add_mean (a : ℂ) (u : U) (x : Y) :
    crossoverRankOneRegressedMatrix d q a u x =
      crossoverRankOneRegressedMatrix d q 0 u x + crossoverRankOneRegressedMatrix d q a u 0 := by
  let Q : Matrix R (Fin 1) ℂ := schurFlagUnitaryColumns u
  let A (z : ℂ) := schurFlagUpperOfSpectral (fun _ : Fin 1 ↦ z) 0
  have hA : A 0=0 := by
    ext i j
    have h : j=i := Subsingleton.elim _ _
    subst j
    simp [A]
  have hRegression (i : R) :
      schurFlagIntrinsicRegressionMap S q (Q,A a) x i =
        schurFlagIntrinsicRegressionMap S q (Q,A 0) x i +
          schurFlagIntrinsicRegressionMap S q (Q,A a) 0 i := by
    let C : Matrix (Fin 1) (J[i]) ℂ := schurFlagSplitConstraint S q Q i
    have hRow : (Q*A 0) i=(0:Fin 1→ℂ) := by
      rw [hA,Matrix.mul_zero]
      rfl
    simp only [schurFlagIntrinsicRegressionMap]
    change x i - gaussianConstraintLift C (C *ᵥ x i) + gaussianConstraintLift C ((Q*A a) i) =
      (x i - gaussianConstraintLift C (C *ᵥ x i) + gaussianConstraintLift C ((Q*A 0) i)) +
        (0 - gaussianConstraintLift C (C *ᵥ (0:J[i]→ℂ)) + gaussianConstraintLift C ((Q*A a) i))
    rw [hRow]
    simp only [gaussianConstraintLift,Matrix.mulVec_zero,sub_zero,add_zero,zero_add]
  ext i j
  unfold crossoverRankOneRegressedMatrix
  rw [Matrix.add_apply]
  have h (a : ℂ) (y : Y) := congrFun (schurFlagSplitRowsMatrix_eq_rowInsertion S q
    (schurFlagIntrinsicRegressionMap S q (Q,A a) y) i) j
  change schurFlagSplitRowsMatrix S q (schurFlagIntrinsicRegressionMap S q (Q,A a) x) i j =
    schurFlagSplitRowsMatrix S q (schurFlagIntrinsicRegressionMap S q (Q,A 0) x) i j +
      schurFlagSplitRowsMatrix S q (schurFlagIntrinsicRegressionMap S q (Q,A a) 0) i j
  rw [h a x,h 0 x,h a 0,hRegression,Matrix.mulVec_add,Pi.add_apply]

def crossoverRankOneAffineFrameMean (a z : ℂ) (u : U) : Matrix R R ℂ :=
  crossoverRankOneRegressedMatrix d q a u 0 * u.val-z • u.val

theorem crossoverRankOneAffineFrameRow_eq (a z : ℂ) (u : U) (x : Y) (i j : R) :
    (crossoverRankOneRegressedMatrix d q a u x*u.val-z • u.val) i j =
      gaussianRowAction (crossoverRankOneCenterRowCoefficients d q u i j) (x i) +
        crossoverRankOneAffineFrameMean d q a z u i j := by
  rw [crossoverRankOneRegressedMatrix_eq_center_add_mean,Matrix.add_mul]
  simp only [Matrix.sub_apply,Matrix.add_apply,crossoverRankOneAffineFrameMean,
    crossoverRankOneCenterRow_eq]
  ring

def crossoverRankOneAffineBorder (a z : ℂ) (u : U) (c : R→ℂ) (x : Y) : ℂ :=
  ((crossoverRankOneRegressedMatrix d q a u x*u.val-z • u.val).updateCol (Sum.inl 0) c).det

theorem crossoverRankOneAffineBorder_eq_center (u : U) (c : R→ℂ) (x : Y) :
    crossoverRankOneAffineBorder d q 0 0 u c x = crossoverRankOneCenterBorder d q u c x := by
  unfold crossoverRankOneAffineBorder crossoverRankOneCenterBorder
  rw [zero_smul,sub_zero]

end NHBandPoisson
