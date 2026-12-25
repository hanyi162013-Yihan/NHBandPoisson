module

public import NHBandPoisson.CrossoverRankOneAffineBorder
public import NHBandPoisson.SchurFlagRegressionConstraint

/-! Rank-one Gaussian row regression with a spatially varying spectral pin. -/

@[expose] public noncomputable section

open Matrix MeasureTheory

namespace NHBandPoisson

variable {l k m : ℕ}
local notation "R" => Fin 1 ⊕ Fin m
local notation "U" => ComplexUnitary R
variable (d : (Fin 1 ⊕ Fin m) ≃ Site (1+k) (l+1))
variable (q : SchurFlagSupportedPivots (k:=1) (schurFlagReindexedRingSupport d))
local notation "S" => schurFlagReindexedRingSupport d
local notation "Y" => SchurFlagSplitRows S q

def crossoverRankOneSpatialRows (a : R → ℂ) (u : U) (x : Y) : Y :=
  fun i ↦
    let Q : Matrix R (Fin 1) ℂ := schurFlagUnitaryColumns u
    let C := schurFlagSplitConstraint S q Q i
    x i - gaussianConstraintLift C (C *ᵥ x i) + gaussianConstraintLift C (a i • Q i)

def crossoverRankOneSpatialRegressedMatrix (a : R → ℂ) (u : U) (x : Y) : Matrix R R ℂ :=
  schurFlagSplitRowsMatrix S q (crossoverRankOneSpatialRows d q a u x)

theorem crossoverRankOneSpatialRegressedMatrix_const (a : ℂ) (u : U) (x : Y) :
    crossoverRankOneSpatialRegressedMatrix d q (fun _ ↦ a) u x =
      crossoverRankOneRegressedMatrix d q a u x := by
  unfold crossoverRankOneSpatialRegressedMatrix crossoverRankOneRegressedMatrix
  congr 1
  funext i
  let Q : Matrix R (Fin 1) ℂ := schurFlagUnitaryColumns u
  let C := schurFlagSplitConstraint S q Q i
  let A := schurFlagUpperOfSpectral (fun _ : Fin 1 ↦ a) 0
  have hA : (Q*A) i = a • Q i := by
    funext j
    have hj : j=0 := Subsingleton.elim _ _
    subst j
    simp [A, Matrix.mul_apply, Pi.smul_apply, smul_eq_mul, mul_comm]
  change _ + gaussianConstraintLift C (a • Q i) =
    _ + gaussianConstraintLift C ((Q*A) i)
  rw [hA]

theorem crossoverRankOneSpatialRegressedMatrix_mul_columns (a : R → ℂ) (u : U) (x : Y)
    (hu : ∀ i, (schurFlagRowPivotBlock (schurFlagSupportedPivotEmbedding S q)
      (schurFlagUnitaryColumns u) i).det ≠ 0) :
    crossoverRankOneSpatialRegressedMatrix d q a u x * schurFlagUnitaryColumns u =
      Matrix.diagonal a * schurFlagUnitaryColumns u := by
  let Q : Matrix R (Fin 1) ℂ := schurFlagUnitaryColumns u
  ext i j
  let C := schurFlagSplitConstraint S q Q i
  have hGram := schurFlagSplitConstraint_gram_ne_zero S q Q i (hu i)
  have hrow := congrFun (schurFlagSplitRowsMatrix_mul S q Q (crossoverRankOneSpatialRows d q a u x) i) j
  change (schurFlagSplitRowsMatrix S q (crossoverRankOneSpatialRows d q a u x) * Q) i j =
    (Matrix.diagonal a * Q) i j
  rw [hrow, Matrix.diagonal_mul]
  change (C *ᵥ (x i - gaussianConstraintLift C (C *ᵥ x i) +
    gaussianConstraintLift C (a i • Q i))) j = _
  rw [Matrix.mulVec_add, Matrix.mulVec_sub, gaussianConstraintLift_right_inverse C hGram,
    gaussianConstraintLift_right_inverse C hGram, sub_self, zero_add]
  rfl

theorem crossoverRankOneSpatialRegressedMatrix_eq_center_add_mean (a : R → ℂ) (u : U) (x : Y) :
    crossoverRankOneSpatialRegressedMatrix d q a u x =
      crossoverRankOneRegressedMatrix d q 0 u x +
        Matrix.diagonal a * crossoverRankOneRegressedMatrix d q 1 u 0 := by
  rw [← crossoverRankOneSpatialRegressedMatrix_const, ← crossoverRankOneSpatialRegressedMatrix_const]
  let Q : Matrix R (Fin 1) ℂ := schurFlagUnitaryColumns u
  ext i j
  rw [Matrix.add_apply, Matrix.diagonal_mul]
  unfold crossoverRankOneSpatialRegressedMatrix
  simp only [schurFlagSplitRowsMatrix_eq_rowInsertion]
  let C := schurFlagSplitConstraint S q Q i
  let E := schurFlagRowInsertion S q i
  change (E *ᵥ (x i - gaussianConstraintLift C (C *ᵥ x i) + gaussianConstraintLift C (a i • Q i))) j =
    (E *ᵥ (x i - gaussianConstraintLift C (C *ᵥ x i) + gaussianConstraintLift C ((0:ℂ) • Q i))) j +
    a i * (E *ᵥ (0 - gaussianConstraintLift C (C *ᵥ 0) + gaussianConstraintLift C ((1:ℂ) • Q i))) j
  simp only [gaussianConstraintLift, Matrix.mulVec_add, Matrix.mulVec_smul, zero_smul, one_smul,
    Matrix.mulVec_zero, sub_zero, add_zero, zero_add, Pi.add_apply, Pi.smul_apply, smul_eq_mul]

end NHBandPoisson
