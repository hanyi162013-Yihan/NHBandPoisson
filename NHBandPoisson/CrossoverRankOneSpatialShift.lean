module

public import NHBandPoisson.CrossoverRankOneSpatialRegression
public import NHBandPoisson.SchurFlagAmbientReassembly

/-! A spatial spectral pin can be removed by shifting the independent
row coordinates and adding back the physical diagonal. -/

@[expose] public noncomputable section

open Matrix

namespace NHBandPoisson

variable {l k m : ℕ}
local notation "R" => Fin 1 ⊕ Fin m
local notation "U" => ComplexUnitary R
variable (d : (Fin 1 ⊕ Fin m) ≃ Site (1+k) (l+1))
variable (q : SchurFlagSupportedPivots (k:=1) (schurFlagReindexedRingSupport d))
local notation "S" => schurFlagReindexedRingSupport d
local notation "Y" => SchurFlagSplitRows S q

theorem crossoverRankOneSpatialRegressedMatrix_eq_shifted_rows (a : R→ℂ) (u : U) (x : Y) :
    crossoverRankOneSpatialRegressedMatrix d q a u x =
      crossoverRankOneRegressedMatrix d q 0 u
        (x-schurFlagSplitAmbientNoise S q (Matrix.diagonal a)) + Matrix.diagonal a := by
  let y := schurFlagSplitAmbientNoise S q (Matrix.diagonal a)
  let Q : Matrix R (Fin 1) ℂ := schurFlagUnitaryColumns u
  have hY : schurFlagSplitRowsMatrix S q y=Matrix.diagonal a := by
    apply schurFlagSplitRowsMatrix_ambientNoise
    intro i j hij
    apply Matrix.diagonal_apply_ne
    rintro rfl
    exact hij (Or.inl rfl)
  have hRow (i : R) :
      schurFlagSplitConstraint S q Q i *ᵥ y i = a i • Q i := by
    rw [← schurFlagSplitRowsMatrix_mul, hY]
    funext j
    rw [Matrix.diagonal_mul]
    rfl
  have hRegression : crossoverRankOneSpatialRows d q a u x =
      crossoverRankOneSpatialRows d q (fun _ ↦ 0) u (x-y) + y := by
    funext i
    let C := schurFlagSplitConstraint S q Q i
    change x i-gaussianConstraintLift C (C *ᵥ x i)+gaussianConstraintLift C (a i • Q i) =
      (x i-y i-gaussianConstraintLift C (C *ᵥ (x i-y i))+gaussianConstraintLift C ((0:ℂ) • Q i))+y i
    rw [Matrix.mulVec_sub, hRow i]
    simp only [gaussianConstraintLift, Matrix.mulVec_sub, zero_smul, Matrix.mulVec_zero, add_zero]
    abel
  rw [← crossoverRankOneSpatialRegressedMatrix_const]
  unfold crossoverRankOneSpatialRegressedMatrix
  rw [hRegression, schurFlagSplitRowsMatrix_add, hY]

end NHBandPoisson
