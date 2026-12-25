module

public import NHBandPoisson.SchurFlagAmbientRegression

/-! Reassembling supported data from its independent Schur row coordinates. -/

@[expose] public noncomputable section

open Matrix

namespace NHBandPoisson

variable {k m : ℕ}
local notation "R" => Fin k ⊕ Fin m
local notation "M" => Matrix R R ℂ
variable (S : (Fin k ⊕ Fin m) → (Fin k ⊕ Fin m) → Prop) [DecidableRel S]
variable (q : SchurFlagSupportedPivots (k:=k) S)
local notation "Y" => SchurFlagSplitRows S q

theorem schurFlagSplitRowsMatrix_add (x y : Y) :
    schurFlagSplitRowsMatrix S q (x+y) =
      schurFlagSplitRowsMatrix S q x + schurFlagSplitRowsMatrix S q y := by
  ext i j
  simp only [Matrix.add_apply, schurFlagSplitRowsMatrix_eq_rowInsertion, Pi.add_apply, Matrix.mulVec_add]

theorem schurFlagSplitRowsMatrix_ambientNoise (A : M) (hA : ∀ i j, ¬S i j → A i j=0) :
    schurFlagSplitRowsMatrix S q (schurFlagSplitAmbientNoise S q A)=A := by
  ext i j
  let E := schurFlagRowInsertion S q i
  have hNoise : schurFlagSplitAmbientNoise S q A i = Eᵀ *ᵥ A i :=
    (schurFlagRowInsertion_transpose_mulVec S q i (A i)).symm
  rw [schurFlagSplitRowsMatrix_eq_rowInsertion, hNoise, Matrix.mulVec_mulVec,
    schurFlagRowInsertion_mul_transpose]
  rw [schurFlagRowSupportProjection, Matrix.mulVec_diagonal]
  by_cases h : S i j
  · simp [h]
  · simp [h, hA i j h]

end NHBandPoisson
