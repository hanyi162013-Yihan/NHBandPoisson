module

public import NHBandPoisson.SchurFlagChartDerivative
public import Mathlib.Data.Matrix.ColumnRowPartitioned

/-! The actual ordered Schur chart transported to and from an adapted frame. -/

@[expose] public noncomputable section

open Matrix
open scoped Matrix.Norms.Elementwise

namespace NHBandPoisson

/-- The chart coordinates enumerate all entries of the residual once. -/
def schurFlagChartEntryEquiv (k m : ℕ) :
    SchurFlagChartIndex k m ≃ ((Fin k ⊕ Fin m) × Fin k) where
  toFun := Sum.elim (Sum.elim (fun a ↦ (.inl a.2.val,a.1)) (fun a ↦ (.inr a.2,a.1)))
    (fun a ↦ (.inl a.2.val,a.1))
  invFun := fun
    | (.inl i,j) => if h : i ≤ j then .inr ⟨j,i,h⟩ else .inl (.inl ⟨j,i,lt_of_not_ge h⟩)
    | (.inr i,j) => .inl (.inr (j,i))
  left_inv := by
    intro x
    rcases x with (⟨j,i,hi⟩ | ⟨j,i⟩) | ⟨j,i,hi⟩
    · exact dite_eq_right (not_le_of_gt hi)
    · rfl
    · exact dite_eq_left hi
  right_inv := by
    rintro ⟨i|i,j⟩
    · dsimp
      split <;> rfl
    · rfl

def schurFlagChartReadout (k m : ℕ) :
    Matrix (Fin k ⊕ Fin m) (Fin k) ℂ ≃ₗ[ℂ] SchurFlagChartCoordinates k m where
  toFun M a := M (schurFlagChartEntryEquiv k m a).1 (schurFlagChartEntryEquiv k m a).2
  invFun x := .of fun i j ↦ x ((schurFlagChartEntryEquiv k m).symm (i,j))
  left_inv M := by ext i j; simp
  right_inv x := by funext a; simp
  map_add' M N := rfl
  map_smul' c M := rfl

variable {k m : ℕ}

/-- The holomorphic frame `V (I + B) + V⊥ Y` in the base coordinates. -/
def schurFlagLocalFrame (x : SchurFlagChartCoordinates k m) :
    Matrix (Fin k ⊕ Fin m) (Fin k) ℂ :=
  Matrix.fromRows (1 + schurFlagLowerDirection k m x) (schurFlagComplementDirection k m x)

@[simp] theorem schurFlagLocalFrame_zero :
    schurFlagLocalFrame (k := k) (m := m) 0 =
      Matrix.fromRows (1 : Matrix (Fin k) (Fin k) ℂ) (0 : Matrix (Fin m) (Fin k) ℂ) := by
  simp [schurFlagLocalFrame]

@[simp] theorem schurFlagChartReadout_fromRows
    (B : Matrix (Fin k) (Fin k) ℂ) (Y : Matrix (Fin m) (Fin k) ℂ) :
    schurFlagChartReadout k m (Matrix.fromRows B Y) = schurFlagResidualReadout k m (B,Y) := by
  funext a
  rcases a with (i | i) | i <;> rfl

theorem schurFlagChartResidual_eq_local_matrix
    (A : Matrix (Fin k) (Fin k) ℂ) (H : Matrix (Fin k) (Fin m) ℂ)
    (D : Matrix (Fin m) (Fin m) ℂ) (x : SchurFlagChartCoordinates k m) :
    schurFlagChartResidual A H D x = schurFlagChartReadout k m
      (Matrix.fromBlocks A H 0 D * schurFlagLocalFrame x -
        schurFlagLocalFrame x * (A + schurFlagUpperDirection k m x)) := by
  rw [schurFlagChartResidual,schurFlagLocalFrame,Matrix.fromBlocks_mul_fromRows,
    Matrix.fromRows_mul,Matrix.zero_mul,zero_add]
  have h (P Q : Matrix (Fin k) (Fin k) ℂ) (S T : Matrix (Fin m) (Fin k) ℂ) :
      Matrix.fromRows P S - Matrix.fromRows Q T = Matrix.fromRows (P - Q) (S - T) := by
    ext (i|i) j <;> rfl
  rw [h,schurFlagChartReadout_fromRows]

theorem schurFlagChartResidual_eq_ambient_matrix {R : Type*} [Fintype R]
    (U : Matrix R (Fin k ⊕ Fin m) ℂ) (L : Matrix (Fin k ⊕ Fin m) R ℂ)
    (X : Matrix R R ℂ) (A : Matrix (Fin k) (Fin k) ℂ) (H : Matrix (Fin k) (Fin m) ℂ)
    (D : Matrix (Fin m) (Fin m) ℂ) (x : SchurFlagChartCoordinates k m)
    (hLU : L * U = 1) (hXU : X * U = U * Matrix.fromBlocks A H 0 D) :
    schurFlagChartResidual A H D x = schurFlagChartReadout k m
      (L * (X * (U * schurFlagLocalFrame x) -
        (U * schurFlagLocalFrame x) * (A + schurFlagUpperDirection k m x))) := by
  rw [schurFlagChartResidual_eq_local_matrix,Matrix.mul_sub,← Matrix.mul_assoc X U,hXU,
    Matrix.mul_assoc U,← Matrix.mul_assoc L U,
    Matrix.mul_assoc U,← Matrix.mul_assoc L U,hLU,Matrix.one_mul,Matrix.one_mul]

end NHBandPoisson
