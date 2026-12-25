module

public import NHBandPoisson.SchurFlagCovariance
public import Mathlib.Data.Matrix.ColumnRowPartitioned

/-! Residual and complementary covariance on amplitude and ordinary coordinates. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators

namespace NHBandPoisson

variable {I O P : Type*} [Fintype I] [Fintype O] [DecidableEq O] {k : ℕ}
local notation "K" => Fin k
local notation "diagBlocks" => fun A B ↦ Matrix.fromBlocks A 0 0 B

def schurFlagCoordinateComplement (U : Matrix I P ℂ) : Matrix (I ⊕ O) (P ⊕ O) ℂ :=
  Matrix.fromBlocks U 0 0 1

private theorem fromCols_fromRows_zero_eq_fromBlocks {A B C D : Type*}
    (X : Matrix A C ℂ) :
    Matrix.fromCols (Matrix.fromRows X (0 : Matrix B C ℂ)) (0 : Matrix (A ⊕ B) D ℂ) =
      Matrix.fromBlocks X 0 0 (0 : Matrix B D ℂ) := by
  ext (i|i) (j|j) <;> rfl

omit [DecidableEq O] in
theorem flagConstraintCovariance_blockOrdinary (Λ : Matrix I I ℂ) (Λₒ : Matrix O O ℂ)
    (Q : Matrix I K ℂ) :
    flagConstraintCovariance (diagBlocks Λ Λₒ) (Matrix.fromRows Q 0) =
      flagConstraintCovariance Λ Q := by
  simp only [flagConstraintCovariance,Matrix.mul_assoc,Matrix.conjTranspose_fromRows_eq_fromCols_conjTranspose,
    Matrix.conjTranspose_zero,Matrix.fromBlocks_mul_fromRows,Matrix.fromCols_mul_fromRows,
    Matrix.mul_zero,Matrix.zero_mul,add_zero]

omit [DecidableEq O] in
theorem flagRowResidualCovariance_blockOrdinary (Λ : Matrix I I ℂ) (Λₒ : Matrix O O ℂ)
    (Q : Matrix I K ℂ) :
    flagRowResidualCovariance (diagBlocks Λ Λₒ) (Matrix.fromRows Q 0) =
      diagBlocks (flagRowResidualCovariance Λ Q) Λₒ := by
  simp only [flagRowResidualCovariance,flagConstraintCovariance_blockOrdinary,
    Matrix.conjTranspose_fromRows_eq_fromCols_conjTranspose,Matrix.conjTranspose_zero,
    Matrix.fromBlocks_mul_fromRows,Matrix.fromRows_mul,Matrix.mul_fromCols,
    Matrix.fromBlocks_multiply,Matrix.mul_zero,Matrix.zero_mul,add_zero,
    fromCols_fromRows_zero_eq_fromBlocks]
  ext (i|i) (j|j) <;> simp [Matrix.sub_apply]

theorem schurFlagCoordinateComplement_compress (U : Matrix I P ℂ) (Λ : Matrix I I ℂ)
    (Λₒ : Matrix O O ℂ) :
    (schurFlagCoordinateComplement U)ᴴ * diagBlocks Λ Λₒ * schurFlagCoordinateComplement U =
      diagBlocks (Uᴴ*Λ*U) Λₒ := by
  simp only [schurFlagCoordinateComplement,Matrix.fromBlocks_conjTranspose,Matrix.conjTranspose_one,
    Matrix.conjTranspose_zero,Matrix.fromBlocks_multiply,Matrix.one_mul,Matrix.mul_one,
    Matrix.mul_zero,Matrix.zero_mul,add_zero,zero_add]

theorem flagComplementCovariance_blockOrdinary [Fintype P] (Λ : Matrix I I ℂ) (Λₒ : Matrix O O ℂ)
    (Q : Matrix I K ℂ) (U : Matrix I P ℂ) :
    flagComplementCovariance (diagBlocks Λ Λₒ) (Matrix.fromRows Q 0) (schurFlagCoordinateComplement U) =
      diagBlocks (flagComplementCovariance Λ Q U) Λₒ := by
  rw [flagComplementCovariance,flagRowResidualCovariance_blockOrdinary,
    schurFlagCoordinateComplement_compress,flagComplementCovariance]

theorem flagComplementRegressionTerm_blockOrdinary
    (E Λ : Matrix I I ℂ) (Eₒ Λₒ : Matrix O O ℂ) (Q : Matrix I K ℂ) (U : Matrix I P ℂ)
    (B : Matrix K K ℂ) :
    let Q' := Matrix.fromRows Q (0 : Matrix O K ℂ)
    let U' : Matrix (I ⊕ O) (P ⊕ O) ℂ := schurFlagCoordinateComplement U
    let Λ' := diagBlocks Λ Λₒ
    U'ᴴ * (diagBlocks E Eₒ * (Q'*B) * ((flagConstraintCovariance Λ' Q')⁻¹ * Q'ᴴ * Λ')) * U' =
      diagBlocks (Uᴴ * (E*(Q*B)*((flagConstraintCovariance Λ Q)⁻¹ * Qᴴ * Λ)) * U) (0 : Matrix O O ℂ) := by
  dsimp only
  simp only [flagConstraintCovariance_blockOrdinary,Matrix.conjTranspose_fromRows_eq_fromCols_conjTranspose,
    Matrix.conjTranspose_zero,Matrix.fromRows_mul,Matrix.fromBlocks_mul_fromRows,
    Matrix.mul_fromCols,Matrix.fromCols_mul_fromBlocks,Matrix.mul_zero,Matrix.zero_mul,add_zero,
    fromCols_fromRows_zero_eq_fromBlocks]
  exact schurFlagCoordinateComplement_compress U _ (0 : Matrix O O ℂ)

end NHBandPoisson
