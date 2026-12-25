module

public import NHBandPoisson.ComplexUnitaryHaar
public import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-! The radial Schur complement of an ordinary site determinant, Equation (11.7). -/

@[expose] public noncomputable section

open Matrix

namespace NHBandPoisson

variable {k : ℕ}
local notation "M" => Matrix (Fin k) (Fin k) ℂ

private theorem det_ginibreFlavorBlockRotation :
    (Matrix.fromBlocks (0 : M) (1 : M) (-1 : M) (0 : M)).det = 1 := by
  let A := Matrix.fromBlocks (1 : M) (1 : M) (0 : M) (1 : M)
  let B := Matrix.fromBlocks (1 : M) (0 : M) (-1 : M) (1 : M)
  have h : A*B*A = Matrix.fromBlocks (0 : M) (1 : M) (-1 : M) (0 : M) := by
    simp [A,B,Matrix.fromBlocks_multiply]
  have hA : A.det = 1 := by
    unfold A
    rw [Matrix.det_fromBlocks_zero₂₁,Matrix.det_one,one_mul]
  have hB : B.det = 1 := by
    unfold B
    rw [Matrix.det_fromBlocks_zero₁₂,Matrix.det_one,one_mul]
  rw [← h,Matrix.det_mul,Matrix.det_mul,hA,hB,mul_one,mul_one]

/-- The ordinary determinant after the two polar arguments have been redistributed. -/
theorem det_ginibreOrdinarySchurComplement
    (Z R Ψ : M) (U : ComplexUnitary (Fin k)) (hΨ : IsUnit Ψ.det) :
    (Matrix.fromBlocks Z (-(R*U.val)) Ψ Zᴴ).det =
      (Ψ*U.val).det * (R + Z*Ψ⁻¹*Zᴴ*U.valᴴ).det := by
  let S := Matrix.fromBlocks (0 : M) (1 : M) (-1 : M) (0 : M)
  let X := Matrix.fromBlocks Z (-(R*U.val)) Ψ Zᴴ
  have hS : S.det = 1 := det_ginibreFlavorBlockRotation
  have hSX : S*X = Matrix.fromBlocks Ψ Zᴴ (-Z) (R*U.val) := by
    simp [S,X,Matrix.fromBlocks_multiply]
  have hD : (S*X).det = X.det := by rw [Matrix.det_mul,hS,one_mul]
  let _ : Invertible Ψ := Matrix.invertibleOfIsUnitDet Ψ hΨ
  rw [← hD,hSX,Matrix.det_fromBlocks₁₁,Matrix.invOf_eq_nonsing_inv,
    Matrix.neg_mul,Matrix.neg_mul,sub_neg_eq_add]
  have hX : R*U.val + Z*Ψ⁻¹*Zᴴ = (R+Z*Ψ⁻¹*Zᴴ*U.valᴴ)*U.val := by
    rw [Matrix.add_mul,Matrix.mul_assoc (Z*Ψ⁻¹*Zᴴ),complexUnitary_conjTranspose_mul U,Matrix.mul_one]
  rw [hX,Matrix.det_mul,Matrix.det_mul]
  ac_rfl

end NHBandPoisson
