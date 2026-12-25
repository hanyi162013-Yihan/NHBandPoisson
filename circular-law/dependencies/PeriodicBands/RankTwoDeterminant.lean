module

public import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-! # The exact two-rank determinant identity used in the single-row volume increment -/

@[expose] public section
noncomputable section
open Matrix
open scoped BigOperators
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000

theorem det_one_add_two_outer {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
    (u v p q : ι → R) :
    (1 + Matrix.vecMulVec u p + Matrix.vecMulVec v q).det =
      (1 + p ⬝ᵥ u) * (1 + q ⬝ᵥ v) - (p ⬝ᵥ v) * (q ⬝ᵥ u) := by
  let A : Matrix ι (Fin 2) R := fun i j => if j = 0 then u i else v i
  let B : Matrix (Fin 2) ι R := fun i j => if i = 0 then p j else q j
  have hAB : A * B = Matrix.vecMulVec u p + Matrix.vecMulVec v q := by
    ext i j
    simp [Matrix.mul_apply, Fin.sum_univ_two, A, B, Matrix.vecMulVec_apply]
  have hBA : 1 + B * A = !![1 + p ⬝ᵥ u, p ⬝ᵥ v; q ⬝ᵥ u, 1 + q ⬝ᵥ v] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A, B, Matrix.mul_apply, dotProduct]
  calc
    _ = (1 + A * B).det := by rw [hAB, add_assoc]
    _ = (1 + B * A).det := Matrix.det_one_add_mul_comm A B
    _ = _ := by rw [hBA, Matrix.det_fin_two_of]

theorem det_one_sub_outer_add_outer {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
    (u v p q : ι → R) :
    (1 - Matrix.vecMulVec u p + Matrix.vecMulVec v q).det =
      (1 - p ⬝ᵥ u) * (1 + q ⬝ᵥ v) + (p ⬝ᵥ v) * (q ⬝ᵥ u) := by
  have h := det_one_add_two_outer (-u) v p q
  simpa only [Matrix.neg_vecMulVec, dotProduct_neg, mul_neg,
    ← sub_eq_add_neg, sub_neg_eq_add] using h

end PeriodicBands
