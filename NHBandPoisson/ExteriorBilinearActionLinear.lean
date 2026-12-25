module

public import NHBandPoisson.ExteriorDeterminantReadout
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Bilinear generator actions depend linearly on their matrix and commute. -/

@[expose] public noncomputable section

open Matrix ExteriorAlgebra
open scoped BigOperators

namespace NHBandPoisson

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {n : ℕ}

def exteriorBilinearActionLinear (x y : Fin n → V) :
    Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] ExteriorAlgebra ℂ V where
  toFun A := exteriorBilinearAction A x y
  map_add' A B := by
    unfold exteriorBilinearAction
    simp only [Matrix.add_apply,add_smul,Finset.sum_add_distrib,map_add,mul_add]
  map_smul' t A := by
    unfold exteriorBilinearAction
    simp only [Matrix.smul_apply,smul_eq_mul,mul_smul,← Finset.smul_sum,map_smul,Algebra.mul_smul_comm]
    rfl

theorem exteriorBilinearActionLinear_commute (x y : Fin n → V)
    (A B : Matrix (Fin n) (Fin n) ℂ) :
    Commute (exteriorBilinearActionLinear x y A) (exteriorBilinearActionLinear x y B) := by
  change Commute (exteriorBilinearAction A x y) (exteriorBilinearAction B x y)
  unfold exteriorBilinearAction
  apply Commute.sum_left
  intro i _
  apply Commute.sum_right
  intro j _
  exact exteriorGenerator_pair_commute _ _ _ _

end NHBandPoisson
