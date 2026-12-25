module

public import NHBandPoisson.CrossoverCholeskyDiagonalDriver
public import Mathlib.Data.Matrix.Basis

/-! The adjoint action on the two real directions of every complex
shear gives the divergence correction in the diagonal Weyl drift. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators

namespace NHBandPoisson

local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ

def crossoverCholeskyDiagonalDirection {k : ℕ} (i : Fin k) : M[k] :=
  Matrix.diagonal fun j ↦ if j=i then (1/2:ℂ) else 0

def crossoverCholeskyShearWeight {k : ℕ} (i row col : Fin k) : ℝ :=
  (if row=i then 1 else 0)-(if col=i then 1 else 0)

theorem crossoverCholeskyDiagonalDirection_commutator {k : ℕ} (i row col : Fin k) (z : ℂ) :
    let A := crossoverCholeskyDiagonalDirection i
    let B := Matrix.single row col z
    A*B-B*A=((crossoverCholeskyShearWeight i row col:ℂ)/2) • B := by
  intro A B
  ext a b
  change (A*B) a b-(B*A) a b= _
  rcases eq_or_ne a row with rfl | ha <;> rcases eq_or_ne b col with rfl | hb
  · simp only [A,B,crossoverCholeskyDiagonalDirection,crossoverCholeskyShearWeight,
      Matrix.diagonal_mul,Matrix.mul_diagonal,Matrix.single_apply_same,Matrix.smul_apply,smul_eq_mul]
    by_cases hr : a=i <;> by_cases hc : b=i <;> simp [hr,hc] <;> ring
  · simp [A,B,crossoverCholeskyDiagonalDirection,Matrix.diagonal_mul,Matrix.mul_diagonal,
      Matrix.single,Matrix.of_apply,Ne.symm hb]
  · simp [A,B,crossoverCholeskyDiagonalDirection,Matrix.diagonal_mul,Matrix.mul_diagonal,
      Matrix.single,Matrix.of_apply,Ne.symm ha]
  · simp [A,B,crossoverCholeskyDiagonalDirection,Matrix.diagonal_mul,Matrix.mul_diagonal,
      Matrix.single,Matrix.of_apply,Ne.symm ha]

theorem sum_crossoverCholeskyShearWeights_eq {k : ℕ} (i : Fin k) :
    (∑ row : Fin k,∑ col∈Finset.Iio row,crossoverCholeskyShearWeight i row col)=
      2*(i.val:ℝ)+1-(k:ℝ) := by
  classical
  have hRow (row : Fin k) :
      (∑ _col∈Finset.Iio row,if row=i then (1:ℝ) else 0)=
        if row=i then ((Finset.Iio i).card:ℝ) else 0 := by
    split_ifs with h
    · subst row
      simp
    · simp
  have hCol (row : Fin k) :
      (∑ col∈Finset.Iio row,if col=i then (1:ℝ) else 0)=if i<row then 1 else 0 := by simp
  simp only [crossoverCholeskyShearWeight,Finset.sum_sub_distrib,hRow,hCol]
  have h : (Finset.univ.filter fun row : Fin k ↦ i<row)=Finset.Ioi i := by ext j; simp
  rw [Finset.sum_ite_eq',Finset.sum_boole,h,Fin.card_Ioi,Fin.card_Iio]
  simp only [Finset.mem_univ,ite_true]
  have hlt := i.isLt
  have hk : 1≤k := by omega
  have hi : i.val≤k-1 := by omega
  rw [Nat.cast_sub hi,Nat.cast_sub hk,Nat.cast_one]
  ring

theorem crossoverCholeskyDiagonalWeylDrift_eq_divergence {k : ℕ} (i : Fin k) :
    crossoverCholeskyDiagonalWeylDrift k i=
      -(∑ row : Fin k,∑ col∈Finset.Iio row,crossoverCholeskyShearWeight i row col)/4 := by
  rw [crossoverCholeskyDiagonalWeylDrift_eq_coordinateDrift,sum_crossoverCholeskyShearWeights_eq]
  ring

end NHBandPoisson
