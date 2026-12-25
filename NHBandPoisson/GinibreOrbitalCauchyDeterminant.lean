module

public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.Algebra.Polynomial.BigOperators

/-! The Cauchy determinant identity used in the orbital corner change of variables. -/

@[expose] public noncomputable section

open Matrix Polynomial

namespace NHBandPoisson

variable {K : Type*} [Field K] {n : ℕ}
local notation "I" => Fin n
local notation "M" => Matrix I I K

def ginibreCauchyMatrix (x y : I → K) : M :=
  Matrix.of fun i j ↦ (x i-y j)⁻¹

private theorem ginibreVandermonde_evalMatrix
    (a : I → K) (p : I → K[X]) (h : ∀ j, (p j).natDegree<n) :
    Matrix.of (fun i j ↦ (p j).eval (a i)) =
      (Matrix.vandermonde a)*(Matrix.of (fun i j : I ↦ (p j).coeff i)) := by
  ext i j
  rw [Matrix.of_apply,Polynomial.eval_eq_sum_range' (h j),
    ← Fin.sum_univ_eq_sum_range,Matrix.mul_apply]
  exact Finset.sum_congr rfl fun k _ ↦ by simp [Matrix.vandermonde_apply,mul_comm]

theorem det_ginibreCauchyMatrix_mul_products
    (x y : I → K) (h : ∀ i j, x i≠y j) :
    (ginibreCauchyMatrix x y).det*(∏ i, ∏ j, (x i-y j))*(Matrix.vandermonde y).det =
      (Matrix.vandermonde x).det*∏ j : I, ∏ r ∈ Finset.univ.erase j, (y j-y r) := by
  let p (j : I) := ∏ r ∈ Finset.univ.erase j, ((Polynomial.X:K[X])-Polynomial.C (y r))
  let Q : M := Matrix.of fun i j ↦ (p j).coeff i
  let d (i : I) := ∏ r : I, (x i-y r)
  let e (j : I) := ∏ r ∈ Finset.univ.erase j, (y j-y r)
  have hDeg (j : I) : (p j).natDegree<n := by
    unfold p
    refine (Polynomial.natDegree_prod_le _ _).trans_lt ?_
    have hNat (r : I) : ((Polynomial.X:K[X])-Polynomial.C (y r)).natDegree=1 :=
      Polynomial.natDegree_X_sub_C _
    calc
      _ = (Finset.univ.erase j).card := by simp [hNat]
      _ = n-1 := by rw [Finset.card_erase_of_mem (Finset.mem_univ j),Finset.card_univ,Fintype.card_fin]
      _ < n := Nat.sub_lt (Nat.zero_lt_of_lt j.isLt) (by decide)
  have hEval (a : K) (j : I) : (p j).eval a=∏ r ∈ Finset.univ.erase j, (a-y r) := by
    unfold p
    simp only [Polynomial.eval_prod,Polynomial.eval_sub,Polynomial.eval_X,Polynomial.eval_C]
  have hX : Matrix.diagonal d*ginibreCauchyMatrix x y=(Matrix.vandermonde x)*Q := by
    rw [← ginibreVandermonde_evalMatrix x p hDeg]
    ext i j
    rw [Matrix.diagonal_mul,ginibreCauchyMatrix,Matrix.of_apply,Matrix.of_apply,hEval]
    unfold d
    rw [← Finset.prod_erase_mul _ (fun r ↦ x i-y r) (Finset.mem_univ j),
      mul_assoc,mul_inv_cancel₀ (sub_ne_zero.mpr (h i j)),mul_one]
  have hY : (Matrix.vandermonde y)*Q=Matrix.diagonal e := by
    rw [← ginibreVandermonde_evalMatrix y p hDeg]
    ext i j
    rw [Matrix.of_apply,hEval,Matrix.diagonal_apply]
    by_cases hij : i=j
    · subst i
      simp [e]
    · rw [ite_eq_right hij]
      apply Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hij,Finset.mem_univ i⟩)
      exact sub_self _
  have hA := congrArg Matrix.det hX
  have hB := congrArg Matrix.det hY
  rw [Matrix.det_mul,Matrix.det_diagonal,Matrix.det_mul] at hA
  rw [Matrix.det_mul,Matrix.det_diagonal] at hB
  calc
    _ = ((Matrix.vandermonde x).det*Q.det)*(Matrix.vandermonde y).det := by
      change (ginibreCauchyMatrix x y).det*(∏ i, d i)*(Matrix.vandermonde y).det=_
      rw [mul_comm (ginibreCauchyMatrix x y).det,hA]
    _ = _ := by
      rw [mul_assoc,mul_comm Q.det,hB]

end NHBandPoisson
