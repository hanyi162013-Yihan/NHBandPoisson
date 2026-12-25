module

public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! Cauchy--Binet for a rectangular product with one redundant column. -/

@[expose] public section

open scoped BigOperators Matrix

namespace NHBandPoisson

/-- In codimension one, Cauchy--Binet follows by applying the adjugate product
rule to matrices padded by one zero row or column. -/
theorem det_mul_eq_sum_deleted_column {n : ℕ}
    (A : Matrix (Fin n) (Fin (n + 1)) ℂ) (B : Matrix (Fin (n + 1)) (Fin n) ℂ) :
    (A * B).det = ∑ e : Fin (n + 1), (A.submatrix id e.succAbove).det * (B.submatrix e.succAbove id).det := by
  let A' : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := Matrix.of (fun i j ↦ Fin.cases 0 (fun k ↦ A k j) i)
  let B' : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := Matrix.of (fun i j ↦ Fin.cases 0 (fun k ↦ B i k) j)
  let p : Fin (n + 1) := 0
  have hAB : (A' * B').submatrix p.succAbove p.succAbove = A * B := by
    ext i j
    simp [A', B', p, Matrix.submatrix_apply, Matrix.mul_apply]
  have hA (e : Fin (n + 1)) : A'.submatrix p.succAbove e.succAbove = A.submatrix id e.succAbove := by
    ext i j
    simp [A', p]
  have hB (e : Fin (n + 1)) : B'.submatrix e.succAbove p.succAbove = B.submatrix e.succAbove id := by
    ext i j
    simp [B', p]
  have h := congrFun (congrFun (Matrix.adjugate_mul_distrib A' B') p) p
  change (A' * B').adjugate p p = ∑ e, B'.adjugate p e * A'.adjugate e p at h
  simp only [Matrix.adjugate_fin_succ_eq_det_submatrix, hAB, hA, hB, p, Fin.val_zero,
    zero_add, add_zero, pow_zero, one_mul] at h
  rw [h]
  apply Finset.sum_congr rfl
  intro e _
  have he : (-1 : ℂ) ^ e.val * (-1 : ℂ) ^ e.val = 1 := by rw [← mul_pow]; simp
  calc
    _ = ((-1 : ℂ) ^ e.val * (-1 : ℂ) ^ e.val) *
        ((A.submatrix id e.succAbove).det * (B.submatrix e.succAbove id).det) := by ring
    _ = _ := by rw [he, one_mul]

/-- Cauchy--Schwarz for a finite complex sum, in squared modulus form. -/
theorem norm_sum_sq_le_card_mul_sum_norm_sq {I : Type*} [Fintype I] (v : I → ℂ) :
    ‖∑ i, v i‖ ^ 2 ≤ (Fintype.card I : ℝ) * ∑ i, ‖v i‖ ^ 2 := by
  have h := (sq_le_sq₀ (norm_nonneg _) (Finset.sum_nonneg (fun i _ ↦ norm_nonneg (v i)))).2
    (norm_sum_le Finset.univ v)
  refine h.trans ?_
  have h' := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : I ↦ (1 : ℝ)) (fun i ↦ ‖v i‖)
  simpa only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] using h'

theorem norm_det_mul_sq_le_deleted_column_sum {n : ℕ}
    (A : Matrix (Fin n) (Fin (n + 1)) ℂ) (B : Matrix (Fin (n + 1)) (Fin n) ℂ) :
    ‖(A * B).det‖ ^ 2 ≤ (n + 1 : ℝ) * ∑ e : Fin (n + 1),
      ‖(A.submatrix id e.succAbove).det‖ ^ 2 * ‖(B.submatrix e.succAbove id).det‖ ^ 2 := by
  rw [det_mul_eq_sum_deleted_column]
  simpa only [Fintype.card_fin, Nat.cast_add, Nat.cast_one, norm_mul, mul_pow] using
    norm_sum_sq_le_card_mul_sum_norm_sq
      (fun e : Fin (n + 1) ↦ (A.submatrix id e.succAbove).det * (B.submatrix e.succAbove id).det)

end NHBandPoisson
