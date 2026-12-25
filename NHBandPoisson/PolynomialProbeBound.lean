module

public import NHBandPoisson.OneColumnCauchyBinet
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.Algebra.Polynomial.BigOperators

/-! Polynomial interpolation bounds the spectral Jacobian at prescribed points. -/

@[expose] public section

open scoped BigOperators Matrix Polynomial

namespace NHBandPoisson

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- The determinant of a matrix pencil, as a polynomial in its parameter. -/
noncomputable def affineDetPolynomial (A B : Matrix I I ℂ) : ℂ[X] :=
  (Matrix.of fun i j ↦ Polynomial.C (A i j) + Polynomial.X * Polynomial.C (B i j)).det

@[simp]
theorem eval_affineDetPolynomial (A B : Matrix I I ℂ) (z : ℂ) :
    (affineDetPolynomial A B).eval z = (A + z • B).det := by
  unfold affineDetPolynomial
  change (Polynomial.evalRingHom z) _ = _
  rw [RingHom.map_det]
  congr 1
  ext i j
  simp [RingHom.mapMatrix, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  exact mul_comm _ _

theorem natDegree_affineDetPolynomial_le (A B : Matrix I I ℂ) :
    (affineDetPolynomial A B).natDegree ≤ Fintype.card I := by
  unfold affineDetPolynomial
  rw [Matrix.det_apply']
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro σ _
  refine (Polynomial.natDegree_mul_le).trans ?_
  have h (i j : I) :
      (Polynomial.C (A i j) + Polynomial.X * Polynomial.C (B i j)).natDegree ≤ 1 := by
    exact (Polynomial.natDegree_add_le _ _).trans (max_le (by simp)
      ((Polynomial.natDegree_mul_le).trans (by simp)))
  simp only [Polynomial.natDegree_intCast, zero_add, Matrix.of_apply]
  refine (Polynomial.natDegree_prod_le _ _).trans ?_
  calc
    _ ≤ ∑ _i : I, (1 : ℕ) := Finset.sum_le_sum fun _ _ ↦ h _ _
    _ = _ := by simp

/-- The squared interpolation weights give a pointwise bound that applies
uniformly to every polynomial of the stated degree. -/
theorem norm_eval_sq_le_lagrange_sum {d : ℕ} (p : ℂ[X]) (hp : p.natDegree ≤ d)
    (w : Fin (d + 1) → ℂ) (hw : Function.Injective w) (z : ℂ) :
    ‖p.eval z‖ ^ 2 ≤ (d + 1 : ℝ) *
      ∑ i, ‖(Lagrange.basis Finset.univ w i).eval z‖ ^ 2 * ‖p.eval (w i)‖ ^ 2 := by
  have hd : p.degree < (Finset.univ : Finset (Fin (d + 1))).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    exact p.degree_le_natDegree.trans_lt (by exact_mod_cast Nat.lt_succ_of_le hp)
  have h : p.eval z = ∑ i, (Lagrange.basis Finset.univ w i).eval z * p.eval (w i) := by
    conv_lhs => rw [Lagrange.eq_interpolate hw.injOn hd]
    simp only [Lagrange.interpolate_apply, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C]
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  rw [h]
  simpa only [norm_mul, mul_pow, Fintype.card_fin, Nat.cast_add, Nat.cast_one] using
    norm_sum_sq_le_card_mul_sum_norm_sq (fun i ↦
      (Lagrange.basis Finset.univ w i).eval z * p.eval (w i))

end NHBandPoisson
