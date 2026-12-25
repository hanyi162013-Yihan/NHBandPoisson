module

public import NHBandPoisson.OpenKernelRowConstraint
public import NHBandPoisson.GaussianRegression
public import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-! The fixed-parameter chart Jacobian in coordinate-free Gram form. -/

@[expose] public section

open scoped Matrix BigOperators ComplexConjugate

namespace NHBandPoisson

variable {I : Type*} [Fintype I] [DecidableEq I]

theorem sum_split_pinned {R : Type*} [AddCommMonoid R] (f : I → R) (i : I) :
    ∑ j, f j = (∑ j : RowOffPin i, f j.val) + f i := by
  have h := Finset.sum_erase_add Finset.univ f (Finset.mem_univ i)
  have he : Finset.univ.erase i = Finset.univ.filter (· ≠ i) := by ext j; simp
  rw [he] at h
  rw [← Finset.sum_subtype_eq_sum_filter (s := Finset.univ) (p := (· ≠ i)) f,
    Finset.subtype_univ] at h
  exact h.symm

/-- If one input coordinate is pinned at one, the absolute square of the
minor with that coordinate removed is the Gram determinant divided by
the total squared length. This also holds for singular tangent matrices. -/
theorem det_gram_eq_pinnedMinor {i : I} (C : Matrix (RowOffPin i) I ℂ)
    (v : I → ℂ) (hvi : v i = 1) (hv : C *ᵥ v = 0) :
    (C * Cᴴ).det =
      ((‖(C.submatrix id Subtype.val).det‖^2 * (∑ j, ‖v j‖^2) : ℝ) : ℂ) := by
  let B : Matrix (RowOffPin i) (RowOffPin i) ℂ := C.submatrix id Subtype.val
  let x (j : RowOffPin i) := v j.val
  let X := Matrix.replicateCol Unit x
  let d (r : RowOffPin i) := C r i
  have hd (r : RowOffPin i) : d r = - (B *ᵥ x) r := by
    have h := congrFun hv r
    change (∑ j, C r j * v j) = 0 at h
    rw [sum_split_pinned _ i, hvi, mul_one] at h
    change (B *ᵥ x) r + d r = 0 at h
    exact eq_neg_of_add_eq_zero_left ((add_comm _ _).trans h)
  have hG : C * Cᴴ = B * (1 + X * Xᴴ) * Bᴴ := by
    rw [Matrix.mul_add, Matrix.mul_one, Matrix.add_mul, ← Matrix.mul_assoc B X Xᴴ,
      Matrix.mul_assoc (B * X) Xᴴ Bᴴ, ← Matrix.conjTranspose_mul]
    ext r s
    simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.conjTranspose_apply]
    rw [sum_split_pinned _ i, Fintype.sum_unique
      (fun j : Unit ↦ (∑ k, B r k * X k j) * star (∑ k, B s k * X k j))]
    have hx (t : RowOffPin i) : (∑ j, B t j * X j ()) = -d t := by
      change (B *ᵥ x) t = -d t
      rw [hd t, neg_neg]
    rw [hx r, hx s, star_neg, neg_mul_neg]
    rfl
  have hX : Xᴴ = Matrix.replicateRow Unit (fun j ↦ conj (x j)) := by ext r s; rfl
  rw [hG, Matrix.det_mul, Matrix.det_mul, Matrix.det_conjTranspose, hX,
    Matrix.det_one_add_replicateCol_mul_replicateRow]
  have hN : (fun j : RowOffPin i ↦ conj (x j)) ⬝ᵥ x = ((∑ j, ‖x j‖^2 : ℝ) : ℂ) := by
    rw [← sum_mul_conj_eq_norm_sq x]
    exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  rw [hN, sum_split_pinned _ i, hvi, norm_one, one_pow, Complex.ofReal_mul, Complex.ofReal_add,
    Complex.ofReal_one, Complex.ofReal_pow, ← Complex.mul_conj']
  change B.det * (1 + (↑(∑ j, ‖x j‖^2 : ℝ) : ℂ)) * conj B.det = _
  ring

end NHBandPoisson
