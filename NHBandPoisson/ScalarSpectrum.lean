module

public import NHBandPoisson.Eigenvalues

/-! Translation of the root multiset under a scalar matrix shift. -/

@[expose] public section

open scoped Matrix BigOperators Polynomial

namespace NHBandPoisson

variable {I R : Type*} [Fintype I] [DecidableEq I] [AddCommMonoid R]

theorem charpoly_add_scalar (A : Matrix I I ℂ) (t : ℂ) :
    (A + t • 1).charpoly = A.charpoly.comp (Polynomial.X - Polynomial.C t) := by
  have h : A + t • 1 = A - Matrix.scalar I (-t) := by
    ext i j
    by_cases he : i = j <;> simp [Matrix.scalar_apply, he]
  rw [h, Matrix.charpoly_sub_scalar, map_neg, sub_eq_add_neg]

theorem roots_charpoly_add_scalar (A : Matrix I I ℂ) (t : ℂ) :
    (A + t • 1).charpoly.roots = A.charpoly.roots.map (fun w ↦ w + t) := by
  rw [charpoly_add_scalar]
  have h : Polynomial.X - Polynomial.C t =
      Polynomial.C (1 : ℂ) * Polynomial.X + Polynomial.C (-t) := by simp [sub_eq_add_neg]
  rw [h, Polynomial.roots_comp_C_mul_X_add_C _ _ _ isUnit_one]
  simp

theorem sum_orderedEigenvalues_eq_sum_roots (A : Matrix I I ℂ) (F : ℂ → R) :
    (∑ j, F (orderedEigenvalues A j)) = (A.charpoly.roots.map F).sum := by
  rw [← orderedEigenvalues_multiset]
  change _ = (List.map F (List.ofFn (orderedEigenvalues A))).sum
  rw [List.map_ofFn, List.sum_ofFn]
  rfl

/-- Every sum of eigenvalue observables is translated exactly by the scalar,
including multiplicities and without requiring a choice of compatible orderings. -/
theorem sum_orderedEigenvalues_add_scalar (A : Matrix I I ℂ) (t : ℂ) (F : ℂ → R) :
    (∑ j, F (orderedEigenvalues (A + t • 1) j)) = ∑ j, F (orderedEigenvalues A j + t) := by
  rw [sum_orderedEigenvalues_eq_sum_roots, roots_charpoly_add_scalar, Multiset.map_map]
  exact (sum_orderedEigenvalues_eq_sum_roots A (F ∘ fun w ↦ w + t)).symm

end NHBandPoisson
