module

public import NHBandPoisson.CrossoverCholeskyCoordinateVolume

/-! Right multiplication by a positive diagonal shifts the log
diagonal and scales the strict lower entries by their column factors.
The change in the Cholesky volume is the inverse adjoint determinant. -/

@[expose] public noncomputable section

open Matrix

namespace NHBandPoisson

def crossoverCholeskyLogVolume {k : ℕ} (s : Fin k → ℝ) : ℝ :=
  Real.exp (-(∑ i, 2 * (i.val : ℝ) * s i))

def crossoverCholeskyRightDiagonalChart {k : ℕ} (x : Fin k → ℝ) :
    Matrix (Fin k ⊕ (FlagLowerEntry k × Fin 2)) (Fin k ⊕ (FlagLowerEntry k × Fin 2)) ℝ :=
  Matrix.fromBlocks 1 0 0 (Matrix.diagonal fun p ↦ Real.exp (x p.1.1))

theorem det_crossoverCholeskyRightDiagonalChart {k : ℕ} (x : Fin k → ℝ) :
    (crossoverCholeskyRightDiagonalChart x).det =
      Real.exp (∑ j, ∑ i : Fin k, if j < i then 2 * x j else 0) := by
  unfold crossoverCholeskyRightDiagonalChart
  rw [Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, one_mul, Matrix.det_diagonal,
    Fintype.prod_prod_type, Fintype.prod_sigma]
  simp only [← Real.exp_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Finset.sum_filter]
  calc
    _ = ∑ i : {i : Fin k // j < i}, 2 * x j := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [Finset.sum_const, nsmul_eq_mul]
    _ = _ := (Finset.sum_subtype (Finset.univ.filter (j < ·)) (fun i ↦ by simp)
      (fun _ ↦ 2 * x j)).symm

theorem crossoverCholeskyLogVolume_right_diagonal_ratio {k : ℕ} (s x : Fin k → ℝ) :
    (crossoverCholeskyRightDiagonalChart x).det * crossoverCholeskyLogVolume (s + x) /
      crossoverCholeskyLogVolume s =
      (crossoverCholeskyAdjointDiagonal (-x)).det := by
  rw [det_crossoverCholeskyRightDiagonalChart, det_crossoverCholeskyAdjointDiagonal,
    ← sum_crossoverCholeskyRootDifferences]
  unfold crossoverCholeskyLogVolume
  rw [← Real.exp_add, ← Real.exp_sub]
  have hRow (i : Fin k) :
      (∑ j : Fin k, if j < i then 2 * x i else 0) = 2 * (i.val : ℝ) * x i := by
    rw [← Finset.sum_filter, show Finset.univ.filter (· < i) = Finset.Iio i by ext j; simp,
      Finset.sum_const, nsmul_eq_mul, Fin.card_Iio]
    ring
  have hTerm (i j : Fin k) :
      (if j < i then 2 * ((-x) i - (-x) j) else 0) =
        (if j < i then 2 * x j else 0) - (if j < i then 2 * x i else 0) := by
    by_cases h : j < i <;> simp only [h, ite_true, ite_false, Pi.neg_apply] <;> ring
  have hRoot :
      (∑ i, ∑ j : Fin k, if j < i then 2 * ((-x) i - (-x) j) else 0) =
      (∑ j, ∑ i : Fin k, if j < i then 2 * x j else 0) - ∑ i, 2 * (i.val : ℝ) * x i := by
    simp_rw [hTerm, Finset.sum_sub_distrib, hRow]
    rw [Finset.sum_comm (f := fun i j : Fin k ↦ if j < i then 2 * x j else 0)]
  congr 1
  rw [hRoot]
  simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  ring

end NHBandPoisson
