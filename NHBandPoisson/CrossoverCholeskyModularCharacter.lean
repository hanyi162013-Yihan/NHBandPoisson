module

public import NHBandPoisson.CrossoverConeSpectralMetric
public import NHBandPoisson.SchurFlagJacobian
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! Diagonal conjugation on the strict lower triangular real tangent
has determinant equal to the Cholesky modular character. -/

@[expose] public noncomputable section

open Function Matrix

namespace NHBandPoisson

def crossoverCholeskyLowerReadout {k : ℕ} (A : Matrix (Fin k) (Fin k) ℂ)
    (p : FlagLowerEntry k × Fin 2) : ℝ :=
  if p.2 = 0 then (A p.1.2 p.1.1).re else (A p.1.2 p.1.1).im

def crossoverCholeskyAdjointDiagonal {k : ℕ} (x : Fin k → ℝ) :
    Matrix (FlagLowerEntry k × Fin 2) (FlagLowerEntry k × Fin 2) ℝ :=
  Matrix.diagonal fun p ↦ Real.exp (x p.1.2 - x p.1.1)

theorem crossoverCholeskyLowerReadout_diag_conjugation {k : ℕ} (x : Fin k → ℝ)
    (A : Matrix (Fin k) (Fin k) ℂ) :
    crossoverCholeskyLowerReadout
      ((crossoverConeSpectralPoint x * A) * crossoverConeSpectralPoint (-x)) =
      (crossoverCholeskyAdjointDiagonal x).mulVec (crossoverCholeskyLowerReadout A) := by
  funext p
  rcases p with ⟨⟨j, i⟩, d⟩
  rw [crossoverCholeskyAdjointDiagonal, Matrix.mulVec_diagonal]
  unfold crossoverCholeskyLowerReadout crossoverConeSpectralPoint
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  have hFactor : ((Real.exp (x i) : ℂ) * A i j) *
      (Real.exp ((-x) j) : ℂ) =
        (Real.exp (x i - x j) : ℂ) * A i j := by
    rw [mul_right_comm, ← Complex.ofReal_mul, ← Real.exp_add, sub_eq_add_neg]
    rfl
  rw [hFactor]
  by_cases hd : d = 0
  · simp only [hd, ite_true, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  · simp only [hd, ite_false, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]

theorem det_crossoverCholeskyAdjointDiagonal {k : ℕ} (x : Fin k → ℝ) :
    (crossoverCholeskyAdjointDiagonal x).det =
      Real.exp (∑ i, 4 * ((i.val : ℝ) - ginibreWeylFrequencyCenter k) * x i) := by
  unfold crossoverCholeskyAdjointDiagonal
  rw [Matrix.det_diagonal, Fintype.prod_prod_type, Fintype.prod_sigma]
  simp only [← Real.exp_sum]
  congr 1
  rw [← sum_crossoverCholeskyRootDifferences]
  rw [Finset.sum_comm (f := fun i j : Fin k ↦ if j < i then 2 * (x i - x j) else 0)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Finset.sum_filter]
  calc
    _ = ∑ i : {i : Fin k // j < i}, 2 * (x i - x j) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [Finset.sum_const, nsmul_eq_mul, mul_sub]
    _ = _ := (Finset.sum_subtype (Finset.univ.filter (j < ·)) (fun i ↦ by simp)
      (fun i ↦ 2 * (x i - x j))).symm

theorem hasDerivAt_log_det_crossoverCholeskyAdjointDiagonal {k : ℕ}
    (x : Fin k → ℝ) (i : Fin k) (t : ℝ) :
    HasDerivAt (fun y : ℝ ↦ Real.log (crossoverCholeskyAdjointDiagonal (update x i y)).det)
      (4 * ((i.val : ℝ) - ginibreWeylFrequencyCenter k)) t := by
  simp_rw [det_crossoverCholeskyAdjointDiagonal, Real.log_exp]
  have hTerm (j : Fin k) :
      HasDerivAt (fun y : ℝ ↦ 4 * ((j.val : ℝ) - ginibreWeylFrequencyCenter k) * update x i y j)
        (if j = i then 4 * ((j.val : ℝ) - ginibreWeylFrequencyCenter k) else 0) t := by
    by_cases hj : j = i
    · subst j
      simpa only [update_self, ite_true, id_eq, mul_one] using
        (hasDerivAt_id t).const_mul (4 * ((i.val : ℝ) - ginibreWeylFrequencyCenter k))
    · simpa only [update_of_ne hj, ite_eq_right hj] using
        hasDerivAt_const t (4 * ((j.val : ℝ) - ginibreWeylFrequencyCenter k) * x j)
  have hSum := HasDerivAt.fun_sum (u := Finset.univ) (fun j _ ↦ hTerm j)
  have hEval : (∑ j : Fin k, if j = i then 4 * ((j.val : ℝ) - ginibreWeylFrequencyCenter k)
      else 0) = 4 * ((i.val : ℝ) - ginibreWeylFrequencyCenter k) := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      simp [hji]
    · simp
  rw [hEval] at hSum
  exact hSum

end NHBandPoisson
