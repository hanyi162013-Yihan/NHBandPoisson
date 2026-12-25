module

public import PeriodicBands.SingularHilbertSchmidtQuantile
public import PeriodicBands.ExtendedEmpiricalLog
public import Mathlib.Analysis.InnerProductSpace.NormDet
public import EllipticLaw.Appendix.RandomPotentialLocalL2

/-! # Actual singular logarithms, determinant factorization and energy control -/

@[expose] public section
noncomputable section
open MeasureTheory Matrix
open scoped BigOperators
namespace PeriodicBands
open EllipticLaw
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 6000000

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem matrix_singular_product (A : Matrix ι ι ℂ) :
    (∏ i : Fin (Fintype.card ι), matrixSingularValues A i) = ‖A.det‖ := by
  have h := A.toEuclideanLin.normDet_eq_prod_singularValues
  have hDet : A.toEuclideanLin.det = A.det := by
    rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, LinearMap.det_toLin]
  have hn : Module.finrank ℂ (EuclideanSpace ℂ ι) = Fintype.card ι := by simp
  rw [LinearMap.normDet_eq_norm_det, hDet, hn, ← Fin.prod_univ_eq_prod_range] at h
  exact h.symm

theorem matrix_singular_pos_of_det_ne_zero (A : Matrix ι ι ℂ) (hA : A.det ≠ 0)
    (i : Fin (Fintype.card ι)) : 0 < matrixSingularValues A i := by
  have hProd : (∏ j : Fin (Fintype.card ι), matrixSingularValues A j) ≠ 0 := by
    rw [matrix_singular_product]
    exact norm_ne_zero_iff.mpr hA
  exact lt_of_le_of_ne (A.toEuclideanLin.singularValues_nonneg i)
    (Ne.symm ((Finset.prod_ne_zero_iff.mp hProd) i (Finset.mem_univ i)))

theorem matrix_singular_log_sum (A : Matrix ι ι ℂ) (hA : A.det ≠ 0) :
    (∑ i : Fin (Fintype.card ι), Real.log (matrixSingularValues A i)) = Real.log ‖A.det‖ := by
  rw [← Real.log_prod (fun i _ => (matrix_singular_pos_of_det_ne_zero A hA i).ne'), matrix_singular_product]

def matrixPositiveSingularLog (A : Matrix ι ι ℂ) : ℝ :=
  (∑ i : Fin (Fintype.card ι), max 0 (Real.log (matrixSingularValues A i))) / Fintype.card ι

def matrixNegativeSingularLog (A : Matrix ι ι ℂ) : ℝ :=
  (∑ i : Fin (Fintype.card ι), negativeLog (matrixSingularValues A i)) / Fintype.card ι

theorem positive_log_square_le_square {x : ℝ} (hx : 0 ≤ x) :
    max 0 (Real.log x) ^ 2 ≤ x ^ 2 := by
  have hLe : max 0 (Real.log x) ≤ x := by
    apply max_le hx
    by_cases hz : x = 0
    · simp [hz]
    · linarith [Real.log_le_sub_one_of_pos (lt_of_le_of_ne hx (Ne.symm hz))]
  exact pow_le_pow_left₀ (le_max_left _ _) hLe 2

theorem matrixPositiveSingularLog_nonneg (A : Matrix ι ι ℂ) : 0 ≤ matrixPositiveSingularLog A := by
  exact div_nonneg (Finset.sum_nonneg (fun i _ => le_max_left _ _)) (Nat.cast_nonneg _)

theorem matrixNegativeSingularLog_nonneg (A : Matrix ι ι ℂ) : 0 ≤ matrixNegativeSingularLog A := by
  exact div_nonneg (Finset.sum_nonneg (fun i _ => negativeLog_nonneg _)) (Nat.cast_nonneg _)

theorem matrixPositiveSingularLog_square_bound [Nonempty ι] (A : Matrix ι ι ℂ) :
    matrixPositiveSingularLog A ^ 2 ≤ matrixFrobeniusSq A / Fintype.card ι := by
  have hN : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq (s := Finset.univ)
    (fun i : Fin (Fintype.card ι) => max 0 (Real.log (matrixSingularValues A i))) (fun _ => (1 : ℝ))
  have hSum : (∑ i : Fin (Fintype.card ι), max 0 (Real.log (matrixSingularValues A i)) ^ 2) ≤ matrixFrobeniusSq A := by
    calc
      _ ≤ ∑ i : Fin (Fintype.card ι), matrixSingularValues A i ^ 2 :=
        Finset.sum_le_sum (fun i _ => positive_log_square_le_square (A.toEuclideanLin.singularValues_nonneg i))
      _ = _ := matrix_singular_square_sum A
  simp only [mul_one, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at hCS
  have h := hCS.trans (mul_le_mul_of_nonneg_right hSum hN.le)
  unfold matrixPositiveSingularLog
  rw [div_pow]
  apply (div_le_iff₀ (sq_pos_of_pos hN)).mpr
  convert h using 1 <;> field_simp

theorem matrix_singular_log_decomposition (A : Matrix ι ι ℂ) (hA : A.det ≠ 0) :
    matrixPositiveSingularLog A - matrixNegativeSingularLog A = Real.log ‖A.det‖ / Fintype.card ι := by
  rw [matrixPositiveSingularLog, matrixNegativeSingularLog, ← sub_div, ← Finset.sum_sub_distrib]
  rw [← matrix_singular_log_sum A hA]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  unfold negativeLog
  by_cases hx : 0 ≤ Real.log (matrixSingularValues A i)
  · rw [max_eq_right hx, max_eq_left (by linarith : -Real.log (matrixSingularValues A i) ≤ 0)]
    ring
  · rw [max_eq_left (le_of_not_ge hx), max_eq_right (by linarith : 0 ≤ -Real.log (matrixSingularValues A i))]
    ring

theorem matrixNegativeSingularLog_square_bound [Nonempty ι]
    (A : Matrix ι ι ℂ) (hA : A.det ≠ 0) :
    matrixNegativeSingularLog A ^ 2 ≤ 2 * matrixFrobeniusSq A / Fintype.card ι +
      2 * max 0 (-(Real.log ‖A.det‖ / Fintype.card ι)) ^ 2 := by
  have hDec := matrix_singular_log_decomposition A hA
  have hN := matrixNegativeSingularLog_nonneg A
  have hP := matrixPositiveSingularLog_nonneg A
  have hLe : matrixNegativeSingularLog A ≤ matrixPositiveSingularLog A +
      max 0 (-(Real.log ‖A.det‖ / Fintype.card ι)) := by linarith [le_max_right 0 (-(Real.log ‖A.det‖ / Fintype.card ι))]
  have hSq := pow_le_pow_left₀ hN hLe 2
  have hEnergy := matrixPositiveSingularLog_square_bound A
  rw [show 2 * matrixFrobeniusSq A / Fintype.card ι = 2 * (matrixFrobeniusSq A / Fintype.card ι) by ring]
  nlinarith [sq_nonneg (matrixPositiveSingularLog A - max 0 (-(Real.log ‖A.det‖ / Fintype.card ι)))]

end PeriodicBands
