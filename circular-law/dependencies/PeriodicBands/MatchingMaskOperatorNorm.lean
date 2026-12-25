module

public import PeriodicBands.MatchingGaussianCoefficients
public import Mathlib.Analysis.CStarAlgebra.Matrix

/-! # A literal partial-matching deterministic shift has Euclidean operator norm at most the shift modulus -/

@[expose] public section
noncomputable section
open Matrix
open scoped BigOperators Matrix.Norms.L2Operator
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3500000

def complexMatchingMask {ι α : Type*} [DecidableEq α] (rows cols : ι → α) : Matrix ι ι ℂ :=
  fun i j => if rows i = cols j then 1 else 0

theorem complex_matching_mask_gram {ι α : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq α]
    (rows cols : ι → α) (hCols : Function.Injective cols) :
    (complexMatchingMask rows cols).conjTranspose * complexMatchingMask rows cols =
      Matrix.diagonal (fun j => ((∑ i, matchingVarianceMask rows cols i j : ℝ) : ℂ)) := by
  ext j k
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
  by_cases hjk : j = k
  · subst k
    rw [Matrix.diagonal_apply_eq, Complex.ofReal_sum]
    apply Finset.sum_congr rfl
    intro i _
    unfold complexMatchingMask matchingVarianceMask
    split_ifs <;> simp
  · rw [Matrix.diagonal_apply_ne _ hjk]
    apply Finset.sum_eq_zero
    intro i _
    by_cases hij : rows i = cols j
    · have hik : rows i ≠ cols k := fun hik => hjk (hCols (hij.symm.trans hik))
      simp only [complexMatchingMask, if_pos hij, if_neg hik, star_one, mul_zero]
    · simp [complexMatchingMask, hij]

theorem complex_matching_mask_operator_norm_le_one {ι α : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq α]
    (rows cols : ι → α) (hRows : Function.Injective rows) (hCols : Function.Injective cols) :
    ‖complexMatchingMask rows cols‖ ≤ 1 := by
  have hDiag : ‖Matrix.diagonal (fun j => ((∑ i, matchingVarianceMask rows cols i j : ℝ) : ℂ))‖ ≤ 1 := by
    rw [Matrix.l2_opNorm_diagonal]
    apply (pi_norm_le_iff_of_nonneg zero_le_one).2
    intro j
    rw [Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Finset.sum_nonneg (fun i _ => matching_variance_mask_nonneg rows cols i j))]
    exact matching_variance_mask_column_sum rows cols hRows j
  rw [← complex_matching_mask_gram rows cols hCols, Matrix.l2_opNorm_conjTranspose_mul_self] at hDiag
  nlinarith [norm_nonneg (complexMatchingMask rows cols)]

theorem matching_gaussian_shift_operator_norm {ι α : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq α]
    (rows cols : ι → α) (hRows : Function.Injective rows) (hCols : Function.Injective cols) (z : ℂ) :
    ‖matchingGaussianShift rows cols z‖ ≤ ‖z‖ := by
  have hMatrix : matchingGaussianShift rows cols z = (-z) • complexMatchingMask rows cols := by
    ext i j
    change (if rows i = cols j then -z else 0) = (-z) * (if rows i = cols j then 1 else 0)
    split_ifs <;> simp
  rw [hMatrix, norm_smul, norm_neg]
  simpa only [mul_one] using mul_le_mul_of_nonneg_left
    (complex_matching_mask_operator_norm_le_one rows cols hRows hCols) (norm_nonneg z)

end PeriodicBands
