module

public import PeriodicBands.CoisometryColumnInverse

/-! # Operator and energy bounds for an original row's weighted quotient -/

@[expose] public section
noncomputable section
open Matrix
open scoped BigOperators Matrix.Norms.L2Operator
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4000000

def weightedQuotientMatrix {r w : ℕ} (P : Matrix (Fin r) (Fin w) ℂ) (θ : Fin w → ℝ) :
    Matrix (Fin r) (Fin w) ℂ := fun i j => P i j * (θ j : ℂ)

theorem coisometry_norm_le_one {r w : ℕ} (P : Matrix (Fin r) (Fin w) ℂ)
    (hP : P * P.conjTranspose = 1) : ‖P‖ ≤ 1 := by
  by_cases hr : r = 0
  · subst r
    have hZero : P = 0 := Subsingleton.elim _ _
    rw [hZero, norm_zero]
    norm_num
  · letI : NeZero r := ⟨hr⟩
    have h := rectangular_l2_norm_self_mul_conjTranspose P
    rw [hP, norm_one] at h
    nlinarith [norm_nonneg P]

theorem coisometry_row_energy {r w : ℕ} (P : Matrix (Fin r) (Fin w) ℂ)
    (hP : P * P.conjTranspose = 1) (i : Fin r) : ∑ j, ‖P i j‖ ^ 2 = 1 := by
  have h := congrFun (congrFun hP i) i
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] at h
  simp only [Complex.star_def, Complex.mul_conj] at h
  have hRe := congrArg Complex.re h
  rw [← Complex.reCLM_apply, map_sum] at hRe
  simpa only [Complex.reCLM_apply, Complex.ofReal_re, Complex.one_re, Complex.normSq_eq_norm_sq] using hRe

theorem coisometry_total_energy {r w : ℕ} (P : Matrix (Fin r) (Fin w) ℂ)
    (hP : P * P.conjTranspose = 1) : (∑ i, ∑ j, ‖P i j‖ ^ 2) = r := by
  simp only [coisometry_row_energy P hP, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one]

theorem weightedQuotientMatrix_norm_bound {r w : ℕ} (P : Matrix (Fin r) (Fin w) ℂ)
    (hP : P * P.conjTranspose = 1) (θ : Fin w → ℝ) {L : ℝ} (hL : 0 ≤ L)
    (hθ : ∀ j, θ j ∈ Set.Icc 0 L) : ‖weightedQuotientMatrix P θ‖ ≤ L := by
  have hEq : weightedQuotientMatrix P θ = P * Matrix.diagonal (fun j => (θ j : ℂ)) := by
    ext i j
    rw [Matrix.mul_diagonal]
    rfl
  have hDiag : ‖(Matrix.diagonal (fun j => (θ j : ℂ)) : Matrix (Fin w) (Fin w) ℂ)‖ ≤ L := by
    rw [Matrix.l2_opNorm_diagonal]
    apply (pi_norm_le_iff_of_nonneg hL).mpr
    intro j
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hθ j).1]
    exact (hθ j).2
  rw [hEq]
  exact (Matrix.l2_opNorm_mul _ _).trans
    (by simpa only [one_mul] using mul_le_mul (coisometry_norm_le_one P hP) hDiag (norm_nonneg _) zero_le_one)

theorem weightedQuotientMatrix_energy_lower {r w : ℕ} (P : Matrix (Fin r) (Fin w) ℂ)
    (hP : P * P.conjTranspose = 1) (θ : Fin w → ℝ) {ell : ℝ} (hell : 0 ≤ ell)
    (hθ : ∀ j, ell ≤ θ j) : ell ^ 2 * r ≤ ∑ i, ∑ j, ‖weightedQuotientMatrix P θ i j‖ ^ 2 := by
  rw [← coisometry_total_energy P hP, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  rw [weightedQuotientMatrix, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (hell.trans (hθ j)), mul_pow]
  have h := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hell (hθ j) 2) (sq_nonneg ‖P i j‖)
  simpa only [mul_comm] using h

end PeriodicBands
