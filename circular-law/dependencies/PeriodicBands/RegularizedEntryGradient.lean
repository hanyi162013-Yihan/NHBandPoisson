module

public import EllipticLaw.Appendix.RegularizedGradientBound
public import Mathlib.Analysis.Calculus.MeanValue

/-! # The dimension-sharp single-entry gradient for C.12

The same completed square used for the Frobenius gradient gives a bound on
each individual coefficient. A real entry therefore has derivative at most
1/(2 N eta), including for singular matrices and without a matrix-norm cap.
-/

@[expose] public section
noncomputable section
open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.Elementwise
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 6000000

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem regularized_gradient_completed_square (A : Matrix ι ι ℂ) {η : ℝ} (hη : 0 < η) :
    let B := (EllipticLaw.regularizedGram A η)⁻¹
    let C := B * Aᴴ
    let Q : Matrix ι ι ℂ := 1 - (2 * η ^ 2 : ℂ) • B
    Q * Qᴴ = 1 - (4 * η ^ 2 : ℂ) • (C * Cᴴ) := by
  intro B C Q
  have hB : B.IsHermitian := (EllipticLaw.regularizedGram_isHermitian A η).inv
  have hC : C * Cᴴ = B - (η ^ 2 : ℂ) • (B * B) :=
    EllipticLaw.regularized_gradient_coefficient_gram A hη
  rw [hC]
  dsimp only [Q]
  simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
    hB.eq, star_mul, star_pow, star_ofNat, Complex.star_def, Complex.conj_ofReal,
    Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
    Matrix.mul_one]
  module

theorem matrix_gram_diagonal_real (C : Matrix ι ι ℂ) (i : ι) :
    (C * Cᴴ) i i = ((∑ j, ‖C i j‖ ^ 2 : ℝ) : ℂ) := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
  rw [Complex.ofReal_sum]
  exact Finset.sum_congr rfl (fun j _ => (EllipticLaw.norm_sq_as_mul_conj _).symm)

theorem regularized_gradient_entry_square_bound (A : Matrix ι ι ℂ) {η : ℝ} (hη : 0 < η)
    (i j : ι) :
    4 * η ^ 2 * ‖((EllipticLaw.regularizedGram A η)⁻¹ * Aᴴ) i j‖ ^ 2 ≤ 1 := by
  let C := (EllipticLaw.regularizedGram A η)⁻¹ * Aᴴ
  let Q : Matrix ι ι ℂ := 1 - (2 * η ^ 2 : ℂ) • (EllipticLaw.regularizedGram A η)⁻¹
  have hEq := congrArg (fun T : Matrix ι ι ℂ => (T i i).re) (regularized_gradient_completed_square A hη)
  change ((Q * Qᴴ) i i).re = ((1 - (4 * η ^ 2 : ℂ) • (C * Cᴴ)) i i).re at hEq
  rw [matrix_gram_diagonal_real, Matrix.sub_apply, Matrix.one_apply_eq,
    Matrix.smul_apply, matrix_gram_diagonal_real] at hEq
  simp only [Complex.ofReal_re, Complex.sub_re, smul_eq_mul, Complex.mul_re,
    Complex.ofReal_im, mul_zero, sub_zero, Complex.one_re] at hEq
  norm_num [Complex.mul_re, pow_two] at hEq
  simp only [← pow_two] at hEq
  have hQ : 0 ≤ ∑ k, ‖Q i k‖ ^ 2 := Finset.sum_nonneg (fun k _ => sq_nonneg _)
  have hSingle : ‖C i j‖ ^ 2 ≤ ∑ k, ‖C i k‖ ^ 2 :=
    Finset.single_le_sum (f := fun k => ‖C i k‖ ^ 2) (fun k _ => sq_nonneg _) (Finset.mem_univ j)
  have hScaled := mul_le_mul_of_nonneg_left hSingle (show 0 ≤ 4 * η ^ 2 by positivity)
  change 4 * η ^ 2 * ‖C i j‖ ^ 2 ≤ 1
  nlinarith

theorem regularized_gradient_entry_norm_bound (A : Matrix ι ι ℂ) {η : ℝ} (hη : 0 < η)
    (i j : ι) : ‖((EllipticLaw.regularizedGram A η)⁻¹ * Aᴴ) i j‖ ≤ 1 / (2 * η) := by
  have h := regularized_gradient_entry_square_bound A hη i j
  apply (le_div_iff₀ (by positivity : 0 < 2 * η)).mpr
  nlinarith [norm_nonneg (((EllipticLaw.regularizedGram A η)⁻¹ * Aᴴ) i j)]

theorem regularizedLogDet_single_entry_derivative_bound (A : Matrix ι ι ℂ) [Nonempty ι]
    {η : ℝ} (hη : 0 < η) (i j : ι) :
    ‖fderiv ℝ (fun B : Matrix ι ι ℂ => EllipticLaw.regularizedLogDet B η) A (Matrix.single i j 1)‖ ≤
      1 / (2 * η * Fintype.card ι) := by
  have hn : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  rw [EllipticLaw.fderiv_regularizedLogDet_trace_form A _ hη, Matrix.trace_mul_single]
  simp only [MulOpposite.op_one, one_smul, Real.norm_eq_abs, abs_div, abs_of_pos hn]
  calc
    _ ≤ ‖((EllipticLaw.regularizedGram A η)⁻¹ * Aᴴ) j i‖ / Fintype.card ι :=
      div_le_div_of_nonneg_right (Complex.abs_re_le_norm _) hn.le
    _ ≤ (1 / (2 * η)) / Fintype.card ι :=
      div_le_div_of_nonneg_right (regularized_gradient_entry_norm_bound A hη j i) hn.le
    _ = _ := by ring

end PeriodicBands
