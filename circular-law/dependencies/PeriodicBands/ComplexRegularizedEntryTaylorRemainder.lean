module

public import PeriodicBands.ComplexRegularizedEntryHigherDerivatives
public import PeriodicBands.ScalarTaylorTwoBounds

/-! # The actual complex-entry C.32 Taylor remainder has a finite-second-moment truncation bound -/

@[expose] public section
noncomputable section
open Matrix
open scoped Matrix.Norms.Elementwise
namespace PeriodicBands
open EllipticLaw
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4000000

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

theorem complex_regularizedEntryLine_contDiff (A : Matrix ι ι ℂ) {η : ℝ}
    (hη : 0 < η) (i j : ι) (v : ℂ) : ContDiff ℝ 3 (complexRegularizedEntryLine A η i j v) := by
  change ContDiff ℝ 3 (fun t : ℝ => regularizedLogDet (A + t • Matrix.single i j v) η)
  exact (contDiff_regularizedLogDet (ι := ι) 3 hη).comp (by fun_prop)

theorem complex_regularized_entry_C32 (A : Matrix ι ι ℂ) {η : ℝ} (hη : 0 < η)
    (i j : ι) (v : ℂ) (x : ℝ) :
    |complexRegularizedEntryLine A η i j v x -
      quadraticTaylorAtZero (complexRegularizedEntryLine A η i j v) x| ≤
      (2 * ‖v‖ ^ 2 * x ^ 2 / (Fintype.card ι * η ^ 2)) * min 1 (‖v‖ * |x| / η) := by
  have hn : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hC₂ : ∀ t, |iteratedDeriv 2 (complexRegularizedEntryLine A η i j v) t| ≤
      2 * ‖v‖ ^ 2 / (Fintype.card ι * η ^ 2) := by
    intro t
    rw [complex_regularizedEntryLine_iteratedDeriv_two A hη]
    simpa only [Real.norm_eq_abs] using complex_regularizedEntryDerivative2_norm_bound A hη i j v t
  have hC₃ : ∀ t, |iteratedDeriv 3 (complexRegularizedEntryLine A η i j v) t| ≤
      8 * ‖v‖ ^ 3 / (Fintype.card ι * η ^ 3) := by
    intro t
    rw [complex_regularizedEntryLine_iteratedDeriv_three A hη]
    simpa only [Real.norm_eq_abs] using complex_regularizedEntryDerivative3_norm_bound A hη i j v t
  have hQuadratic := quadratic_taylor_remainder_quadratic_bound
    (complex_regularizedEntryLine_contDiff A hη i j v) hC₂ x
  have hCubic := quadratic_taylor_remainder_cubic_bound
    (complex_regularizedEntryLine_contDiff A hη i j v) hC₃ x
  by_cases hCut : ‖v‖ * |x| / η ≤ 1
  · rw [min_eq_right hCut]
    have hRatio : 0 ≤ ‖v‖ ^ 3 * |x| ^ 3 / (Fintype.card ι * η ^ 3) := by positivity
    have hCubicRhs : (8 * ‖v‖ ^ 3 / (Fintype.card ι * η ^ 3)) * |x| ^ 3 / 6 =
        (4 / 3 : ℝ) * (‖v‖ ^ 3 * |x| ^ 3 / (Fintype.card ι * η ^ 3)) := by ring
    have hTarget : (2 * ‖v‖ ^ 2 * x ^ 2 / (Fintype.card ι * η ^ 2)) * (‖v‖ * |x| / η) =
        2 * (‖v‖ ^ 3 * |x| ^ 3 / (Fintype.card ι * η ^ 3)) := by rw [← sq_abs x]; ring
    rw [hTarget]
    rw [hCubicRhs] at hCubic
    linarith
  · rw [min_eq_left (le_of_lt (lt_of_not_ge hCut)), mul_one]
    exact hQuadratic.trans_eq (by ring)

def complexRegularizedEntryQuadratic (A : Matrix ι ι ℂ) (η : ℝ) (i j : ι) (v : ℂ) : ℝ :=
  quadraticTaylorAtZero (complexRegularizedEntryLine A η i j v) 1

theorem complex_regularized_entry_C32_at_one (A : Matrix ι ι ℂ) {η : ℝ} (hη : 0 < η)
    (i j : ι) (v : ℂ) :
    |regularizedLogDet (A + Matrix.single i j v) η - complexRegularizedEntryQuadratic A η i j v| ≤
      (2 * ‖v‖ ^ 2 / (Fintype.card ι * η ^ 2)) * min 1 (‖v‖ / η) := by
  simpa only [complexRegularizedEntryLine, complexRegularizedEntryQuadratic,
    one_smul, one_pow, mul_one, abs_one] using complex_regularized_entry_C32 A hη i j v 1

theorem complex_regularized_entry_C32_scaled (A : Matrix ι ι ℂ) {η s : ℝ}
    (hη : 0 < η) (hs : 0 ≤ s) (i j : ι) (y : ℂ) :
    |regularizedLogDet (A + Matrix.single i j ((Real.sqrt s : ℂ) * y)) η -
      complexRegularizedEntryQuadratic A η i j ((Real.sqrt s : ℂ) * y)| ≤
      (2 * s * ‖y‖ ^ 2 / (Fintype.card ι * η ^ 2)) * min 1 (Real.sqrt s * ‖y‖ / η) := by
  have h := complex_regularized_entry_C32_at_one A hη i j ((Real.sqrt s : ℂ) * y)
  simpa only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg s),
    mul_pow, Real.sq_sqrt hs, mul_assoc] using h

end PeriodicBands
