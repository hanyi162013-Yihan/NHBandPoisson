module

public import PeriodicBands.RegularizedEntryHigherDerivatives
public import PeriodicBands.ScalarTaylorTwoBounds

/-! # The actual matrix Taylor remainder C.32

The quadratic estimate controls large increments and the cubic estimate
controls small increments. Their common minimum requires only a second
moment after integration against the original entry law.
-/

@[expose] public section
noncomputable section
open Matrix
open scoped Matrix.Norms.Elementwise
namespace PeriodicBands
open EllipticLaw
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 7000000

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

theorem regularizedEntryLine_contDiff (A : Matrix ι ι ℂ) {η : ℝ} (hη : 0 < η) (i j : ι) :
    ContDiff ℝ 3 (regularizedEntryLine A η i j) := by
  change ContDiff ℝ 3 (fun t : ℝ => regularizedLogDet (A + t • Matrix.single i j 1) η)
  exact (contDiff_regularizedLogDet (ι := ι) 3 hη).comp (by fun_prop)

theorem regularized_entry_C32 (A : Matrix ι ι ℂ) {η : ℝ} (hη : 0 < η) (i j : ι) (x : ℝ) :
    |regularizedEntryLine A η i j x - quadraticTaylorAtZero (regularizedEntryLine A η i j) x| ≤
      (2 * x ^ 2 / (Fintype.card ι * η ^ 2)) * min 1 (|x| / η) := by
  have hn : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hC₂ : ∀ t, |iteratedDeriv 2 (regularizedEntryLine A η i j) t| ≤ 2 / (Fintype.card ι * η ^ 2) := by
    intro t
    rw [regularizedEntryLine_iteratedDeriv_two A hη]
    simpa only [Real.norm_eq_abs] using regularizedEntryDerivative2_norm_bound A hη i j t
  have hC₃ : ∀ t, |iteratedDeriv 3 (regularizedEntryLine A η i j) t| ≤ 8 / (Fintype.card ι * η ^ 3) := by
    intro t
    rw [regularizedEntryLine_iteratedDeriv_three A hη]
    simpa only [Real.norm_eq_abs] using regularizedEntryDerivative3_norm_bound A hη i j t
  have hQuadratic := quadratic_taylor_remainder_quadratic_bound (regularizedEntryLine_contDiff A hη i j) hC₂ x
  have hCubic := quadratic_taylor_remainder_cubic_bound (regularizedEntryLine_contDiff A hη i j) hC₃ x
  by_cases hCut : |x| / η ≤ 1
  · rw [min_eq_right hCut]
    have hRatio : 0 ≤ |x| ^ 3 / (Fintype.card ι * η ^ 3) := by positivity
    have hCubicRhs : (8 / (Fintype.card ι * η ^ 3)) * |x| ^ 3 / 6 =
        (4 / 3 : ℝ) * (|x| ^ 3 / (Fintype.card ι * η ^ 3)) := by ring
    have hTarget : (2 * x ^ 2 / (Fintype.card ι * η ^ 2)) * (|x| / η) =
        2 * (|x| ^ 3 / (Fintype.card ι * η ^ 3)) := by rw [← sq_abs x]; ring
    rw [hTarget]
    rw [hCubicRhs] at hCubic
    linarith
  · rw [min_eq_left (le_of_lt (lt_of_not_ge hCut)), mul_one]
    exact hQuadratic.trans_eq (by ring)

theorem regularized_entry_C32_scaled (A : Matrix ι ι ℂ) {η s : ℝ} (hη : 0 < η) (hs : 0 ≤ s)
    (i j : ι) (y : ℝ) :
    |regularizedEntryLine A η i j (Real.sqrt s * y) -
      quadraticTaylorAtZero (regularizedEntryLine A η i j) (Real.sqrt s * y)| ≤
        (2 * s * y ^ 2 / (Fintype.card ι * η ^ 2)) * min 1 (Real.sqrt s * |y| / η) := by
  have h := regularized_entry_C32 A hη i j (Real.sqrt s * y)
  simpa only [mul_pow, Real.sq_sqrt hs, abs_mul, abs_of_nonneg (Real.sqrt_nonneg s), mul_assoc] using h

end PeriodicBands
