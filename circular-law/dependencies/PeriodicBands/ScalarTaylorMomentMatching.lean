module

public import PeriodicBands.ScalarTaylorTwoBounds
public import PeriodicBands.RealEntryLaw

/-! # Exact expectation of a second-order Taylor polynomial under original laws -/

@[expose] public section
noncomputable section
open MeasureTheory
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 5000000

theorem quadraticTaylor_scaled_identity (f : ℝ → ℝ) {s : ℝ} (hs : 0 ≤ s) (y : ℝ) :
    quadraticTaylorAtZero f (Real.sqrt s * y) =
      f 0 + (deriv f 0 * Real.sqrt s) * y + (iteratedDeriv 2 f 0 * s / 2) * y ^ 2 := by
  unfold quadraticTaylorAtZero
  rw [mul_pow, Real.sq_sqrt hs]
  ring

theorem quadraticTaylor_scaled_integrable (L : RealEntryLaw) (f : ℝ → ℝ) {s : ℝ} (hs : 0 ≤ s) :
    Integrable (fun y => quadraticTaylorAtZero f (Real.sqrt s * y)) L.law := by
  simp_rw [quadraticTaylor_scaled_identity f hs]
  exact ((integrable_const _).add (L.integrable.const_mul _)).add (L.square_integrable.const_mul _)

theorem quadraticTaylor_scaled_expectation (L : RealEntryLaw) (f : ℝ → ℝ) {s : ℝ} (hs : 0 ≤ s) :
    (∫ y, quadraticTaylorAtZero f (Real.sqrt s * y) ∂L.law) =
      f 0 + iteratedDeriv 2 f 0 * s / 2 := by
  simp_rw [quadraticTaylor_scaled_identity f hs]
  have hLin : Integrable (fun y : ℝ => f 0 + (deriv f 0 * Real.sqrt s) * y) L.law :=
    (integrable_const _).add (L.integrable.const_mul _)
  rw [integral_add hLin (L.square_integrable.const_mul _),
    integral_add (integrable_const _) (L.integrable.const_mul _), integral_const_mul,
    integral_const_mul, L.centered, L.variance, integral_const]
  simp only [probReal_univ, one_smul, mul_zero, mul_one, add_zero]

theorem quadraticTaylor_scaled_moment_matching (L R : RealEntryLaw) (f : ℝ → ℝ) {s : ℝ} (hs : 0 ≤ s) :
    (∫ y, quadraticTaylorAtZero f (Real.sqrt s * y) ∂L.law) =
      ∫ y, quadraticTaylorAtZero f (Real.sqrt s * y) ∂R.law := by
  rw [quadraticTaylor_scaled_expectation L f hs, quadraticTaylor_scaled_expectation R f hs]

end PeriodicBands
