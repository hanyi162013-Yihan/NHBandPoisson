module

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.MeasureTheory.Integral.Prod

/-! # The actual standard Gaussian characteristic function represents the squared-norm Laplace kernel -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem gaussian_fourier_squared_norm_kernel {a : ℝ} (ha : 0 ≤ a) (v : E) :
    (∫ y : E, Complex.exp (((Real.sqrt (2 * a) * ⟪y, v⟫ : ℝ) : ℂ) * Complex.I) ∂stdGaussian E) =
      (Real.exp (-a * ‖v‖ ^ 2) : ℂ) := by
  have h := charFun_stdGaussian (Real.sqrt (2 * a) • v)
  rw [charFun_apply] at h
  have hExponent : -(‖Real.sqrt (2 * a) • v‖ ^ 2) / 2 = -a * ‖v‖ ^ 2 := by
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (by positivity : 0 ≤ 2 * a)]
    ring
  have hExponentC : -(‖Real.sqrt (2 * a) • v‖ : ℂ) ^ 2 / 2 = ((-a * ‖v‖ ^ 2 : ℝ) : ℂ) := by
    exact_mod_cast hExponent
  rw [hExponentC] at h
  simpa only [real_inner_smul_right, ← Complex.ofReal_exp] using h

end PeriodicBands
