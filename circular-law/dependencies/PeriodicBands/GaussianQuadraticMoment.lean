module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-! # The one-dimensional auxiliary Gaussian quadratic moment

The exact density integral is computed directly. For 0 <= a <= 1/4,
the moment is at most exp(4a), a convenient bound for tensorization.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real
open scoped NNReal
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2500000

theorem gaussian_quadratic_integral_formula {a : ℝ} (ha : a < 1 / 2) :
    (∫ x : ℝ, Real.exp (a * x ^ 2) ∂gaussianReal 0 1) = (Real.sqrt (1 - 2 * a))⁻¹ := by
  rw [integral_gaussianReal_eq_integral_smul (by norm_num : (1 : ℝ≥0) ≠ 0)]
  simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero, smul_eq_mul]
  have hFun : (fun x : ℝ => (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(x ^ 2) / 2) * Real.exp (a * x ^ 2)) =
      (fun x : ℝ => (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(1 / 2 - a) * x ^ 2)) := by
    funext x
    rw [mul_assoc, ← Real.exp_add]
    congr 1
    congr 1
    ring
  rw [hFun, integral_const_mul, integral_gaussian]
  have hPos : 0 < 1 / 2 - a := by linarith
  have hPos' : 0 < 1 - 2 * a := by linarith
  apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
  simp only [mul_pow, inv_pow, Real.sq_sqrt (by positivity : 0 ≤ 2 * Real.pi),
    Real.sq_sqrt (div_pos Real.pi_pos hPos).le, Real.sq_sqrt hPos'.le]
  field_simp

theorem gaussian_quadratic_exponential_integrable {a : ℝ} (ha : a < 1 / 2) :
    Integrable (fun x : ℝ => Real.exp (a * x ^ 2)) (gaussianReal 0 1) := by
  by_contra h
  have hFormula := gaussian_quadratic_integral_formula ha
  rw [integral_undef h] at hFormula
  have hq : 0 < 1 - 2 * a := by linarith
  have hPos : 0 < (Real.sqrt (1 - 2 * a))⁻¹ := by positivity
  linarith

theorem inverse_sqrt_one_sub_two_le_exp {a : ℝ} (ha0 : 0 ≤ a) (ha : a ≤ 1 / 4) :
    (Real.sqrt (1 - 2 * a))⁻¹ ≤ Real.exp (4 * a) := by
  have hq : 0 < 1 - 2 * a := by linarith
  have hq1 : 1 - 2 * a ≤ 1 := by linarith
  have hRoot : 1 - 2 * a ≤ Real.sqrt (1 - 2 * a) :=
    (Real.le_sqrt hq.le hq.le).mpr (by nlinarith)
  have hInv : (Real.sqrt (1 - 2 * a))⁻¹ ≤ 1 / (1 - 2 * a) := by
    simpa only [one_div] using one_div_le_one_div_of_le hq hRoot
  have hFrac : 1 / (1 - 2 * a) ≤ 1 + 4 * a := by
    apply (div_le_iff₀ hq).mpr
    nlinarith [mul_nonneg ha0 (show 0 ≤ 1 - 4 * a by linarith)]
  exact (hInv.trans hFrac).trans (by simpa only [add_comm] using Real.add_one_le_exp (4 * a))

theorem gaussian_quadratic_exponential_bound {a : ℝ} (ha0 : 0 ≤ a) (ha : a ≤ 1 / 4) :
    Integrable (fun x : ℝ => Real.exp (a * x ^ 2)) (gaussianReal 0 1) ∧
      (∫ x : ℝ, Real.exp (a * x ^ 2) ∂gaussianReal 0 1) ≤ Real.exp (4 * a) := by
  have haHalf : a < 1 / 2 := by linarith
  exact ⟨gaussian_quadratic_exponential_integrable haHalf,
    (gaussian_quadratic_integral_formula haHalf).trans_le (inverse_sqrt_one_sub_two_le_exp ha0 ha)⟩

end PeriodicBands
