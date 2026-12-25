module

public import PeriodicBands.ComplexGaussianFrameLaw
public import PeriodicBands.GaussianQuadraticMoment

/-! # Exact Gaussian norm-square exponential moments in actual real and complex dimensions -/

@[expose] public section
noncomputable section
open Matrix MeasureTheory ProbabilityTheory Module
open scoped BigOperators
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem standard_gaussian_norm_exponential_integral {a : ℝ} (ha : a < 1 / 2) :
    (∫ x : E, Real.exp (a * ‖x‖ ^ 2) ∂stdGaussian E) =
      ((Real.sqrt (1 - 2 * a))⁻¹) ^ finrank ℝ E := by
  let n := finrank ℝ E
  let b := stdOrthonormalBasis ℝ E
  let e : (Fin n → ℝ) ≃ᵐ E := (MeasurableEquiv.toLp 2 _).trans b.repr.symm.toMeasurableEquiv
  have hMP : MeasurePreserving e (Measure.pi (fun _ : Fin n => gaussianReal 0 1)) (stdGaussian E) := by
    have hPi : MeasurePreserving (WithLp.toLp 2 : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n))
        (Measure.pi (fun _ : Fin n => gaussianReal 0 1)) (stdGaussian (EuclideanSpace ℝ (Fin n))) :=
      ⟨by fun_prop, map_pi_eq_stdGaussian⟩
    exact (show MeasurePreserving b.repr.symm (stdGaussian (EuclideanSpace ℝ (Fin n))) (stdGaussian E) from
      ⟨b.repr.symm.continuous.measurable, stdGaussian_map b.repr.symm⟩).comp hPi
  have hNorm (x : Fin n → ℝ) : ‖e x‖ ^ 2 = ∑ i, x i ^ 2 := by
    change ‖b.repr.symm (WithLp.toLp 2 x)‖ ^ 2 = _
    rw [b.repr.symm.norm_map, EuclideanSpace.norm_sq_eq]
    simp only [WithLp.ofLp_toLp, Real.norm_eq_abs, sq_abs]
    rfl
  have hFactor (x : Fin n → ℝ) : Real.exp (a * ∑ i, x i ^ 2) = ∏ i, Real.exp (a * x i ^ 2) := by
    rw [Finset.mul_sum, Real.exp_sum]
  calc
    _ = ∫ x, Real.exp (a * ‖e x‖ ^ 2) ∂Measure.pi (fun _ : Fin n => gaussianReal 0 1) :=
      (hMP.integral_comp e.measurableEmbedding _).symm
    _ = ∫ x, ∏ i, Real.exp (a * x i ^ 2) ∂Measure.pi (fun _ : Fin n => gaussianReal 0 1) := by
      simp only [hNorm, hFactor]
    _ = _ := by
      rw [integral_fintype_prod_eq_prod (fun _ : Fin n => fun x : ℝ => Real.exp (a * x ^ 2))]
      simp only [gaussian_quadratic_integral_formula ha, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rfl

theorem standard_gaussian_norm_exponential_integrable {a : ℝ} (ha : a < 1 / 2) :
    Integrable (fun x : E => Real.exp (a * ‖x‖ ^ 2)) (stdGaussian E) := by
  by_contra h
  have hFormula := standard_gaussian_norm_exponential_integral (E := E) ha
  rw [integral_undef h] at hFormula
  have hPos : 0 < ((Real.sqrt (1 - 2 * a))⁻¹) ^ finrank ℝ E := by
    have : 0 < 1 - 2 * a := by linarith
    positivity
  linarith

theorem standard_complex_gaussian_norm_exponential_integral (d : ℕ) {a : ℝ} (ha : a < 1 / 2) :
    (∫ x, Real.exp (a * ‖x‖ ^ 2) ∂standardComplexGaussian d) = ((1 - 2 * a) ^ d)⁻¹ := by
  rw [standardComplexGaussian, standard_gaussian_norm_exponential_integral ha,
    finrank_real_of_complex, finrank_euclideanSpace, Fintype.card_fin, pow_mul,
    inv_pow, Real.sq_sqrt (by linarith : 0 ≤ 1 - 2 * a), inv_pow]

theorem standard_complex_gaussian_norm_exponential_integrable (d : ℕ) {a : ℝ} (ha : a < 1 / 2) :
    Integrable (fun x => Real.exp (a * ‖x‖ ^ 2)) (standardComplexGaussian d) :=
  standard_gaussian_norm_exponential_integrable ha

end PeriodicBands
