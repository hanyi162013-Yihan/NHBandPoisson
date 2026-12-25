module

public import NHBandPoisson.CrossoverFilteredWickContraction
public import NHBandPoisson.CrossoverWickBlockLinear

/-! Covariance of two Gaussian linear scores is the dot product of
their coefficient vectors. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory

namespace NHBandPoisson

variable {I : Type*} [Fintype I] [DecidableEq I]
local notation "μ" => Measure.pi (fun _ : I ↦ gaussianReal 0 1)

theorem integrable_and_integral_crossoverGaussianCoordinate_mul (i j : I) :
    Integrable (fun x : I → ℝ ↦ x i * x j) μ ∧
    (∫ x : I → ℝ, x i * x j ∂μ) = if i = j then 1 else 0 := by
  have h (x : I → ℝ) : crossoverInnovationMonomial ![i,j] x = x i * x j := by
    rw [crossoverInnovationMonomial_eq_prod, Fin.prod_univ_two]
    rfl
  exact ⟨by rw [← funext h]; exact integrable_crossoverInnovationMonomial ![i,j],
    (by simpa only [h, crossoverInnovationMonomialMean_pair] using integral_crossoverInnovationMonomial ![i,j])⟩

theorem covariance_crossoverGaussianLinearScore (v w : I → ℝ) :
    covariance (crossoverGaussianLinearScore v) (crossoverGaussianLinearScore w) μ = ∑ i, v i * w i := by
  rw [covariance_eq_sub (memLp_crossoverGaussianLinearScore_two v) (memLp_crossoverGaussianLinearScore_two w),
    integral_crossoverGaussianLinearScore, zero_mul, sub_zero]
  have hE (x : I → ℝ) : crossoverGaussianLinearScore v x * crossoverGaussianLinearScore w x =
      ∑ i, ∑ j, v i * w j * (x i * x j) := by
    unfold crossoverGaussianLinearScore
    rw [Finset.sum_mul]
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ mul_mul_mul_comm _ _ _ _
  change (∫ x, crossoverGaussianLinearScore v x * crossoverGaussianLinearScore w x ∂μ) = _
  simp_rw [hE]
  have h (i j : I) : Integrable (fun x : I → ℝ ↦ v i*w j*(x i*x j)) μ :=
    (integrable_and_integral_crossoverGaussianCoordinate_mul i j).1.const_mul _
  rw [integral_finsetSum _ (fun i _ ↦ integrable_finsetSum _ (fun j _ ↦ h i j))]
  simp_rw [integral_finsetSum _ (fun j _ ↦ h _ j), integral_const_mul,
    (integrable_and_integral_crossoverGaussianCoordinate_mul _ _).2]
  simp only [mul_ite, mul_zero, mul_one, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

theorem variance_crossoverGaussianLinearScore (v : I → ℝ) :
    variance (crossoverGaussianLinearScore v) μ = ∑ i, (v i)^2 := by
  rw [← covariance_self (measurable_crossoverGaussianLinearScore v).aemeasurable, covariance_crossoverGaussianLinearScore]
  simp only [pow_two]

end NHBandPoisson
