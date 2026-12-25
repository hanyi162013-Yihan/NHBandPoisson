module

public import PeriodicBands.GaussianDiagonalMoment

/-! # The auxiliary Gaussian linear integral for the quadratic trick -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped BigOperators
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem gaussian_linear_product_integral {ι : Type*} [Fintype ι] (v : ι → ℝ) (t : ℝ) :
    Integrable (fun g : ι → ℝ => Real.exp (t * ∑ i, v i * g i)) (Measure.pi (fun _ => gaussianReal 0 1)) ∧
      (∫ g : ι → ℝ, Real.exp (t * ∑ i, v i * g i) ∂Measure.pi (fun _ => gaussianReal 0 1)) =
        Real.exp ((t ^ 2 / 2) * ∑ i, v i ^ 2) := by
  have hFactor (g : ι → ℝ) : Real.exp (t * ∑ i, v i * g i) = ∏ i, Real.exp ((t * v i) * g i) := by
    rw [Finset.mul_sum, Real.exp_sum]
    apply Finset.prod_congr rfl
    intro i _
    congr 1
    ring
  have hInt : Integrable (fun g : ι → ℝ => ∏ i, Real.exp ((t * v i) * g i))
      (Measure.pi (fun _ : ι => gaussianReal 0 1)) :=
    Integrable.fintype_prod (fun i => integrable_exp_mul_gaussianReal (t * v i))
  refine ⟨by simpa only [hFactor] using hInt, ?_⟩
  simp only [hFactor]
  rw [integral_fintype_prod_eq_prod (fun i (x : ℝ) => Real.exp ((t * v i) * x))]
  have hOne (s : ℝ) : (∫ x : ℝ, Real.exp (s * x) ∂gaussianReal 0 1) = Real.exp (s ^ 2 / 2) := by
    simpa only [mgf, zero_mul, zero_add, NNReal.coe_one, one_mul] using
      congrFun (mgf_fun_id_gaussianReal (μ := 0) (v := 1)) s
  simp only [hOne]
  rw [← Real.exp_sum]
  congr 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem gaussian_quadratic_auxiliary_identity {ι : Type*} [Fintype ι] (v : ι → ℝ)
    {a : ℝ} (ha : 0 ≤ a) :
    Real.exp (a * ∑ i, v i ^ 2) =
      ∫ g : ι → ℝ, Real.exp (Real.sqrt (2 * a) * ∑ i, v i * g i)
        ∂Measure.pi (fun _ => gaussianReal 0 1) := by
  rw [(gaussian_linear_product_integral v (Real.sqrt (2 * a))).2]
  rw [Real.sq_sqrt (by positivity : 0 ≤ 2 * a)]
  congr 1
  ring

end PeriodicBands
