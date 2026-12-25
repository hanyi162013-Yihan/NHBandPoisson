module

public import PeriodicBands.GaussianQuadraticMoment
public import Mathlib.MeasureTheory.Integral.Pi

/-! # Tensorization of the auxiliary Gaussian quadratic moment -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped BigOperators
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem gaussian_diagonal_quadratic_bound {ι : Type*} [Fintype ι] (a : ι → ℝ)
    (ha0 : ∀ i, 0 ≤ a i) (ha : ∀ i, a i ≤ 1 / 4) :
    Integrable (fun x : ι → ℝ => Real.exp (∑ i, a i * x i ^ 2)) (Measure.pi (fun _ => gaussianReal 0 1)) ∧
      (∫ x : ι → ℝ, Real.exp (∑ i, a i * x i ^ 2) ∂Measure.pi (fun _ => gaussianReal 0 1)) ≤
        Real.exp (4 * ∑ i, a i) := by
  have hOne (i : ι) := gaussian_quadratic_exponential_bound (ha0 i) (ha i)
  have hInt : Integrable (fun x : ι → ℝ => ∏ i, Real.exp (a i * x i ^ 2))
      (Measure.pi (fun _ : ι => gaussianReal 0 1)) := Integrable.fintype_prod (fun i => (hOne i).1)
  refine ⟨by simpa only [Real.exp_sum] using hInt, ?_⟩
  simp only [Real.exp_sum]
  rw [integral_fintype_prod_eq_prod (fun i (x : ℝ) => Real.exp (a i * x ^ 2))]
  calc
    _ ≤ ∏ i, Real.exp (4 * a i) := by
      apply Finset.prod_le_prod₀
      · intro i _
        exact integral_nonneg (fun _ => (Real.exp_pos _).le)
      · intro i _
        exact (hOne i).2
    _ = _ := by rw [← Real.exp_sum, ← Finset.mul_sum]

end PeriodicBands
