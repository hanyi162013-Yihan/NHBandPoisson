module

public import NHBandPoisson.CrossoverGaussianWeightedRows
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! A centered Gaussian tangent field paired with fixed compact
increments has a conditional second moment bounded by the compact
energy, divided by the width. Signed summable lag weights preserve
this bound. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace NHBandPoisson

variable {I J : Type*} [Fintype I] [Fintype J]

private theorem sq_sum_weighted_abs_le (a b : I → ℝ) (ha : ∀ i, 0≤a i) :
    (∑ i, a i*b i)^2 ≤ (∑ i, a i)*(∑ i, a i*(b i)^2) := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun i ↦ Real.sqrt (a i)) (fun i ↦ Real.sqrt (a i)*b i)
  simpa only [← mul_assoc, ← pow_two, Real.sq_sqrt (ha _), mul_pow] using h

theorem sum_sq_crossoverWeightedPermutations_le (a : I → ℝ) (p : I → Equiv.Perm J) (y : J → ℝ) :
    (∑ j : J, (∑ i, a i*y (p i j))^2) ≤ (∑ i, |a i|)^2 * ∑ j : J,(y j)^2 := by
  let A := ∑ i, |a i|
  have h₀ : 0≤A := Finset.sum_nonneg fun i _ ↦ abs_nonneg _
  have hPt (j : J) : (∑ i, a i*y (p i j))^2 ≤ A*∑ i, |a i| *(y (p i j))^2 := by
    have hTriangle : |∑ i, a i*y (p i j)| ≤ ∑ i, |a i| * |y (p i j)| := by
      simpa only [abs_mul] using Finset.abs_sum_le_sum_abs (fun i ↦ a i*y (p i j)) Finset.univ
    rw [← sq_abs]
    refine (pow_le_pow_left₀ (abs_nonneg _) hTriangle 2).trans ?_
    simpa only [A,sq_abs] using sq_sum_weighted_abs_le (fun i ↦ |a i|) (fun i ↦ |y (p i j)|)
      (fun i ↦ abs_nonneg _)
  calc
    _ ≤ ∑ j : J, A*∑ i, |a i| *(y (p i j))^2 := Finset.sum_le_sum fun j _ ↦ hPt j
    _ = _ := by
      rw [← Finset.mul_sum, Finset.sum_comm]
      have h (i : I) : (∑ j : J, |a i| *(y (p i j))^2) = |a i| * ∑ j : J,(y j)^2 := by
        rw [← Finset.mul_sum]
        congr 1
        exact Equiv.sum_comp (p i) (fun j ↦ (y j)^2)
      simp only [h,← Finset.sum_mul]
      unfold A
      ring

def crossoverCenterMixedGaussianLag (a : I → ℝ) (p : I → Equiv.Perm J)
    (W : ℝ) (x y : J → ℝ) : ℝ :=
  (∑ j : J, (∑ i, a i*x (p i j))*y j)/Real.sqrt W

set_option maxHeartbeats 3300000 in
theorem integral_sq_crossoverCenterMixedGaussianLag_le (a : I → ℝ) (p : I → Equiv.Perm J)
    (W : ℝ) (hW : 0<W) (y : J → ℝ) :
    let γ := Measure.pi (fun _ : J ↦ gaussianReal 0 1)
    Integrable (fun x ↦ (crossoverCenterMixedGaussianLag a p W x y)^2) γ ∧
      (∫ x, (crossoverCenterMixedGaussianLag a p W x y)^2 ∂γ) ≤
        (∑ i, |a i|)^2*(∑ j : J,(y j)^2)/W := by
  intro γ
  let u (j : J) := ∑ i, a i*y ((p i).symm j)
  have he (x : J → ℝ) : crossoverCenterMixedGaussianLag a p W x y =
      (∑ j, u j*x j)/Real.sqrt W := by
    unfold crossoverCenterMixedGaussianLag
    congr 1
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    have h (i : I) : (∑ j, a i*x (p i j)*y j) =
        ∑ j, (a i*y ((p i).symm j))*x j := by
      rw [← Equiv.sum_comp ((p i).symm) (fun j ↦ a i*x (p i j)*y j)]
      apply Finset.sum_congr rfl
      intro j _
      rw [Equiv.apply_symm_apply]
      ring
    simp_rw [h]
    rw [Finset.sum_comm]
    simp only [u,Finset.sum_mul]
  obtain ⟨hI,hM⟩ := integrable_and_integral_sq_gaussianProduct_weighted_sum u
  simp only [he, div_pow, Real.sq_sqrt hW.le]
  refine ⟨hI.div_const _,?_⟩
  rw [integral_div, hM]
  exact div_le_div_of_nonneg_right (sum_sq_crossoverWeightedPermutations_le a (fun i ↦ (p i).symm) y) hW.le

end NHBandPoisson
