module

public import NHBandPoisson.CrossoverGaussianWeightedRows

/-! The square of a bilinear form in two independent standard
Gaussian vectors has expectation equal to the sum of squared coefficients. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory

namespace NHBandPoisson

theorem integrable_and_integral_sq_gaussianProduct_bilinear {I J : Type*}
    [Fintype I] [Fintype J] (A : I→J→ℝ) :
    let μ := Measure.pi (fun _ : I ↦ gaussianReal 0 1)
    let ν := Measure.pi (fun _ : J ↦ gaussianReal 0 1)
    let F (x : (I→ℝ)×(J→ℝ)) := (∑ j,(∑ i,A i j*x.1 i)*x.2 j)^2
    Integrable F (μ.prod ν) ∧ (∫ x,F x ∂μ.prod ν)=∑ j,∑ i,(A i j)^2 := by
  intro μ ν F
  let G (j : J) (x : I→ℝ) := (∑ i,A i j*x i)^2
  have hC : Continuous F := by unfold F; fun_prop
  have hIn (x : I→ℝ) :
      Integrable (fun y ↦ F (x,y)) ν ∧ (∫ y,F (x,y) ∂ν)=∑ j,G j x :=
    integrable_and_integral_sq_gaussianProduct_weighted_sum (fun j ↦ ∑ i,A i j*x i)
  have hOut (j : J) : Integrable (G j) μ ∧ (∫ x,G j x ∂μ)=∑ i,(A i j)^2 :=
    integrable_and_integral_sq_gaussianProduct_weighted_sum (fun i ↦ A i j)
  have hSum : Integrable (fun x ↦ ∑ j,G j x) μ :=
    integrable_finsetSum _ fun j _ ↦ (hOut j).1
  have hNorm (x : I→ℝ) : (∫ y,‖F (x,y)‖ ∂ν)=∑ j,G j x := by
    have h (y : J→ℝ) : ‖F (x,y)‖=F (x,y) := Real.norm_of_nonneg (sq_nonneg _)
    simp_rw [h]
    exact (hIn x).2
  have hI : Integrable F (μ.prod ν) := (integrable_prod_iff hC.aestronglyMeasurable).mpr
    ⟨ae_of_all _ (fun x ↦ (hIn x).1),hSum.congr (ae_of_all _ fun x ↦ (hNorm x).symm)⟩
  refine ⟨hI,?_⟩
  rw [integral_prod F hI]
  simp_rw [(hIn _).2]
  rw [integral_finsetSum _ fun j _ ↦ (hOut j).1]
  simp only [(hOut _).2]
end NHBandPoisson
