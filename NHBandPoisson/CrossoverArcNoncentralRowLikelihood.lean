module

public import NHBandPoisson.CircularGaussianProjectedShift

/-! A deterministic translation of a constrained Gaussian row
splits into a new constraint density and a tangential likelihood. -/

@[expose] public noncomputable section

open Matrix
open scoped ENNReal NNReal

namespace NHBandPoisson

theorem prod_circularGaussianShiftLikelihood_add
    {J : Type*} [Fintype J] (σ : ℝ≥0) (x y z : J→ℂ) :
    (∏ j,circularGaussianShiftLikelihood σ (y j) (x j))*
      (∏ j,circularGaussianShiftLikelihood σ (z j) ((x+y) j))=
      ∏ j,circularGaussianShiftLikelihood σ ((y+z) j) (x j) := by
  rw [prod_circularGaussianShiftLikelihood_eq_energy,prod_circularGaussianShiftLikelihood_eq_energy,
    prod_circularGaussianShiftLikelihood_eq_energy,
    ← ENNReal.ofReal_mul (Real.exp_nonneg _),← Real.exp_add,add_assoc x y z]
  congr 2
  ring

theorem gaussianConstraintRowDensity_mul_noncentralProjectedShift
    {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] (σ : ℝ≥0)
    (C : Matrix I J ℂ) (hC : (C*Cᴴ).det≠0) (c : I→ℂ) (y x : J→ℂ) (hx : C *ᵥ x=0) :
    let L := gaussianConstraintLift C c
    let P := y-gaussianConstraintLift C (C *ᵥ y)
    gaussianConstraintRowDensity σ C c *
      (∏ j,circularGaussianShiftLikelihood σ (y j) ((x+L) j))=
      gaussianConstraintRowDensity σ C (c+C *ᵥ y)*
        (∏ j,circularGaussianShiftLikelihood σ (P j) (x j)) := by
  intro L P
  have hL : C *ᵥ L=c := gaussianConstraintLift_right_inverse C hC c
  have hFirst := gaussianConstraintRowDensity_mul_projectedShift σ C hC L x hx
  dsimp only at hFirst
  rw [hL,show gaussianConstraintLift C c=L from rfl,sub_self] at hFirst
  simp only [Pi.zero_apply,circularGaussianShiftLikelihood,add_zero,sub_self,zero_div,Real.exp_zero,
    ENNReal.ofReal_one,Finset.prod_const_one,mul_one] at hFirst
  change gaussianConstraintRowDensity σ C c=gaussianConstraintRowDensity σ C 0*
    (∏ j,circularGaussianShiftLikelihood σ (L j) (x j)) at hFirst
  have hSecond := gaussianConstraintRowDensity_mul_projectedShift σ C hC (L+y) x hx
  dsimp only at hSecond
  rw [Matrix.mulVec_add,hL] at hSecond
  have hP : L+y-gaussianConstraintLift C (c+C *ᵥ y)=P := by
    unfold L P gaussianConstraintLift
    simp only [Matrix.mulVec_add]
    abel
  rw [hP] at hSecond
  rw [hFirst,mul_assoc,prod_circularGaussianShiftLikelihood_add]
  exact hSecond.symm

end NHBandPoisson
