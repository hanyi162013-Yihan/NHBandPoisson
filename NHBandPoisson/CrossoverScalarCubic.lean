module

public import NHBandPoisson.CrossoverScalarFrameLimit

/-! The cubic term of the scalar action has a cyclic sum invariant
under a common shift. Wick ordering on a stationary reference
changes each pair term by a telescoping linear contribution. -/

@[expose] public noncomputable section

open scoped BigOperators

namespace NHBandPoisson

def crossoverScalarActionCubic (q p x : ℝ) : ℝ :=
  (1-q)*(x^3-p^3)/18+(2*q-1)*((x-p)/3)*((p^2+x^2)/6)+(1/3-q)*((x-p)/3)^3

theorem crossoverScalarActionCubic_expand (q p x : ℝ) :
    crossoverScalarActionCubic q p x=
      ((3*q+2)/162)*(x^3-p^3)+(1/54)*(p*x^2-x*p^2) := by
  unfold crossoverScalarActionCubic
  ring

theorem crossoverScalarActionCubic_add (q p x d : ℝ) :
    crossoverScalarActionCubic q (p+d) (x+d)-crossoverScalarActionCubic q p x=
      ((3*q+2)/54+1/54)*d*(x^2-p^2)+
        ((3*q+2)/54+1/54)*d^2*(x-p) := by
  rw [crossoverScalarActionCubic_expand,crossoverScalarActionCubic_expand]
  ring

theorem sum_crossoverScalarActionCubic_add {J : Type*} [Fintype J]
    (e : Equiv.Perm J) (q d : ℝ) (x : J → ℝ) :
    (∑ i, crossoverScalarActionCubic q (x (e i)+d) (x i+d))=
      ∑ i, crossoverScalarActionCubic q (x (e i)) (x i) := by
  apply sub_eq_zero.mp
  rw [← Finset.sum_sub_distrib]
  simp only [crossoverScalarActionCubic_add,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,
    Equiv.sum_comp e (fun i ↦ (x i)^2),Equiv.sum_comp e x,sub_self,mul_zero,add_zero]

def crossoverScalarActionWickCubic (q variance covariance p x : ℝ) : ℝ :=
  ((3*q+2)/162)*((x^3-3*variance*x)-(p^3-3*variance*p))+
    (1/54)*((p*x^2-variance*p-2*covariance*x)-(x*p^2-variance*x-2*covariance*p))

theorem crossoverScalarActionWickCubic_sub (q variance covariance p x : ℝ) :
    crossoverScalarActionWickCubic q variance covariance p x-crossoverScalarActionCubic q p x=
      (((variance-2*covariance)/54)-((3*q+2)/54)*variance)*(x-p) := by
  rw [crossoverScalarActionCubic_expand]
  unfold crossoverScalarActionWickCubic
  ring

theorem sum_crossoverScalarActionWickCubic {J : Type*} [Fintype J]
    (e : Equiv.Perm J) (q variance covariance d : ℝ) (x : J → ℝ) :
    (∑ i, crossoverScalarActionWickCubic q variance covariance (x (e i)+d) (x i+d))=
      ∑ i, crossoverScalarActionCubic q (x (e i)) (x i) := by
  rw [← sum_crossoverScalarActionCubic_add e q d x]
  apply sub_eq_zero.mp
  rw [← Finset.sum_sub_distrib]
  simp only [crossoverScalarActionWickCubic_sub,add_sub_add_right_eq_sub,← Finset.mul_sum,
    Finset.sum_sub_distrib,Equiv.sum_comp e x,sub_self,mul_zero]

end NHBandPoisson
