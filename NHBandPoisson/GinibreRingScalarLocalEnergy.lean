module

public import NHBandPoisson.GinibreRingScalarLocalRadii

/-! Squaring and summing the local determinant radii keeps the coefficient
independent of the number of sites. -/

@[expose] public noncomputable section

open Matrix
open scoped Matrix.Norms.L2Operator BigOperators

namespace NHBandPoisson

variable {k l : ℕ}
local notation "J" => Fin (l+1)
local notation "M" => Matrix (Fin k) (Fin k) ℂ

private theorem ginibre_sq_add_three_le (a b c : ℝ) :
    (a+b+c)^2≤3*(a^2+b^2+c^2) := by
  nlinarith only [sq_nonneg (a-b),sq_nonneg (a-c),sq_nonneg (b-c)]

theorem sum_sq_ginibreRingScalarLocalRadius_le (g h S Ξ : J → M) (ρ : ℝ) :
    (∑ i, (ginibreRingScalarLocalRadius g h S Ξ ρ i)^2)≤
      6*(2*(∑ i, (ginibreRingScalarFrameSize g h i)^2)+(∑ i, ‖S i-1‖^2)+
        (ginibreRingScalarAngularConstant k)^2*
          (2*(∑ i, (ginibreMatrixOperatorNorm (Ξ i))^2)+(l+1:ℝ)*ρ^2)) := by
  let e := finRotate (l+1)
  let f := ginibreRingScalarFrameSize g h
  let t (i : J) := ginibreMatrixOperatorNorm (Ξ i)
  let D := ginibreRingScalarAngularConstant k
  let a (i : J) := f i+f (e i)+‖S i-1‖
  let b (i : J) := t i+t (e.symm i)+ρ
  have hPoint (i : J) : (ginibreRingScalarLocalRadius g h S Ξ ρ i)^2≤
      6*(f i^2+f (e i)^2+‖S i-1‖^2+D^2*(t i^2+t (e.symm i)^2+ρ^2)) := by
    change (a i+D*b i)^2≤_
    have h₀ : (a i+D*b i)^2≤2*((a i)^2+(D*b i)^2) := by nlinarith only [sq_nonneg (a i-D*b i)]
    rw [mul_pow] at h₀
    refine h₀.trans ?_
    have ha := ginibre_sq_add_three_le (f i) (f (e i)) ‖S i-1‖
    have hb := mul_le_mul_of_nonneg_left (ginibre_sq_add_three_le (t i) (t (e.symm i)) ρ) (sq_nonneg D)
    change (a i)^2≤_ at ha
    change D^2*(b i)^2≤_ at hb
    nlinarith only [ha,hb]
  have hF : (∑ i, (f (e i))^2)=(∑ i, (f i)^2) := Equiv.sum_comp e (fun i ↦ (f i)^2)
  have hT : (∑ i, (t (e.symm i))^2)=(∑ i, (t i)^2) := Equiv.sum_comp e.symm (fun i ↦ (t i)^2)
  refine (Finset.sum_le_sum fun i _ ↦ hPoint i).trans_eq ?_
  simp only [← Finset.mul_sum,Finset.sum_add_distrib,hF,hT,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
  change 6*((∑ i, f i^2)+(∑ i, f i^2)+(∑ i, ‖S i-1‖^2)+D^2*((∑ i, t i^2)+(∑ i, t i^2)+(l+1:ℝ)*ρ^2))=_
  unfold f t D
  ring

end NHBandPoisson
