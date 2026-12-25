module

public import NHBandPoisson.SchurFlagFrameAction

/-! The ordered cyclic summation by parts in the triangular
source estimate of Appendix G. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators ComplexOrder

namespace NHBandPoisson

theorem sum_cyclic_mul_differences {I A : Type*} [Fintype I] [Ring A]
    (e : Equiv.Perm I) (F G : I → A) :
    ∑ i,(F i-F (e i))*(G i-G (e i)) =
      ∑ i,(F i+F i-F (e.symm i)-F (e i))*G i := by
  have hDiagonal := Equiv.sum_comp e (fun i ↦ F i*G i)
  have hCross := Equiv.sum_comp e (fun i ↦ F (e.symm i)*G i)
  simp only [Equiv.symm_apply_apply] at hCross
  simp_rw [sub_mul,mul_sub,add_mul,Finset.sum_sub_distrib,Finset.sum_add_distrib]
  rw [hDiagonal,hCross]
  abel

/-- The identity uses the displayed order of the two matrix factors
and holds for arbitrary real taper weights. -/
theorem crossover_tapered_threePoint_summationByParts
    {I J : Type*} [Fintype I] [Fintype J] [DecidableEq J]
    (e : Equiv.Perm I) (F : I → Matrix J J ℂ) (w : I → ℝ)
    (h : ∀ i, (frameMassThreePointAverage e F i).PosDef) :
    let S := frameMassThreePointAverage e F
    (3:ℂ) • (∑ i,(w i:ℂ) • (F i*(S i)⁻¹-1)) =
      ∑ i,(F i-F (e i))*((w i:ℂ) • (S i)⁻¹-(w (e i):ℂ) • (S (e i))⁻¹) := by
  intro S
  rw [sum_cyclic_mul_differences,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have hS : F i+F i-F (e.symm i)-F (e i)=(3:ℂ) • (F i-S i) := by
    ext a b
    simp only [S,frameMassThreePointAverage,Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul]
    ring
  have hInv : S i*(S i)⁻¹=1 :=
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp (h i).isUnit)
  rw [hS,Matrix.mul_smul,Matrix.smul_mul,sub_mul,hInv,smul_comm (w i:ℂ) (3:ℂ)]

theorem crossover_tapered_sub_smul_eq {A : Type*} [AddCommGroup A] [Module ℝ A]
    (w v : ℝ) (F G : A) :
    w • F-v • G =
      (min w v) • (F-G)+(w-v) • (if w≤v then G else F) := by
  by_cases h : w≤v
  · rw [ite_eq_left h,min_eq_left h,smul_sub,sub_smul]
    abel
  · rw [ite_eq_right h,min_eq_right (le_of_not_ge h),smul_sub,sub_smul]
    abel

end NHBandPoisson
