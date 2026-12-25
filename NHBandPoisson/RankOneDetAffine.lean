module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-! A determinant is affine in the coefficient of a rank-one perturbation,
over any commutative ring. -/

@[expose] public section

open scoped Matrix

namespace NHBandPoisson

variable {R I : Type*} [CommRing R] [Fintype I] [DecidableEq I]

theorem det_add_smul_vecMulVec_affine (A : Matrix I I R) (u v : I → R) (x : R) :
    (A+x • Matrix.vecMulVec u v).det=A.det+x*((A+Matrix.vecMulVec u v).det-A.det) := by
  let D : (I → R) [⋀^I]→ₗ[R] R := Matrix.detRowAlternating
  let F (s : Finset I) := D (s.piecewise (fun _ ↦ v) A)
  let L := ∑ s : Finset I, if s.card=1 then (∏ i∈s, u i)*F s else 0
  have hLin (t : R) : (A+t • Matrix.vecMulVec u v).det=A.det+t*L := by
    rw [add_comm A]
    change D ((fun i ↦ (t • Matrix.vecMulVec u v) i)+(fun i ↦ A i))=_
    rw [D.map_add_univ]
    change (∑ s : Finset I, D (s.piecewise (t • Matrix.vecMulVec u v) A))=_
    have hTerm (s : Finset I) :
        D (s.piecewise (t • Matrix.vecMulVec u v) A)=
          (if s=∅ then A.det else 0)+t*(if s.card=1 then (∏ i∈s, u i)*F s else 0) := by
      have hPoint :
          s.piecewise (t • Matrix.vecMulVec u v) A=
            fun i ↦ (if i∈s then t*u i else 1) • (s.piecewise (fun _ ↦ v) A i) := by
        funext i j
        by_cases hi : i∈s
        · simp [Finset.piecewise,hi,Matrix.vecMulVec_apply,smul_eq_mul,mul_assoc]
        · simp [Finset.piecewise,hi]
      rw [hPoint,D.map_smul_univ,Finset.prod_ite_mem,Finset.univ_inter,smul_eq_mul]
      change (∏ i∈s, t*u i)*F s=_
      by_cases h₀ : s=∅
      · subst s
        simp only [Finset.prod_empty,one_mul,ite_true,Finset.card_empty,zero_ne_one,
          ite_false,mul_zero,add_zero]
        change D ((∅ : Finset I).piecewise (fun _ ↦ v) (fun i ↦ A i))=D (fun i ↦ A i)
        congr 1
      · rw [ite_eq_right h₀,zero_add]
        by_cases h₁ : s.card=1
        · obtain ⟨i,rfl⟩ := Finset.card_eq_one.mp h₁
          simp [mul_assoc]
        · rw [ite_eq_right h₁,mul_zero]
          have hCard : 1<s.card := by
            have hs₀ : 0<s.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr h₀)
            omega
          obtain ⟨i,hi,j,hj,hij⟩ := Finset.one_lt_card.mp hCard
          have hF : F s=0 := D.map_eq_zero_of_eq _ (by simp [Finset.piecewise,hi,hj]) hij
          rw [hF,mul_zero]
    simp only [hTerm,Finset.sum_add_distrib,← Finset.mul_sum,
      Finset.sum_ite_eq',Finset.mem_univ,ite_true,L]
  have h1 := hLin 1
  rw [one_smul,one_mul] at h1
  rw [hLin x,h1,add_sub_cancel_left]

end NHBandPoisson
