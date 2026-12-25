module

public import NHBandPoisson.RankOneDetAffine
public import Mathlib.LinearAlgebra.Matrix.Adjugate

/-! The coefficient of a rank-one determinant perturbation is the
contraction with the adjugate. -/

@[expose] public section

open scoped Matrix BigOperators

namespace NHBandPoisson

variable {R I : Type*} [CommRing R] [Fintype I] [DecidableEq I]

theorem det_add_vecMulVec_eq_adjugate (A : Matrix I I R) (u v : I → R) :
    (A+Matrix.vecMulVec u v).det=A.det+v ⬝ᵥ (A.adjugate*ᵥu) := by
  let D : (I → R) [⋀^I]→ₗ[R] R := Matrix.detRowAlternating
  let F (s : Finset I) := D (s.piecewise (fun _ ↦ v) A)
  rw [add_comm A]
  change D ((fun i ↦ (Matrix.vecMulVec u v) i)+(fun i ↦ A i))=_
  rw [D.map_add_univ]
  change (∑ s : Finset I, D (s.piecewise (Matrix.vecMulVec u v) A))=_
  have hTerm (s : Finset I) :
      D (s.piecewise (Matrix.vecMulVec u v) A)=
        (if s=∅ then A.det else 0)+(if s.card=1 then (∏ i∈s,u i)*F s else 0) := by
    have hPoint : s.piecewise (Matrix.vecMulVec u v) A=
        fun i ↦ (if i∈s then u i else 1) • (s.piecewise (fun _ ↦ v) A i) := by
      funext i j
      by_cases hi : i∈s <;> simp [Finset.piecewise,hi,Matrix.vecMulVec_apply,smul_eq_mul]
    rw [hPoint,D.map_smul_univ,Finset.prod_ite_mem,Finset.univ_inter,smul_eq_mul]
    change (∏ i∈s,u i)*F s=_
    by_cases hn : s=∅
    · subst s
      simp only [Finset.prod_empty,one_mul,ite_true,Finset.card_empty,zero_ne_one,ite_false,add_zero]
      change D ((∅ : Finset I).piecewise (fun _ ↦ v) A)=D A
      congr 1
    · rw [ite_eq_right hn,zero_add]
      by_cases h : s.card=1
      · rw [ite_eq_left h]
      · rw [ite_eq_right h]
        have hC : 1<s.card := by
          have hZ : 0<s.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hn)
          omega
        obtain ⟨i,hi,j,hj,hij⟩ := Finset.one_lt_card.mp hC
        have hF : F s=0 := D.map_eq_zero_of_eq _ (by simp [Finset.piecewise,hi,hj]) hij
        rw [hF,mul_zero]
  simp only [hTerm,Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  apply congrArg (A.det+·)
  have hSingle (i : I) : F {i}=(A.updateRow i v).det := by
    change D (({i} : Finset I).piecewise (fun _ ↦ v) A)=D (A.updateRow i v)
    congr 1
    funext j k
    by_cases h : j=i <;> simp [Finset.piecewise,Matrix.updateRow_apply,h]
  have hSum : (∑ s : Finset I, if s.card=1 then (∏ i∈s,u i)*F s else 0)=
      ∑ i,u i*(A.updateRow i v).det := by
    rw [← Finset.sum_filter]
    symm
    refine Finset.sum_bij (fun i _ ↦ ({i}:Finset I)) ?_ ?_ ?_ ?_
    · intro i _
      simp
    · intro i _ j _ h
      exact Finset.singleton_inj.mp h
    · intro s hs
      obtain ⟨i,rfl⟩ := Finset.card_eq_one.mp (Finset.mem_filter.mp hs).2
      exact ⟨i,Finset.mem_univ _,rfl⟩
    · intro i _
      rw [Finset.prod_singleton,hSingle]
  rw [hSum]
  have hRow (i : I) : (A.updateRow i v).det=(v ᵥ* A.adjugate) i := by
    rw [← Matrix.det_transpose,← Matrix.updateCol_transpose,← Matrix.cramer_apply,
      Matrix.cramer_eq_adjugate_mulVec,← Matrix.adjugate_transpose,Matrix.mulVec_transpose]
  simp_rw [hRow,mul_comm (a := u _)]
  change (v ᵥ* A.adjugate) ⬝ᵥ u=v ⬝ᵥ (A.adjugate*ᵥu)
  exact (Matrix.dotProduct_mulVec _ _ _).symm

end NHBandPoisson
