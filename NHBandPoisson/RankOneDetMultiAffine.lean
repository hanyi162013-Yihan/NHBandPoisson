module

public import NHBandPoisson.RankOneDetAffine
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

/-! Independent rank-one coefficients enter the determinant multiaffinely. -/

@[expose] public section

open scoped Matrix

namespace NHBandPoisson

variable {R I J : Type*} [CommRing R] [Fintype I] [DecidableEq I] [DecidableEq J]

theorem exists_det_rankOne_multiaffine (u v : J → I → R) (s : Finset J) :
    ∃ c : Finset J → Matrix I I R → R, ∀ A (x : J → R),
      (A+∑ j∈s, x j • Matrix.vecMulVec (u j) (v j)).det=
        ∑ k∈s.powerset, (∏ j∈k, x j)*c k A := by
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨fun _ A ↦ A.det,fun A x ↦ by simp⟩
  | insert j s hj ih =>
    obtain ⟨c,hc⟩ := ih
    let B := Matrix.vecMulVec (u j) (v j)
    let d (k : Finset J) (A : Matrix I I R) :=
      if j∈k then c (k.erase j) (A+B)-c (k.erase j) A else c k A
    refine ⟨d,fun A x ↦ ?_⟩
    let Q : Matrix I I R := ∑ k∈s, x k • Matrix.vecMulVec (u k) (v k)
    rw [Finset.sum_insert hj]
    change (A+(x j • B+Q)).det=_
    have hFirst : A+(x j • B+Q)=A+Q+x j • B := by abel
    have hSwap : A+Q+B=A+B+Q := add_right_comm _ _ _
    rw [hFirst,det_add_smul_vecMulVec_affine,hSwap,hc (A+B) x,hc A x,
      ← Finset.sum_sub_distrib,Finset.mul_sum,Finset.sum_powerset_insert hj]
    congr 1
    · apply Finset.sum_congr rfl
      intro k hk
      rw [show d k A=c k A by
        have hkj : j∉k := fun h ↦ hj (Finset.mem_powerset.mp hk h)
        simp [d,hkj]]
    · apply Finset.sum_congr rfl
      intro k hk
      have hkj : j∉k := fun h : j∈k ↦ hj (Finset.mem_powerset.mp hk h)
      rw [Finset.prod_insert hkj]
      simp only [d,Finset.mem_insert_self,ite_true,Finset.erase_insert hkj]
      ring

end NHBandPoisson
