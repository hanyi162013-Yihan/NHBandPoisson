module

public import NHBandPoisson.AlignedMinorExpansion

/-! A positive form on a column subspace extends by zero to a
positive semidefinite matrix on all columns. -/

@[expose] public section

open scoped BigOperators Matrix ComplexOrder

namespace NHBandPoisson

theorem posSemidef_maskMoment_of_submatrix {I J : Type*} [Fintype I] [Fintype J]
    [DecidableEq I] (e : J ↪ I) (M : Matrix I I ℂ)
    (h : (M.submatrix e e).PosSemidef) :
    (maskMoment (Finset.univ.map e) M).PosSemidef := by
  classical
  let E : Matrix J I ℂ := fun j i ↦ if e j=i then 1 else 0
  let N : Matrix I J ℂ := Eᴴ*M.submatrix e e
  have hStar (i : I) (j : J) : Eᴴ i j=(if e j=i then 1 else 0) := by
    change star (E j i)=_
    by_cases h : e j=i <;> simp [E,h]
  have he (x : I) : x∈Finset.univ.map e ↔ x∈Set.range e := by
    simp [Finset.mem_map,Set.mem_range]
  have hL (j y : J) : N (e j) y=M (e j) (e y) := by
    unfold N
    simp only [Matrix.mul_apply,hStar,Matrix.submatrix_apply,e.injective.eq_iff,
      ite_mul,one_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  have hN (x : I) (y : J) (hx : x∉Set.range e) : N x y=0 := by
    simp only [N,Matrix.mul_apply,hStar,Matrix.submatrix_apply]
    apply Finset.sum_eq_zero
    intro j _
    simp [show e j≠x from fun h ↦ hx ⟨j,h⟩]
  have hM : maskMoment (Finset.univ.map e) M=N*E := by
    apply Matrix.ext
    intro x y
    change (if x∈Finset.univ.map e ∧ y∈Finset.univ.map e then M x y else 0)=
      ∑ j, N x j*E j y
    by_cases hx : x∈Set.range e
    · by_cases hy : y∈Set.range e
      · obtain ⟨j,rfl⟩ := hx
        obtain ⟨k,rfl⟩ := hy
        have hj : e j∈Finset.univ.map e := (he _).mpr ⟨j,rfl⟩
        have hk : e k∈Finset.univ.map e := (he _).mpr ⟨k,rfl⟩
        simp only [hj,hk,and_self,ite_true,E,e.injective.eq_iff,mul_ite,mul_one,mul_zero,
          Finset.sum_ite_eq',Finset.mem_univ,ite_true]
        exact (hL j k).symm
      · have hy' : y∉Finset.univ.map e := mt (he _).mp hy
        rw [ite_eq_right (fun h ↦ hy' h.2)]
        symm
        apply Finset.sum_eq_zero
        intro j _
        simp [E,show e j≠y from fun h ↦ hy ⟨j,h⟩]
    · have hx' : x∉Finset.univ.map e := mt (he _).mp hx
      simp only [hx',false_and,ite_false,hN x _ hx,zero_mul,Finset.sum_const_zero]
  rw [hM]
  exact h.conjTranspose_mul_mul_same E

end NHBandPoisson
