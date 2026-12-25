module

public import NHBandPoisson.OpenPathAmplitude

/-! The two balanced amplitude constraints reduce to one coefficient
on each edge of an ordinary path. -/

@[expose] public section

open scoped Matrix

namespace NHBandPoisson

variable {n : ℕ}

def pathEdgeDifferenceVector (e : Fin n) (i : Fin (n+1)) : ℂ :=
  if i=e.castSucc then 1 else if i=e.succ then -1 else 0

theorem sum_pathEdgeDifferenceVector (e : Fin n) : (∑ i, pathEdgeDifferenceVector e i)=0 := by
  have hne : e.succ≠e.castSucc := by
    intro h
    have hv := congrArg Fin.val h
    simp only [Fin.val_succ,Fin.val_castSucc] at hv
    omega
  have h (i : Fin (n+1)) : pathEdgeDifferenceVector e i=
      (if i=e.castSucc then 1 else 0)-(if i=e.succ then 1 else 0) := by
    by_cases h₁ : i=e.castSucc
    · subst i
      simp [pathEdgeDifferenceVector,hne.symm]
    · by_cases h₂ : i=e.succ <;> simp [pathEdgeDifferenceVector,h₁,h₂,hne]
  simp_rw [h,Finset.sum_sub_distrib,Finset.sum_ite_eq',Finset.mem_univ,ite_true,sub_self]

def pathEdgeBalanceMatrix (e : Fin n) : Matrix (Fin (n+1)) (Fin (n+1)) ℂ :=
  Matrix.vecMulVec (pathEdgeDifferenceVector e) (pathEdgeDifferenceVector e)

theorem pathEdgeBalanceMatrix_supported (e : Fin n) (i j : Fin (n+1))
    (h : ¬OpenAdjacent i j) : pathEdgeBalanceMatrix e i j=0 := by
  by_cases hi₀ : i=e.castSucc <;> by_cases hi₁ : i=e.succ <;>
    by_cases hj₀ : j=e.castSucc <;> by_cases hj₁ : j=e.succ <;>
      simp only [pathEdgeBalanceMatrix,Matrix.vecMulVec_apply,pathEdgeDifferenceVector,
        hi₀,hi₁,hj₀,hj₁,ite_true,ite_false,mul_zero,zero_mul]
  all_goals
    exfalso
    apply h
    unfold OpenAdjacent
    simp_all

theorem pathEdgeBalanceMatrix_forward (e f : Fin n) :
    pathEdgeBalanceMatrix e f.castSucc f.succ=if e=f then -1 else 0 := by
  by_cases h : e=f
  · subst e
    have hne : f.succ≠f.castSucc := by
      intro he
      have hv := congrArg Fin.val he
      simp only [Fin.val_succ,Fin.val_castSucc] at hv
      omega
    simp [pathEdgeBalanceMatrix,Matrix.vecMulVec_apply,pathEdgeDifferenceVector,hne]
  · rw [ite_eq_right h,pathEdgeBalanceMatrix,Matrix.vecMulVec_apply]
    have h₀ : f.castSucc≠e.castSucc := fun he ↦ h (Fin.castSucc_injective _ he).symm
    have h₁ : f.succ≠e.succ := fun he ↦ h (Fin.succ_injective _ he).symm
    by_cases h₂ : f.castSucc=e.succ
    · have h₃ : f.succ≠e.castSucc := by
        intro he
        have hV := congrArg Fin.val he
        have hV' := congrArg Fin.val h₂
        simp only [Fin.val_succ,Fin.val_castSucc] at hV hV'
        omega
      simp [pathEdgeDifferenceVector,h₀,h₁,h₂,h₃]
    · simp [pathEdgeDifferenceVector,h₀,h₂]

theorem pathEdgeBalanceMatrix_symmetric (e : Fin n) (i j : Fin (n+1)) :
    pathEdgeBalanceMatrix e i j=pathEdgeBalanceMatrix e j i := by
  unfold pathEdgeBalanceMatrix
  rw [Matrix.vecMulVec_apply,Matrix.vecMulVec_apply,mul_comm]

theorem sum_pathEdgeBalanceMatrix_row (e : Fin n) (i : Fin (n+1)) :
    (∑ j, pathEdgeBalanceMatrix e i j)=0 := by
  simp only [pathEdgeBalanceMatrix,Matrix.vecMulVec_apply,← Finset.mul_sum,sum_pathEdgeDifferenceVector,mul_zero]

theorem openBalancedAmplitude_oppositeEntries (B : Matrix (Fin (n+1)) (Fin (n+1)) ℂ)
    (hSupport : ∀ i j, ¬OpenAdjacent i j → B i j=0)
    (hRow : ∀ i, (∑ j, B i j)=0) (hCol : ∀ j, (∑ i, B i j)=0) (f : Fin n) :
    B f.succ f.castSucc=B f.castSucc f.succ := by
  have hSum : (∑ i, ∑ j, if j.val≤f.val then B i j else 0)=0 := by
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro j _
    by_cases hj : j.val≤f.val
    · simpa only [ite_eq_left hj] using hCol j
    · simp [hj]
  simp_rw [sum_openPathPrefix_eq_incident _ _ (hSupport _) (hRow _) f] at hSum
  have hNe : f.succ≠f.castSucc := by
    intro he
    have hv := congrArg Fin.val he
    simp only [Fin.val_succ,Fin.val_castSucc] at hv
    omega
  have hTerms (i : Fin (n+1)) :
      (if i=f.succ then B i f.castSucc else if i=f.castSucc then -B i f.succ else 0)=
        (if i=f.succ then B f.succ f.castSucc else 0)+
          (if i=f.castSucc then -B f.castSucc f.succ else 0) := by
    by_cases hi : i=f.succ
    · subst i
      simp [hNe]
    · by_cases hi' : i=f.castSucc
      · subst i
        simp [hi]
      · simp [hi,hi']
  simp only [hTerms,Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,ite_true] at hSum
  linear_combination hSum

theorem openBalancedAmplitude_eq_sum_edges (B : Matrix (Fin (n+1)) (Fin (n+1)) ℂ)
    (hSupport : ∀ i j, ¬OpenAdjacent i j → B i j=0)
    (hRow : ∀ i, (∑ j, B i j)=0) (hCol : ∀ j, (∑ i, B i j)=0) :
    B=∑ e : Fin n, (-B e.castSucc e.succ) • pathEdgeBalanceMatrix e := by
  let C := ∑ e : Fin n, (-B e.castSucc e.succ) • pathEdgeBalanceMatrix e
  have hC (i j : Fin (n+1)) : C i j=∑ e, (-B e.castSucc e.succ)*pathEdgeBalanceMatrix e i j := by
    simp [C,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
  have hf (f : Fin n) : B f.castSucc f.succ=C f.castSucc f.succ := by
    rw [hC]
    simp [pathEdgeBalanceMatrix_forward,Finset.sum_ite_eq]
  have hb (f : Fin n) : B f.succ f.castSucc=C f.succ f.castSucc := by
    rw [openBalancedAmplitude_oppositeEntries B hSupport hRow hCol, hf,hC,hC]
    exact Finset.sum_congr rfl (fun _ _ ↦ congrArg (_*·) (pathEdgeBalanceMatrix_symmetric _ _ _))
  have hOff (i j : Fin (n+1)) (hij : i≠j) : B i j=C i j := by
    by_cases h : OpenAdjacent i j
    · rcases h with he | he | he
      · exact (hij he).elim
      · let f : Fin n := ⟨i.val,by have := j.isLt; omega⟩
        have hi : i=f.castSucc := Fin.ext rfl
        have hj : j=f.succ := Fin.ext he.symm
        exact hi.symm ▸ hj.symm ▸ hf f
      · let f : Fin n := ⟨j.val,by have := i.isLt; omega⟩
        have hj : j=f.castSucc := Fin.ext rfl
        have hi : i=f.succ := Fin.ext he.symm
        exact hi.symm ▸ hj.symm ▸ hb f
    · rw [hSupport _ _ h,hC]
      simp [pathEdgeBalanceMatrix_supported _ _ _ h]
  have hCRow (i : Fin (n+1)) : (∑ j, C i j)=0 := by
    simp only [hC]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum,sum_pathEdgeBalanceMatrix_row,mul_zero,Finset.sum_const_zero]
  ext i j
  by_cases h : i=j
  · subst j
    have hSum : (∑ k : Fin (n+1), (B i k-C i k))=0 := by rw [Finset.sum_sub_distrib,hRow,hCRow,sub_self]
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)
      (fun j _ hj ↦ sub_eq_zero.mpr (hOff i j hj.symm))] at hSum
    exact sub_eq_zero.mp hSum
  · exact hOff i j h

end NHBandPoisson
