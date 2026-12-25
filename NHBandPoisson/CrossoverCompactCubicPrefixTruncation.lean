module

public import NHBandPoisson.GinibreCyclicAngularWindow

/-! The truncated cubic agrees on the interior of a prefix of the
ring. Any discrepancy is supported at sites cut off by the prefix
or within one filter range of its initial boundary. -/

@[expose] public noncomputable section

open scoped BigOperators Matrix.Norms.Operator

namespace NHBandPoisson

variable {L m k : ℕ} [NeZero L] [NeZero m]
local notation "M" => Matrix (Fin k) (Fin k) ℂ

theorem ginibreCyclicAngularCubic_castLE_eq_of_lag_le (hm : m≤L)
    (a : ℝ) (N : ℕ) (z : Fin L→M) (i : Fin m) (hi : N≤ i.val) :
    ginibreCyclicAngularCubic a N z (Fin.castLE hm i)=
      ginibreCyclicAngularCubic a N (z ∘ Fin.castLE hm) i := by
  have h₁ (j : Fin m) : ginibreCyclicWindowIndex hm 0 j=Fin.castLE hm j := by
    simp only [ginibreCyclicWindowIndex,finCycle_apply,add_zero]
  have h₂ (j : Fin m) : ginibreCyclicWindowIndex (le_rfl : m≤m) 0 j=j := by
    simp only [ginibreCyclicWindowIndex,finCycle_apply,add_zero,Fin.castLE_refl]
  have hL := ginibreCyclicAngularCubic_eq_causalWindow hm 0 a N z i hi
  have hM := ginibreCyclicAngularCubic_eq_causalWindow le_rfl 0 a N (z ∘ Fin.castLE hm) i hi
  have hF : ginibreCyclicWindowIndex hm 0=Fin.castLE hm := funext h₁
  have hI : ginibreCyclicWindowIndex (le_rfl : m≤m) 0=id := funext h₂
  rw [hF] at hL
  rw [hI,Function.comp_id] at hM
  exact hL.trans hM.symm

set_option maxHeartbeats 10000000 in
theorem sum_ginibreCyclicAngularCubic_sub_prefix_eq (hm : m≤L)
    (a : ℝ) (N : ℕ) (z : Fin L→M) :
    let F (i : Fin L) := ginibreCyclicAngularCubic a N z i
    let P (i : Fin m) := ginibreCyclicAngularCubic a N (z ∘ Fin.castLE hm) i
    (∑ i,F i)-(∑ i,P i)=
      (∑ i∈Finset.univ.filter (fun i : Fin L ↦ ¬(N≤ i.val ∧ i.val<m)),F i)-
      (∑ i∈Finset.univ.filter (fun i : Fin m ↦ i.val<N),P i) := by
  intro F P
  let E : Fin m ↪ Fin L := ⟨Fin.castLE hm,Fin.castLE_injective hm⟩
  let A : Finset (Fin m) := Finset.univ.filter (fun i ↦ N≤ i.val)
  let B : Finset (Fin L) := Finset.univ.filter (fun i ↦ N≤ i.val ∧ i.val<m)
  have hAB : A.map E=B := by
    ext j
    simp only [A,B,Finset.mem_map,Finset.mem_filter,Finset.mem_univ,true_and]
    constructor
    · rintro ⟨i,h,he⟩
      subst j
      exact ⟨h,i.isLt⟩
    · rintro ⟨hN,hm'⟩
      exact ⟨⟨j.val,hm'⟩,hN,Fin.ext rfl⟩
  have hMid : (∑ i∈B,F i)=∑ i∈A,P i := by
    rw [← hAB,Finset.sum_map]
    apply Finset.sum_congr rfl
    intro i hi
    exact ginibreCyclicAngularCubic_castLE_eq_of_lag_le hm a N z i (Finset.mem_filter.mp hi).2
  have hL : (∑ i∈B,F i)+(∑ i∈Finset.univ.filter (fun i : Fin L ↦ ¬(N≤ i.val ∧ i.val<m)),F i)=∑ i,F i :=
    Finset.sum_filter_add_sum_filter_not _ _ _
  have hm' : (∑ i∈A,P i)+(∑ i∈Finset.univ.filter (fun i : Fin m ↦ i.val<N),P i)=∑ i,P i := by
    simpa only [A,not_le] using Finset.sum_filter_add_sum_filter_not
      (Finset.univ : Finset (Fin m)) (fun i ↦ N≤ i.val) P
  rw [← hL,← hm',hMid]
  abel

set_option maxHeartbeats 10000000 in
theorem sum_crossoverCompactPrefixOmitted_eq_cyclicWindow {A : Type*} [AddCommMonoid A]
    (hm : m<L) {N : ℕ} (hN : 2*N≤m) (F : Fin L→A) :
    let len := L-m+2*N
    let start : Fin L := ⟨m-N,by omega⟩
    let e := ginibreCyclicWindowIndex (show len≤L by omega) start
    (∑ i∈Finset.univ.filter (fun i : Fin L ↦ ¬(N≤ i.val ∧ i.val<m)),F i) =
      ∑ i∈Finset.univ.filter (fun i : Fin len ↦ N≤ i.val),F (e i) := by
  intro len start e
  have hFit : len≤L := by dsimp only [len]; omega
  have he : Function.Injective e := (finCycle start).injective.comp (Fin.castLE_injective hFit)
  let E : Fin len ↪ Fin L := ⟨e,he⟩
  let S : Finset (Fin len) := Finset.univ.filter (fun i ↦ N≤ i.val)
  have hVal (i : Fin len) : (e i).val=(m-N+i.val)%L := by
    change ((Fin.castLE hFit i)+start).val=_
    rw [Fin.val_add]
    simp only [Fin.val_castLE,start,Nat.add_comm]
  have hMap : S.map E=Finset.univ.filter (fun i : Fin L ↦ ¬(N≤ i.val ∧ i.val<m)) := by
    ext j
    simp only [S,Finset.mem_map,Finset.mem_filter,Finset.mem_univ,true_and]
    constructor
    · rintro ⟨i,hi,heq⟩
      subst j
      change ¬(N≤ (e i).val ∧ (e i).val<m)
      rw [hVal]
      have hLen : i.val<L-m+2*N := i.isLt
      by_cases h : m-N+i.val<L
      · rw [Nat.mod_eq_of_lt h]
        omega
      · rw [Nat.mod_eq_sub_mod (by omega : L≤m-N+i.val),Nat.mod_eq_of_lt (by omega : m-N+i.val-L<L)]
        omega
    · intro hj
      have hJ := j.isLt
      by_cases h : m≤j.val
      · let i : Fin len := ⟨j.val-(m-N),by dsimp only [len]; omega⟩
        refine ⟨i,by dsimp only [i]; omega,Fin.ext ?_⟩
        change (e i).val=j.val
        rw [hVal,show m-N+i.val=j.val by dsimp only [i]; omega,Nat.mod_eq_of_lt hJ]
      · have hj₀ : j.val<N := by omega
        let i : Fin len := ⟨j.val+L-(m-N),by dsimp only [len]; omega⟩
        refine ⟨i,by dsimp only [i]; omega,Fin.ext ?_⟩
        change (e i).val=j.val
        rw [hVal,show m-N+i.val=j.val+L by dsimp only [i]; omega,Nat.add_mod_right,Nat.mod_eq_of_lt hJ]
  rw [← hMap,Finset.sum_map]
  rfl

end NHBandPoisson
