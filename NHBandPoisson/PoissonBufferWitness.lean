module

public import NHBandPoisson.GrowingDensityPinnedTwoBufferConcentration

/-! Section 4.1. Reserve the entire capacity of each of the two rows
next to the cuts for the original exterior flux and the balanced inner
flux. All other rows inside the interval retain the balanced profile. -/

@[expose] public noncomputable section

open scoped BigOperators

namespace NHBandPoisson

variable {n W : ℕ}

def probeBufferWitness (W : ℕ) (r : Fin (n+1)) (q : ℝ)
    (e f : Fin n) (x : KernelFullTable n) : KernelFullTable n :=
  let R := growingDensityPinnedWindowBetween e f
  let l (i : Fin (n+1)) := if i∈R then
    (if i=e.succ ∨ i=f.castSucc then 0 else kernelBalancedLevel W q) else x.1 i
  let g (a : Fin n) :=
    if growingDensityPinnedWindowEdge R a then (W-kernelBalancedLevel W q)/3 else x.2 a.castSucc a.succ
  ⟨l,growingDensityPathFluxTable (growingDensityPinnedTableCapacity W r l) g⟩

theorem probeBufferWitness_eq_window (W : ℕ) (r : Fin (n+1)) (q : ℝ)
    (e f : Fin n) (x : KernelFullTable n) (i : Fin (n+1))
    (hi : ¬ (i=e.succ ∨ i=f.castSucc)) :
    let R := growingDensityPinnedWindowBetween e f
    (probeBufferWitness W r q e f x).1 i = (growingDensityPinnedWindowWitness W r q R x).1 i ∧
      ∀ j, (probeBufferWitness W r q e f x).2 i j =
        (growingDensityPinnedWindowWitness W r q R x).2 i j := by
  intro R
  simp only [probeBufferWitness,growingDensityPinnedWindowWitness,growingDensityPathFluxTable,
    growingDensityPinnedTableCapacity,ite_eq_right hi,R,and_self,implies_true]

theorem probeBufferWitness_exterior (W : ℕ) (r : Fin (n+1)) (q : ℝ)
    (e f : Fin n) (x : KernelFullTable n) (hx : x∈growingDensityPinnedFeasibleTables W r)
    (i : Fin (n+1)) (hi : i∉growingDensityPinnedWindowBetween e f) :
    (probeBufferWitness W r q e f x).1 i = x.1 i ∧
      ∀ j, (probeBufferWitness W r q e f x).2 i j = x.2 i j := by
  obtain ⟨hl,hB⟩ := growingDensityPinnedWindowWitness_exterior W r q _ x hx i hi
  refine ⟨by simp [probeBufferWitness,hi],fun j ↦ ?_⟩
  refine Eq.trans ?_ (hB j)
  simp only [probeBufferWitness,growingDensityPinnedWindowWitness,growingDensityPathFluxTable,
    growingDensityPinnedTableCapacity,ite_eq_right hi]

theorem probeBufferWitness_edge (W : ℕ) (r : Fin (n+1)) (q : ℝ)
    (e f : Fin n) (x : KernelFullTable n) (a : Fin n) :
    (probeBufferWitness W r q e f x).2 a.castSucc a.succ =
      if growingDensityPinnedWindowEdge (growingDensityPinnedWindowBetween e f) a
      then (W-kernelBalancedLevel W q)/3 else x.2 a.castSucc a.succ := by
  exact growingDensityPathFluxTable_edge _ _ _

theorem probeBufferWitness_comm (W : ℕ) (r : Fin (n+1)) (q : ℝ)
    (e f : Fin n) (x : KernelFullTable n) (i j : Fin (n+1)) :
    (probeBufferWitness W r q e f x).2 i j = (probeBufferWitness W r q e f x).2 j i :=
  growingDensityPathFluxTable_comm _ _ _ _

theorem probeBufferFlux_sum (g : Fin n → ℕ) (i : Fin (n+1))
    (hi : 0 < i.val) (hi' : i.val < n) :
    (∑ j ∈ kernelPathNeighbors i, growingDensityPathFluxCell g i j) =
      g ⟨i.val-1,by omega⟩ + g ⟨i.val,hi'⟩ := by
  let a : Fin n := ⟨i.val-1,by omega⟩
  let b : Fin n := ⟨i.val,hi'⟩
  have ha : a.succ=i := Fin.ext (show i.val-1+1=i.val by omega)
  have hb : b.castSucc=i := Fin.ext rfl
  have hN : kernelPathNeighbors i = {a.castSucc,b.succ} := by
    ext j
    simp only [kernelPathNeighbors,Finset.mem_filter,Finset.mem_univ,true_and,
      Finset.mem_insert,Finset.mem_singleton,Fin.ext_iff,Fin.val_castSucc,Fin.val_succ,a,b]
    omega
  have hne : a.castSucc ≠ b.succ := by
    rw [Ne,Fin.ext_iff]
    change ¬ i.val-1=i.val+1
    omega
  rw [hN,Finset.sum_pair hne]
  have hl : growingDensityPathFluxCell g i a.castSucc = g a := by
    rw [growingDensityPathFluxCell_comm,← ha,growingDensityPathFluxCell_edge]
  have hr : growingDensityPathFluxCell g i b.succ = g b := by
    rw [← hb,growingDensityPathFluxCell_edge]
  rw [hl,hr]

theorem probeBufferFlux_inside (W : ℕ) (r : Fin (n+1)) (q : ℝ)
    (e f : Fin n) (hef : e.val+2 ≤ f.val) (hr : r∉growingDensityPinnedWindowBetween e f)
    (x : KernelFullTable n) (he : x.2 e.castSucc e.succ ≤ W/2)
    (hf : x.2 f.castSucc f.succ ≤ W/2)
    (i : Fin (n+1)) (hi : i∈growingDensityPinnedWindowBetween e f) :
    let R := growingDensityPinnedWindowBetween e f
    let b := (W-kernelBalancedLevel W q)/3
    let g (a : Fin n) := if growingDensityPinnedWindowEdge R a then b else x.2 a.castSucc a.succ
    let A := growingDensityPinnedTableCapacity W r (probeBufferWitness W r q e f x).1
    let S := ∑ j∈kernelPathNeighbors i,growingDensityPathFluxCell g i j
    S ≤ A i ∧ (1 ≤ b → S < A i) := by
  intro R b g A S
  have hit := mem_growingDensityPinnedWindowBetween.mp hi
  have hir : i ≠ r := fun h ↦ hr (h ▸ hi)
  obtain ⟨hlo,hhi⟩ := growingDensityPinnedWindowBetween_interior _ _ _ hi
  let a : Fin n := ⟨i.val-1,by omega⟩
  let c : Fin n := ⟨i.val,hhi⟩
  have hS : S = g a + g c := probeBufferFlux_sum g i hlo hhi
  have hA : A i = W - (if i=e.succ ∨ i=f.castSucc then 0 else kernelBalancedLevel W q) := by
    simp only [A,growingDensityPinnedTableCapacity,ite_eq_right hir,probeBufferWitness,
      ite_eq_left hi,Nat.sub_zero]
  have hb : 3*b ≤ W - kernelBalancedLevel W q := by unfold b; omega
  have hLeft : g a = if i=e.succ then x.2 e.castSucc e.succ else b := by
    by_cases h : i=e.succ
    · have ha : a=e := Fin.ext (by simp [a,h])
      have hne : ¬growingDensityPinnedWindowEdge R e := by
        intro h'
        have hh := (mem_growingDensityPinnedWindowBetween.mp h'.1).1
        simp at hh
      simp only [g,ha,ite_eq_right hne,ite_eq_left h]
    · have hlt : e.val+1 < i.val := by
        rw [Fin.ext_iff,Fin.val_succ] at h
        omega
      have ha : growingDensityPinnedWindowEdge R a := by
        unfold growingDensityPinnedWindowEdge R
        simp only [mem_growingDensityPinnedWindowBetween,Fin.val_castSucc,Fin.val_succ,a]
        omega
      simp only [g,ite_eq_left ha,ite_eq_right h]
  have hRight : g c = if i=f.castSucc then x.2 f.castSucc f.succ else b := by
    by_cases h : i=f.castSucc
    · have hc : c=f := Fin.ext (by simp [c,h])
      have hne : ¬growingDensityPinnedWindowEdge R f := by
        intro h'
        have hh := (mem_growingDensityPinnedWindowBetween.mp h'.2).2
        simp at hh
      simp only [g,hc,ite_eq_right hne,ite_eq_left h]
    · have hlt : i.val < f.val := by
        rw [Fin.ext_iff,Fin.val_castSucc] at h
        omega
      have hc : growingDensityPinnedWindowEdge R c := by
        unfold growingDensityPinnedWindowEdge R
        simp only [mem_growingDensityPinnedWindowBetween,Fin.val_castSucc,Fin.val_succ,c]
        omega
      simp only [g,ite_eq_left hc,ite_eq_right h]
  rw [hA,hS,hLeft,hRight]
  have hd : e.succ ≠ f.castSucc := by simp only [Ne,Fin.ext_iff,Fin.val_succ,Fin.val_castSucc]; omega
  split_ifs <;> omega

theorem probeBufferWitness_diagonal (W : ℕ) (r : Fin (n+1)) (q : ℝ)
    (e f : Fin n) (hef : e.val+2 ≤ f.val) (hr : r∉growingDensityPinnedWindowBetween e f)
    (x : KernelFullTable n) (he : x.2 e.castSucc e.succ ≤ W/2)
    (hf : x.2 f.castSucc f.succ ≤ W/2) (hb : 1 ≤ (W-kernelBalancedLevel W q)/3)
    (i : Fin (n+1)) (hi : i∈growingDensityPinnedWindowBetween e f) :
    1 ≤ (probeBufferWitness W r q e f x).2 i i := by
  have h := (probeBufferFlux_inside W r q e f hef hr x he hf i hi).2 hb
  simp only [probeBufferWitness,growingDensityPathFluxTable,ite_true]
  exact Nat.sub_pos_of_lt h

theorem probeBufferWitness_feasible (hW : 0<W) (r : Fin (n+1)) (q : ℝ)
    (hq : 0≤q) (hq' : q<1) (e f : Fin n) (hef : e.val+2 ≤ f.val)
    (hr : r∉growingDensityPinnedWindowBetween e f)
    (x : KernelFullTable n) (hx : x∈growingDensityPinnedFeasibleTables W r)
    (he : x.2 e.castSucc e.succ ≤ W/2) (hf : x.2 f.castSucc f.succ ≤ W/2) :
    probeBufferWitness W r q e f x∈growingDensityPinnedFeasibleTables W r := by
  let R := growingDensityPinnedWindowBetween e f
  let u := probeBufferWitness W r q e f x
  let A := growingDensityPinnedTableCapacity W r u.1
  obtain ⟨hL,hB⟩ := Finset.mem_sigma.mp hx
  obtain ⟨hRow,_,_⟩ := (mem_canonicalSupportedTables _ _ OpenAdjacent _).mp hB
  have hR (i : Fin (n+1)) : (∑ j,u.2 i j)=A i := by
    by_cases hi : i∈R
    · exact growingDensityPathFluxTable_rowMargin _ _ _
        (probeBufferFlux_inside W r q e f hef hr x he hf i hi).1
    · have h := probeBufferWitness_exterior W r q e f x hx i hi
      rw [Finset.sum_congr rfl (fun j _ ↦ h.2 j),hRow]
      unfold A growingDensityPinnedTableCapacity
      rw [show u.1 i=x.1 i from h.1]
  apply Finset.mem_sigma.mpr
  refine ⟨(mem_kernelAllForcedProfiles hW _).mpr ?_,(mem_canonicalSupportedTables _ _ OpenAdjacent _).mpr ?_⟩
  · intro i
    have h := kernelBalancedLevel_le hW hq hq'
    have h' := (mem_kernelAllForcedProfiles hW _).mp hL i
    simp only [probeBufferWitness]
    split_ifs <;> omega
  · refine ⟨hR,fun j ↦ ?_,growingDensityPathFluxTable_supported _ _⟩
    rw [Finset.sum_congr rfl (fun i _ ↦ probeBufferWitness_comm W r q e f x i j)]
    exact hR j

end NHBandPoisson
