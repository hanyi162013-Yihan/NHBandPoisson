module

public import NHBandPoisson.GrowingDensityPinnedBalancedTable
public import NHBandPoisson.GrowingDensityTableFlux

/-! Refill a window of an existing feasible pinned table while retaining
the exterior rows and the original fluxes across its boundary. -/

@[expose] public noncomputable section

open scoped BigOperators

namespace NHBandPoisson

variable {n W : ℕ}

theorem growingDensityTable_eq_pathFluxTable (a : Fin (n+1) → ℕ)
    (B : Fin (n+1) → Fin (n+1) → ℕ)
    (hRow : ∀ i, (∑ j,B i j)=a i) (hCol : ∀ j, (∑ i,B i j)=a j)
    (hSupp : ∀ i j, ¬OpenAdjacent i j → B i j=0) :
    B=growingDensityPathFluxTable a (fun e ↦ B e.castSucc e.succ) := by
  have hSym := growingDensityTable_eq_transpose a B hRow hCol hSupp
  have hCell (i j : Fin (n+1)) (hne : i≠j) :
      B i j=growingDensityPathFluxCell (fun e ↦ B e.castSucc e.succ) i j := by
    unfold growingDensityPathFluxCell
    split_ifs with hr hl
    · let e : Fin n := ⟨i.val,by have := j.isLt; omega⟩
      change B i j=B e.castSucc e.succ
      have hi : e.castSucc=i := Fin.ext rfl
      have hj : e.succ=j := Fin.ext hr
      rw [hi,hj]
    · let e : Fin n := ⟨j.val,by have := i.isLt; omega⟩
      change B i j=B e.castSucc e.succ
      have hj : e.castSucc=j := Fin.ext rfl
      have hi : e.succ=i := Fin.ext hl
      rw [hi,hj,hSym i j]
    · exact hSupp i j (fun h ↦ h.elim hne (fun h ↦ h.elim hr hl))
  funext i j
  by_cases h : i=j
  · subst j
    rw [growingDensityPathFluxTable,ite_eq_left rfl,growingDensityTable_diagonal_eq_sub_flux a B hRow hSupp]
    congr 1
    exact Finset.sum_congr rfl fun j hj ↦ hCell i j
      (fun h ↦ self_notMem_kernelPathNeighbors i (h.symm ▸ hj))
  · rw [growingDensityPathFluxTable,ite_eq_right h]
    exact hCell i j h

def growingDensityPinnedWindowEdge (R : Finset (Fin (n+1))) (e : Fin n) : Prop :=
  e.castSucc∈R ∧ e.succ∈R

def growingDensityPinnedWindowCut (R : Finset (Fin (n+1))) (e : Fin n) : Prop :=
  (e.castSucc∈R ∨ e.succ∈R) ∧ ¬growingDensityPinnedWindowEdge R e

instance (R : Finset (Fin (n+1))) (e : Fin n) : Decidable (growingDensityPinnedWindowEdge R e) := by
  unfold growingDensityPinnedWindowEdge
  infer_instance

instance (R : Finset (Fin (n+1))) (e : Fin n) : Decidable (growingDensityPinnedWindowCut R e) := by
  unfold growingDensityPinnedWindowCut
  infer_instance

def growingDensityPinnedWindowWitness (W : ℕ) (r : Fin (n+1)) (q : ℝ)
    (R : Finset (Fin (n+1))) (x : KernelFullTable n) : KernelFullTable n :=
  let l (i : Fin (n+1)) := if i∈R then kernelBalancedLevel W q else x.1 i
  let f (e : Fin n) :=
    if growingDensityPinnedWindowEdge R e then (W-kernelBalancedLevel W q)/3 else x.2 e.castSucc e.succ
  ⟨l,growingDensityPathFluxTable (growingDensityPinnedTableCapacity W r l) f⟩

theorem growingDensityPinnedWindowWitness_exterior (W : ℕ) (r : Fin (n+1)) (q : ℝ)
    (R : Finset (Fin (n+1))) (x : KernelFullTable n) (hx : x∈growingDensityPinnedFeasibleTables W r)
    (i : Fin (n+1)) (hi : i∉R) :
    (growingDensityPinnedWindowWitness W r q R x).1 i=x.1 i ∧
      ∀ j, (growingDensityPinnedWindowWitness W r q R x).2 i j=x.2 i j := by
  let u := growingDensityPinnedWindowWitness W r q R x
  let a := growingDensityPinnedTableCapacity W r u.1
  let a' := growingDensityPinnedTableCapacity W r x.1
  let f (e : Fin n) :=
    if growingDensityPinnedWindowEdge R e then (W-kernelBalancedLevel W q)/3 else x.2 e.castSucc e.succ
  let g (e : Fin n) := x.2 e.castSucc e.succ
  have hl : u.1 i=x.1 i := by simp [u,growingDensityPinnedWindowWitness,hi]
  have ha : a i=a' i := by unfold a a' growingDensityPinnedTableCapacity; rw [hl]
  have hg (e : Fin n) (h : PathIncident i e) : f e=g e := by
    have hnot : ¬growingDensityPinnedWindowEdge R e := by
      intro he
      exact hi (h.elim (fun h ↦ h ▸ he.1) (fun h ↦ h ▸ he.2))
    simp [f,g,hnot]
  obtain ⟨hRow,hCol,hSupp⟩ := (mem_canonicalSupportedTables _ _ OpenAdjacent _).mp (Finset.mem_sigma.mp hx).2
  refine ⟨hl,fun j ↦ ?_⟩
  calc
    _ = growingDensityPathFluxTable a g i j := growingDensityPathFluxTable_eq_of_agree_incident a f g i hg j
    _ = growingDensityPathFluxTable a' g i j := by simp only [growingDensityPathFluxTable,ha]
    _ = _ := congrFun (congrFun (growingDensityTable_eq_pathFluxTable a' x.2 hRow hCol hSupp).symm i) j

theorem growingDensityPinnedWindowWitness_edge (W : ℕ) (r : Fin (n+1)) (q : ℝ)
    (R : Finset (Fin (n+1))) (x : KernelFullTable n) (e : Fin n) :
    (growingDensityPinnedWindowWitness W r q R x).2 e.castSucc e.succ =
      if growingDensityPinnedWindowEdge R e then (W-kernelBalancedLevel W q)/3 else x.2 e.castSucc e.succ := by
  unfold growingDensityPinnedWindowWitness
  dsimp only
  rw [growingDensityPathFluxTable_edge]

theorem growingDensityPinnedWindowWitness_feasible (hW : 0<W) (r : Fin (n+1)) (q : ℝ)
    (hq : 0≤q) (hq' : q<1) (R : Finset (Fin (n+1))) (x : KernelFullTable n)
    (hx : x∈growingDensityPinnedFeasibleTables W r) (η : ℕ)
    (ha : 2*((W-kernelBalancedLevel W q)/3+η)+1 ≤ W-kernelBalancedLevel W q)
    (hCut : ∀ e, growingDensityPinnedWindowCut R e → x.2 e.castSucc e.succ ≤ (W-kernelBalancedLevel W q)/3+η) :
    growingDensityPinnedWindowWitness W r q R x∈growingDensityPinnedFeasibleTables W r := by
  let u := growingDensityPinnedWindowWitness W r q R x
  let a₀ := W-kernelBalancedLevel W q
  let b := a₀/3
  let a := growingDensityPinnedTableCapacity W r u.1
  let f (e : Fin n) := if growingDensityPinnedWindowEdge R e then b else x.2 e.castSucc e.succ
  obtain ⟨hL,hB⟩ := Finset.mem_sigma.mp hx
  obtain ⟨hRow,_,_⟩ := (mem_canonicalSupportedTables _ _ OpenAdjacent _).mp hB
  have hu (i : Fin (n+1)) (hi : i∈R) : a i=a₀-(if i=r then 1 else 0) := by
    unfold a a₀ growingDensityPinnedTableCapacity
    simp only [u,growingDensityPinnedWindowWitness,ite_eq_left hi]
    omega
  have hf (i : Fin (n+1)) (hi : i∈R) (e : Fin n) (he : PathIncident i e) : f e≤b+η := by
    by_cases hh : growingDensityPinnedWindowEdge R e
    · simp [f,hh]
    · have hR : e.castSucc∈R ∨ e.succ∈R :=
        he.elim (fun h ↦ Or.inl (h ▸ hi)) (fun h ↦ Or.inr (h ▸ hi))
      simpa only [f,ite_eq_right hh] using hCut e ⟨hR,hh⟩
  have hCell (i j : Fin (n+1)) (hi : i∈R) : growingDensityPathFluxCell f i j≤b+η := by
    unfold growingDensityPathFluxCell
    split_ifs with h₁ h₂
    · exact hf i hi _ (Or.inl (Fin.ext rfl))
    · exact hf i hi _ (Or.inr (Fin.ext h₂.symm))
    · exact Nat.zero_le _
  have hR (i : Fin (n+1)) : (∑ j,u.2 i j)=a i := by
    by_cases hi : i∈R
    · apply growingDensityPathFluxTable_rowMargin a f
      calc
        _ ≤ ∑ _j∈kernelPathNeighbors i,(b+η) := Finset.sum_le_sum fun j _ ↦ hCell i j hi
        _ = (kernelPathNeighbors i).card*(b+η) := by simp
        _ ≤ 2*(b+η) := Nat.mul_le_mul_right _ (card_kernelPathNeighbors_le_two i)
        _ ≤ _ := by rw [hu i hi]; split_ifs <;> omega
    · have h := growingDensityPinnedWindowWitness_exterior W r q R x hx i hi
      rw [Finset.sum_congr rfl (fun j _ ↦ h.2 j)]
      rw [hRow]
      unfold a growingDensityPinnedTableCapacity
      rw [show u.1 i=x.1 i from h.1]
  apply Finset.mem_sigma.mpr
  refine ⟨(mem_kernelAllForcedProfiles hW _).mpr ?_,(mem_canonicalSupportedTables _ _ OpenAdjacent _).mpr ?_⟩
  · intro i
    by_cases hi : i∈R
    · simpa only [u,growingDensityPinnedWindowWitness,ite_eq_left hi] using kernelBalancedLevel_le hW hq hq'
    · simpa only [u,growingDensityPinnedWindowWitness,ite_eq_right hi] using (mem_kernelAllForcedProfiles hW _).mp hL i
  · refine ⟨hR,fun j ↦ ?_,growingDensityPathFluxTable_supported a f⟩
    change (∑ i,growingDensityPathFluxTable a f i j)=a j
    simp_rw [growingDensityPathFluxTable_comm a f (j:=j)]
    exact hR j

end NHBandPoisson
