module

public import NHBandPoisson.KernelBalancedWitnessRows
public import NHBandPoisson.OpenGapSupport

/-! A table on the interval between two chosen cuts can retain any
prescribed near-flat fluxes at its boundary. The one missing label may
occur at any row of the interval. -/

@[expose] public section

open scoped BigOperators

namespace NHBandPoisson

variable {n : ℕ}

def growingDensityPathFluxCell (f : Fin n → ℕ) (i j : Fin (n+1)) : ℕ :=
  if h : i.val+1=j.val then f ⟨i.val,by have := j.isLt; omega⟩
  else if h : j.val+1=i.val then f ⟨j.val,by have := i.isLt; omega⟩ else 0

theorem growingDensityPathFluxCell_comm (f : Fin n → ℕ) (i j : Fin (n+1)) :
    growingDensityPathFluxCell f i j = growingDensityPathFluxCell f j i := by
  unfold growingDensityPathFluxCell
  by_cases h : i.val+1=j.val
  · have hn : ¬j.val+1=i.val := by omega
    simp [h,hn]
  · by_cases hr : j.val+1=i.val <;> simp [h,hr]

theorem growingDensityPathFluxCell_edge (f : Fin n → ℕ) (e : Fin n) :
    growingDensityPathFluxCell f e.castSucc e.succ = f e := by
  simp [growingDensityPathFluxCell]

private theorem growingDensityPathFluxCell_zero_of_notMem (f : Fin n → ℕ)
    {i j : Fin (n+1)} (h : j ∉ kernelPathNeighbors i) : growingDensityPathFluxCell f i j = 0 := by
  simp only [kernelPathNeighbors,Finset.mem_filter,Finset.mem_univ,true_and,not_or] at h
  simp [growingDensityPathFluxCell,h.1,h.2]

theorem growingDensityPathFluxCell_bounds {lower upper : ℕ} (f : Fin n → ℕ)
    (hf : ∀ e, lower ≤ f e ∧ f e ≤ upper) {i j : Fin (n+1)} (h : j ∈ kernelPathNeighbors i) :
    lower ≤ growingDensityPathFluxCell f i j ∧ growingDensityPathFluxCell f i j ≤ upper := by
  simp only [kernelPathNeighbors,Finset.mem_filter,Finset.mem_univ,true_and] at h
  unfold growingDensityPathFluxCell
  split_ifs with hr hl
  · exact hf _
  · exact hf _
  · exact (h.elim hl hr).elim

def growingDensityPathFluxTable (a : Fin (n+1) → ℕ) (f : Fin n → ℕ) (i j : Fin (n+1)) : ℕ :=
  if i=j then a i-(∑ b∈kernelPathNeighbors i,growingDensityPathFluxCell f i b)
  else growingDensityPathFluxCell f i j

theorem growingDensityPathFluxTable_comm (a : Fin (n+1) → ℕ) (f : Fin n → ℕ) (i j : Fin (n+1)) :
    growingDensityPathFluxTable a f i j = growingDensityPathFluxTable a f j i := by
  by_cases h : i=j
  · subst j; rfl
  · simp [growingDensityPathFluxTable,h,Ne.symm h,growingDensityPathFluxCell_comm f i j]

theorem growingDensityPathFluxTable_supported (a : Fin (n+1) → ℕ) (f : Fin n → ℕ)
    (i j : Fin (n+1)) (h : ¬OpenAdjacent i j) : growingDensityPathFluxTable a f i j = 0 := by
  have hne : i ≠ j := fun hh ↦ h (Or.inl hh)
  have hN : j ∉ kernelPathNeighbors i := by
    intro hj
    simp only [kernelPathNeighbors, Finset.mem_filter, Finset.mem_univ,true_and] at hj
    exact h (Or.inr hj.symm)
  simpa only [growingDensityPathFluxTable,ite_eq_right hne] using
    growingDensityPathFluxCell_zero_of_notMem f hN

theorem growingDensityPathFluxTable_edge (a : Fin (n+1) → ℕ) (f : Fin n → ℕ) (e : Fin n) :
    growingDensityPathFluxTable a f e.castSucc e.succ = f e := by
  have h : e.castSucc ≠ e.succ := by simp [Fin.ext_iff]
  simp [growingDensityPathFluxTable,h,growingDensityPathFluxCell_edge]

theorem growingDensityPathFluxTable_rowMargin (a : Fin (n+1) → ℕ) (f : Fin n → ℕ)
    (i : Fin (n+1)) (h : ∑ b∈kernelPathNeighbors i,growingDensityPathFluxCell f i b ≤ a i) :
    (∑ j, growingDensityPathFluxTable a f i j) = a i := by
  have hSub : kernelPathNeighbors i ⊆ Finset.univ.erase i := by
    intro j hj
    have hn : j ≠ i := fun hh ↦ self_notMem_kernelPathNeighbors i (hh ▸ hj)
    exact Finset.mem_erase.mpr ⟨hn,Finset.mem_univ _⟩
  have hSum : (∑ j∈Finset.univ.erase i,growingDensityPathFluxTable a f i j) =
      ∑ j∈kernelPathNeighbors i,growingDensityPathFluxCell f i j := by
    rw [← Finset.sum_subset hSub (fun j hj hn ↦ by
      simpa only [growingDensityPathFluxTable,ite_eq_right (Ne.symm (Finset.ne_of_mem_erase hj))] using
        growingDensityPathFluxCell_zero_of_notMem f hn)]
    exact Finset.sum_congr rfl fun j hj ↦ by
      simp [growingDensityPathFluxTable,Ne.symm (Finset.ne_of_mem_erase (hSub hj))]
  rw [← Finset.sum_erase_add Finset.univ _ (Finset.mem_univ i),hSum]
  simp only [growingDensityPathFluxTable,ite_true]
  exact Nat.add_sub_of_le h

theorem growingDensityPathFluxTable_eq_of_agree_incident (a : Fin (n+1) → ℕ)
    (f g : Fin n → ℕ) (i : Fin (n+1))
    (hF : ∀ e : Fin n, i=e.castSucc ∨ i=e.succ → f e=g e) :
    ∀ j, growingDensityPathFluxTable a f i j=growingDensityPathFluxTable a g i j := by
  have hCell (j : Fin (n+1)) : growingDensityPathFluxCell f i j=growingDensityPathFluxCell g i j := by
    unfold growingDensityPathFluxCell
    split_ifs with hr hl
    · exact hF _ (Or.inl (Fin.ext rfl))
    · exact hF _ (Or.inr (Fin.ext hl.symm))
    · rfl
  intro j
  by_cases h : i=j
  · simp only [growingDensityPathFluxTable,ite_eq_left h,hCell]
  · simp only [growingDensityPathFluxTable,ite_eq_right h,hCell]

def growingDensityPinnedAllocationCapacity (a₀ : ℕ) (r i : Fin (n+1)) : ℕ :=
  a₀ - if r=i then 1 else 0

/-- The two designated cut values are held fixed. All other edge
counts are set to the common rounded flat value. -/
theorem exists_growingDensityPinnedFluxWitness (a₀ b η : ℕ) (r : Fin (n+1))
    (E : Finset (Fin n)) (cut : Fin n → ℕ) (hCapacity : 2*(b+η)+1 ≤ a₀)
    (hCut : ∀ e∈E, cut e ≤ b+η ∧ b ≤ cut e+η) :
    ∃ B : Fin (n+1) → Fin (n+1) → ℕ,
      (∀ i, (∑ j, B i j)=growingDensityPinnedAllocationCapacity a₀ r i) ∧
      (∀ j, (∑ i, B i j)=growingDensityPinnedAllocationCapacity a₀ r j) ∧
      (∀ i j, ¬OpenAdjacent i j → B i j=0) ∧
      (∀ e, B e.castSucc e.succ = if e∈E then cut e else b) ∧
      ∀ i, let d := growingDensityPinnedAllocationCapacity a₀ r i-(kernelPathNeighbors i).card*b
        B i i ≤ d+2*η ∧ d ≤ B i i+2*η := by
  let a := growingDensityPinnedAllocationCapacity a₀ r
  let f (e : Fin n) := if e∈E then cut e else b
  have hF (e : Fin n) : b-η ≤ f e ∧ f e ≤ b+η := by
    by_cases he : e∈E
    · simp only [f,ite_eq_left he]
      exact ⟨by have := (hCut e he).2; omega,(hCut e he).1⟩
    · simp [f,he]
  have hS (i : Fin (n+1)) :
      (∑ j∈kernelPathNeighbors i,growingDensityPathFluxCell f i j) ≤ a i := by
    calc
      _ ≤ ∑ _j ∈ kernelPathNeighbors i, (b+η) := Finset.sum_le_sum fun j hj ↦
        (growingDensityPathFluxCell_bounds (i:=i) f hF hj).2
      _ = (kernelPathNeighbors i).card*(b+η) := by simp
      _ ≤ 2*(b+η) := Nat.mul_le_mul_right _ (card_kernelPathNeighbors_le_two i)
      _ ≤ _ := by dsimp only [a,growingDensityPinnedAllocationCapacity]; split_ifs <;> omega
  let B := growingDensityPathFluxTable a f
  refine ⟨B,fun i ↦ growingDensityPathFluxTable_rowMargin a f i (hS i),?_,
    growingDensityPathFluxTable_supported a f,growingDensityPathFluxTable_edge a f,?_⟩
  · intro j
    dsimp only [B]
    simp_rw [growingDensityPathFluxTable_comm a f (j:=j)]
    exact growingDensityPathFluxTable_rowMargin a f j (hS j)
  · intro i
    let N := kernelPathNeighbors i
    let s := ∑ j∈N,growingDensityPathFluxCell f i j
    have hCardη : N.card*η ≤ 2*η := Nat.mul_le_mul_right _ (card_kernelPathNeighbors_le_two i)
    have hSUp : s ≤ N.card*b+2*η := by
      calc
        _ ≤ ∑ _j∈N, (b+η) := Finset.sum_le_sum fun j hj ↦
          (growingDensityPathFluxCell_bounds (i:=i) f hF hj).2
        _ = N.card*b+N.card*η := by simp [Nat.mul_add]
        _ ≤ _ := Nat.add_le_add_left hCardη _
    have hSDown : N.card*b ≤ s+2*η := by
      calc
        _ = ∑ _j∈N, b := by simp
        _ ≤ ∑ j∈N, (growingDensityPathFluxCell f i j+η) := by
          apply Finset.sum_le_sum
          intro j hj
          have hx := (growingDensityPathFluxCell_bounds (i:=i) f hF hj).1
          omega
        _ = s+N.card*η := by simp [s,Finset.sum_add_distrib]
        _ ≤ _ := Nat.add_le_add_left hCardη _
    change B i i ≤ (a i-N.card*b)+2*η ∧ a i-N.card*b ≤ B i i+2*η
    have he : B i i = a i-s := by simp [B,s,N,growingDensityPathFluxTable]
    rw [he]
    omega

end NHBandPoisson
