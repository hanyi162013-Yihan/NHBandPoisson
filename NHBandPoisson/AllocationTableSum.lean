module

public import NHBandPoisson.AllocationBijections
public import NHBandPoisson.DeterminantForcedCoordinates

/-! Group weighted labeled assignments by their allocation tables. -/

@[expose] public section

open scoped BigOperators Matrix

namespace NHBandPoisson

variable {R C L M : Type*}
variable [Fintype R] [Fintype C] [Fintype L] [Fintype M]
variable [DecidableEq R] [DecidableEq C] [DecidableEq L] [DecidableEq M]

noncomputable def allocationTableOfEquiv (r : R → L) (c : C → M) (f : R ≃ C)
    (l : L) (j : M) : ℕ :=
  Fintype.card {x : R // (r x,c (f x))=(l,j)}

omit [Fintype C] [Fintype L] [DecidableEq R] [DecidableEq C] in
theorem allocationTableOfEquiv_rowMargin (r : R → L) (c : C → M) (f : R ≃ C) (l : L) :
    ∑ j, allocationTableOfEquiv r c f l j = Fintype.card {x : R // r x=l} := by
  simp_rw [allocationTableOfEquiv,Fintype.card_subtype,Finset.card_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  by_cases h : r x=l <;> simp [h]

omit [Fintype M] [DecidableEq R] [DecidableEq C] in
theorem allocationTableOfEquiv_colMargin (r : R → L) (c : C → M) (f : R ≃ C) (j : M) :
    ∑ l, allocationTableOfEquiv r c f l j = Fintype.card {x : C // c x=j} := by
  let e : {x : R // c (f x)=j} ≃ {x : C // c x=j} := f.subtypeEquiv fun _ ↦ Iff.rfl
  rw [← Fintype.card_congr e]
  simp_rw [allocationTableOfEquiv,Fintype.card_subtype,Finset.card_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  by_cases h : c (f x)=j <;> simp [h]

noncomputable def allocationTables (r : R → L) (c : C → M) : Finset (L → M → ℕ) :=
  Finset.univ.image (allocationTableOfEquiv r c)

theorem mem_allocationTables_iff (r : R → L) (c : C → M) (B : L → M → ℕ) :
    B ∈ allocationTables r c ↔
      (∀ l, ∑ j, B l j = Fintype.card {x : R // r x=l}) ∧
      (∀ j, ∑ l, B l j = Fintype.card {x : C // c x=j}) := by
  constructor
  · intro h
    obtain ⟨f,_,rfl⟩ := Finset.mem_image.mp h
    exact ⟨allocationTableOfEquiv_rowMargin r c f,allocationTableOfEquiv_colMargin r c f⟩
  · rintro ⟨hr,hc⟩
    have h := card_bijectionWithAllocationTable r c B hr hc
    have hp : 0 < Fintype.card (BijectionWithAllocationTable r c B) := by
      by_contra! hz
      have hzero := Nat.eq_zero_of_le_zero hz
      rw [hzero,zero_mul] at h
      exact (Nat.ne_of_gt (Nat.mul_pos (Finset.prod_pos fun _ _ ↦ Nat.factorial_pos _)
        (Finset.prod_pos fun _ _ ↦ Nat.factorial_pos _))) h.symm
    obtain ⟨f⟩ := Fintype.card_pos_iff.mp hp
    apply Finset.mem_image.mpr
    refine ⟨f.val,Finset.mem_univ _,?_⟩
    funext l j
    exact f.property (l,j)

noncomputable def allocationTableMultiplicity (r : R → L) (c : C → M) (B : L → M → ℕ) : ℂ :=
  ((∏ l : L, ((Fintype.card {x : R // r x=l}).factorial : ℂ)) *
    ∏ j : M, ((Fintype.card {x : C // c x=j}).factorial : ℂ)) /
      ∏ p : L × M, ((B p.1 p.2).factorial : ℂ)

theorem allocTableMultiplicity_eq_card (r : R → L) (c : C → M) (B : L → M → ℕ)
    (hB : B ∈ allocationTables r c) :
    allocationTableMultiplicity r c B = (Fintype.card (BijectionWithAllocationTable r c B) : ℂ) := by
  obtain ⟨hr,hc⟩ := (mem_allocationTables_iff r c B).mp hB
  unfold allocationTableMultiplicity
  symm
  apply (eq_div_iff (Finset.prod_ne_zero_iff.mpr fun p _ ↦ by exact_mod_cast (Nat.factorial_pos (B p.1 p.2)).ne')).mpr
  exact_mod_cast card_bijectionWithAllocationTable r c B hr hc

/-- A weight depending only on the table can be summed over tables by
multiplying it by the exact factorial count of its labeled realizations. -/
theorem sum_equiv_groupByAllocationTable (r : R → L) (c : C → M) (weight : (L → M → ℕ) → ℂ) :
    ∑ f : R ≃ C, weight (allocationTableOfEquiv r c f) =
      ∑ B ∈ allocationTables r c, allocationTableMultiplicity r c B * weight B := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to' (g := allocationTableOfEquiv r c)
    (t := allocationTables r c) (fun f _ ↦ Finset.mem_image_of_mem _ (Finset.mem_univ f)) weight]
  apply Finset.sum_congr rfl
  intro B hB
  rw [Finset.sum_const,nsmul_eq_mul,allocTableMultiplicity_eq_card r c B hB]
  congr 1
  apply congrArg (Nat.cast : ℕ → ℂ)
  rw [Fintype.card_subtype]
  congr 1
  ext f
  simp only [Finset.mem_filter,Finset.mem_univ,true_and]
  exact ⟨fun h p ↦ by rw [← h]; rfl, fun h ↦ by funext l j; exact h (l,j)⟩

omit [Fintype C] [Fintype L] [Fintype M] [DecidableEq R] [DecidableEq C] in

theorem allocationTableOfEquiv_support_iff (r : R → L) (c : C → M) (f : R ≃ C)
    (P : L → M → Prop) :
    (∀ x, P (r x) (c (f x))) ↔ (∀ l j, ¬P l j → allocationTableOfEquiv r c f l j = 0) := by
  constructor
  · intro h l j hn
    apply Fintype.card_eq_zero_iff.mpr
    constructor
    intro ⟨x,hx⟩
    have h₁ : r x=l := congrArg Prod.fst hx
    have h₂ : c (f x)=j := congrArg Prod.snd hx
    exact hn (h₁ ▸ h₂ ▸ h x)
  · intro h x
    by_contra hn
    have hc := Fintype.card_eq_zero_iff.mp (h (r x) (c (f x)) hn)
    exact hc.false ⟨x,rfl⟩

end NHBandPoisson
