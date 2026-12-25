module

public import NHBandPoisson.TransverseAllocationMoments

/-! Allocation sums that depend only on their row and column margins. -/

@[expose] public section

open scoped BigOperators Matrix

namespace NHBandPoisson

section Fibers

variable {L : Type*} [Fintype L] [DecidableEq L]

abbrev CanonicalLabelFiber (m : L → ℕ) := Σ b : L, Fin (m b)

def canonicalLabel (m : L → ℕ) (x : CanonicalLabelFiber m) : L := x.1

def canonicalLabelFiberEquiv (m : L → ℕ) (b : L) :
    {x : CanonicalLabelFiber m // canonicalLabel m x=b} ≃ Fin (m b) where
  toFun x := x.property ▸ x.val.2
  invFun j := ⟨⟨b,j⟩,rfl⟩
  left_inv := by
    rintro ⟨⟨l,j⟩,h⟩
    change l=b at h
    subst l
    rfl
  right_inv _ := rfl

theorem card_canonicalLabelFiber (m : L → ℕ) (b : L) :
    Fintype.card {x : CanonicalLabelFiber m // canonicalLabel m x=b} = m b := by
  rw [Fintype.card_congr (canonicalLabelFiberEquiv m b),Fintype.card_fin]

end Fibers

variable {L M : Type*} [Fintype L] [Fintype M] [DecidableEq L] [DecidableEq M]

noncomputable def canonicalSupportedTables (a : L → ℕ) (t : M → ℕ) (P : L → M → Prop)
    [DecidableRel P] : Finset (L → M → ℕ) :=
  (allocationTables (canonicalLabel a) (canonicalLabel t)).filter (fun B ↦ ∀ l j, ¬P l j → B l j=0)

theorem mem_canonicalSupportedTables (a : L → ℕ) (t : M → ℕ) (P : L → M → Prop)
    [DecidableRel P] (B : L → M → ℕ) : B ∈ canonicalSupportedTables a t P ↔
      (∀ l, ∑ j, B l j=a l) ∧ (∀ j, ∑ l, B l j=t j) ∧ (∀ l j, ¬P l j → B l j=0) := by
  simp only [canonicalSupportedTables,Finset.mem_filter,mem_allocationTables_iff,card_canonicalLabelFiber,and_assoc]

noncomputable def tableFactorialWeight (a : L → ℕ) (t : M → ℕ) (B : L → M → ℕ) : ℝ :=
  ((∏ l : L, ((a l).factorial : ℝ)) * ∏ j : M, ((t j).factorial : ℝ)) /
    ∏ p : L × M, ((B p.1 p.2).factorial : ℝ)

omit [DecidableEq L] [DecidableEq M] in
theorem tableFactorialWeight_pos (a : L → ℕ) (t : M → ℕ) (B : L → M → ℕ) :
    0 < tableFactorialWeight a t B := by
  unfold tableFactorialWeight
  apply div_pos
  · apply mul_pos <;> exact Finset.prod_pos fun _ _ ↦ by positivity
  · exact Finset.prod_pos fun _ _ ↦ by positivity

theorem sum_supportedAllocation_canonical {R C : Type*}
    [Fintype R] [Fintype C] [DecidableEq R] [DecidableEq C]
    (r : R → L) (c : C → M) (a : L → ℕ) (t : M → ℕ)
    (ha : ∀ l, Fintype.card {x // r x=l} = a l) (ht : ∀ j, Fintype.card {x // c x=j} = t j)
    (P : L → M → Prop) [DecidableRel P] :
    (∑ B ∈ (allocationTables r c).filter (fun B ↦ ∀ l j, ¬P l j → B l j=0),
        allocationTableMultiplicity r c B) =
      ((∑ B ∈ canonicalSupportedTables a t P, tableFactorialWeight a t B : ℝ) : ℂ) := by
  have hset : (allocationTables r c).filter (fun B ↦ ∀ l j, ¬P l j → B l j=0) =
      canonicalSupportedTables a t P := by
    ext B
    simp only [mem_canonicalSupportedTables,Finset.mem_filter,mem_allocationTables_iff,ha,ht,and_assoc]
  rw [hset,Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro B _
  simp only [allocationTableMultiplicity,tableFactorialWeight,ha,ht,Complex.ofReal_div,
    Complex.ofReal_prod,Complex.ofReal_mul,Complex.ofReal_natCast]

/-- The actual labels of the transverse rows and columns can be replaced
by their margins in the exact table sum. -/
theorem determinantMoment_supportedTransverse_canonical {R C : Type*}
    [Fintype R] [Fintype C] [DecidableEq R] [DecidableEq C]
    (f : R ≃ C) (r : R → L) (c : C → M) (a : L → ℕ) (t : M → ℕ)
    (ha : ∀ l, Fintype.card {x // r x=l} = a l) (ht : ∀ j, Fintype.card {x // c x=j} = t j)
    (P : L → M → Prop) [DecidableRel P] :
    determinantMoment (fun x ↦ Matrix.diagonal (fun j ↦ if P (r x) (c (f j)) then (1 : ℂ) else 0)) =
      ((∑ B ∈ canonicalSupportedTables a t P, tableFactorialWeight a t B : ℝ) : ℂ) := by
  rw [determinantMoment_supportedTransverse f r c P]
  exact sum_supportedAllocation_canonical r c a t ha ht P


end NHBandPoisson
