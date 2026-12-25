module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Int.Basic

/-! Diagonal-unitary invariance imposes a signed balance on the
endpoints of shear monomials. Three incidences at a row cannot balance. -/

@[expose] public section

namespace NHBandPoisson

def crossoverShearCharge {I : Type*} [DecidableEq I] (edge : I×I) (i : I) : ℤ :=
  (if edge.1=i then 1 else 0)-(if edge.2=i then 1 else 0)

theorem crossoverShearCharge_eq_one_or_neg_one {I : Type*} [DecidableEq I]
    {e : I×I} {i : I} (hOff : e.1≠e.2) (hInc : e.1=i ∨ e.2=i) :
    crossoverShearCharge e i=1 ∨ crossoverShearCharge e i=-1 := by
  rcases hInc with h | h
  · have h' : e.2≠i := fun he ↦ hOff (h.trans he.symm)
    left
    simp [crossoverShearCharge,h,h']
  · have h' : e.1≠i := fun he ↦ hOff (he.trans h.symm)
    right
    simp [crossoverShearCharge,h,h']

theorem crossoverCubic_charge_ne_zero_of_three_rowIncidences {I : Type*} [DecidableEq I]
    (a b c : I×I) (i : I)
    (ha : a.1≠a.2) (hb : b.1≠b.2) (hc : c.1≠c.2)
    (hAi : a.1=i ∨ a.2=i) (hBi : b.1=i ∨ b.2=i) (hCi : c.1=i ∨ c.2=i) :
    crossoverShearCharge a i+crossoverShearCharge b i+crossoverShearCharge c i≠0 := by
  rcases crossoverShearCharge_eq_one_or_neg_one ha hAi with h₁|h₁ <;>
    rcases crossoverShearCharge_eq_one_or_neg_one hb hBi with h₂|h₂ <;>
    rcases crossoverShearCharge_eq_one_or_neg_one hc hCi with h₃|h₃ <;> omega

theorem crossoverCubic_charge_cancel_of_two_rowIncidences {I : Type*} [DecidableEq I]
    (a b c : I×I) (i : I)
    (ha : a.1≠a.2) (hb : b.1≠b.2)
    (hAi : a.1=i ∨ a.2=i) (hBi : b.1=i ∨ b.2=i)
    (h : crossoverShearCharge a i+crossoverShearCharge b i+crossoverShearCharge c i=0) :
    crossoverShearCharge a i+crossoverShearCharge b i=0 ∧ crossoverShearCharge c i=0 := by
  have hMax : -1≤crossoverShearCharge c i ∧ crossoverShearCharge c i≤1 := by
    unfold crossoverShearCharge
    split <;> split <;> omega
  rcases crossoverShearCharge_eq_one_or_neg_one ha hAi with h₁|h₁ <;>
    rcases crossoverShearCharge_eq_one_or_neg_one hb hBi with h₂|h₂ <;> omega

theorem crossoverCubic_single_rowIncidence_forces_second_charge {I : Type*} [DecidableEq I]
    (a b c : I×I) (i : I)
    (ha : a.1≠a.2) (hAi : a.1=i ∨ a.2=i)
    (h : crossoverShearCharge a i+crossoverShearCharge b i+crossoverShearCharge c i=0) :
    crossoverShearCharge b i≠0 ∨ crossoverShearCharge c i≠0 := by
  rcases crossoverShearCharge_eq_one_or_neg_one ha hAi with h₁|h₁ <;> omega

theorem crossoverShearCharge_eq_one_iff {I : Type*} [DecidableEq I] (e : I×I) (i : I) :
    crossoverShearCharge e i=1 ↔ e.1=i ∧ e.2≠i := by
  by_cases h₁ : e.1=i <;> by_cases h₂ : e.2=i <;> simp [crossoverShearCharge,h₁,h₂]

theorem crossoverShearCharge_eq_neg_one_iff {I : Type*} [DecidableEq I] (e : I×I) (i : I) :
    crossoverShearCharge e i=-1 ↔ e.1≠i ∧ e.2=i := by
  by_cases h₁ : e.1=i <;> by_cases h₂ : e.2=i <;> simp [crossoverShearCharge,h₁,h₂]

theorem crossoverShearCharge_bounds {I : Type*} [DecidableEq I] (e : I×I) (i : I) :
    -1≤crossoverShearCharge e i ∧ crossoverShearCharge e i≤1 := by
  by_cases h₁ : e.1=i <;> by_cases h₂ : e.2=i <;> simp [crossoverShearCharge,h₁,h₂]

private theorem crossoverCubic_triangle_of_first_join {I : Type*} [DecidableEq I]
    (a b c : I×I) (ha : a.1≠a.2) (hc : c.1≠c.2)
    (h : ∀ i,crossoverShearCharge a i+crossoverShearCharge b i+crossoverShearCharge c i=0)
    (hb : crossoverShearCharge b a.2=1) :
    a.2=b.1 ∧ b.2=c.1 ∧ c.2=a.1 := by
  have hB := (crossoverShearCharge_eq_one_iff b a.2).mp hb
  have hu : b.2≠a.1 := by
    intro he
    have hf (i : I) : crossoverShearCharge a i+crossoverShearCharge b i=0 := by
      unfold crossoverShearCharge
      rw [hB.1,he]
      omega
    have hC := (crossoverShearCharge_eq_one_iff c c.1).mpr ⟨rfl,hc.symm⟩
    have := h c.1
    rw [hf,hC] at this
    omega
  have h₁ : crossoverShearCharge a b.2=0 := by simp [crossoverShearCharge,hu.symm,hB.2.symm]
  have h₂ : crossoverShearCharge b b.2=-1 :=
    (crossoverShearCharge_eq_neg_one_iff b b.2).mpr ⟨fun he ↦ hB.2 (he.symm.trans hB.1),rfl⟩
  have hC₁ : crossoverShearCharge c b.2=1 := by have := h b.2; omega
  have hCab := (crossoverShearCharge_eq_one_iff c b.2).mp hC₁
  have h₃ : crossoverShearCharge a a.1=1 := (crossoverShearCharge_eq_one_iff a a.1).mpr ⟨rfl,ha.symm⟩
  have h₄ : crossoverShearCharge b a.1=0 := by simp [crossoverShearCharge,hB.1,ha.symm,hu]
  have hC₂ : crossoverShearCharge c a.1=-1 := by have := h a.1; omega
  exact ⟨hB.1.symm,hCab.1.symm,((crossoverShearCharge_eq_neg_one_iff c a.1).mp hC₂).2⟩

/-- Every balanced cubic with three off-diagonal factors forms a directed triangle. -/
theorem crossoverCubic_triangle_of_offDiagonal_balance {I : Type*} [DecidableEq I]
    (a b c : I×I) (ha : a.1≠a.2) (hb : b.1≠b.2) (hc : c.1≠c.2)
    (h : ∀ i,crossoverShearCharge a i+crossoverShearCharge b i+crossoverShearCharge c i=0) :
    (a.2=b.1 ∧ b.2=c.1 ∧ c.2=a.1) ∨ (a.2=c.1 ∧ c.2=b.1 ∧ b.2=a.1) := by
  have hA : crossoverShearCharge a a.2=-1 := (crossoverShearCharge_eq_neg_one_iff a a.2).mpr ⟨ha,rfl⟩
  have hb' := crossoverShearCharge_bounds b a.2
  have hc' := crossoverShearCharge_bounds c a.2
  have hJoin : crossoverShearCharge b a.2=1 ∨ crossoverShearCharge c a.2=1 := by
    have := h a.2
    omega
  rcases hJoin with H|H
  · exact Or.inl (crossoverCubic_triangle_of_first_join a b c ha hc h H)
  · exact Or.inr (crossoverCubic_triangle_of_first_join a c b ha hb (fun i ↦ by have := h i; omega) H)

def crossoverShearRow {I : Type*} [LinearOrder I] (e : I×I) : I := max e.1 e.2

private theorem crossoverCubic_triangle_other_rows_eq_of_first_join {I : Type*} [LinearOrder I]
    (a b c : I×I) (h : a.2=b.1 ∧ b.2=c.1 ∧ c.2=a.1)
    (hb : crossoverShearRow b≠crossoverShearRow a) (hc : crossoverShearRow c≠crossoverShearRow a) :
    crossoverShearRow a<crossoverShearRow b ∧ crossoverShearRow b=crossoverShearRow c := by
  have hHigh : max a.1 a.2<b.2 := by
    by_contra! hLow
    rcases le_total a.1 a.2 with hOrder|hOrder
    · apply hb
      have hLow' : b.2≤a.2 := hLow.trans_eq (max_eq_right hOrder)
      unfold crossoverShearRow
      rw [← h.1,max_eq_left hLow',max_eq_right hOrder]
    · apply hc
      have hLow' : b.2≤a.1 := hLow.trans_eq (max_eq_left hOrder)
      unfold crossoverShearRow
      rw [← h.2.1,h.2.2,max_eq_right hLow',max_eq_left hOrder]
  have hB : crossoverShearRow b=b.2 :=
    max_eq_right (h.1.symm ▸ (le_max_right a.1 a.2).trans hHigh.le)
  have hC : crossoverShearRow c=b.2 := by
    unfold crossoverShearRow
    rw [← h.2.1,h.2.2,max_eq_left ((le_max_left a.1 a.2).trans hHigh.le)]
  exact ⟨hB ▸ hHigh,hB.trans hC.symm⟩

/-- If only the first factor has its shear row, the other two factors
are in a strictly higher common row. -/
theorem crossoverCubic_triangle_other_rows_eq_and_higher {I : Type*} [LinearOrder I]
    (a b c : I×I) (ha : a.1≠a.2) (hb : b.1≠b.2) (hc : c.1≠c.2)
    (h : ∀ i,crossoverShearCharge a i+crossoverShearCharge b i+crossoverShearCharge c i=0)
    (hb' : crossoverShearRow b≠crossoverShearRow a) (hc' : crossoverShearRow c≠crossoverShearRow a) :
    crossoverShearRow a<crossoverShearRow b ∧ crossoverShearRow b=crossoverShearRow c := by
  rcases crossoverCubic_triangle_of_offDiagonal_balance a b c ha hb hc h with H|H
  · exact crossoverCubic_triangle_other_rows_eq_of_first_join a b c H hb' hc'
  · obtain ⟨hLt,hEq⟩ := crossoverCubic_triangle_other_rows_eq_of_first_join a c b H hc' hb'
    exact ⟨hEq ▸ hLt,hEq.symm⟩

end NHBandPoisson
