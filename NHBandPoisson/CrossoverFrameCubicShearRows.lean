module

public import NHBandPoisson.CrossoverFrameCubicPhaseBalance
public import NHBandPoisson.CrossoverPositiveCubicRowBalance

/-! The balanced positive cubic has either a pair of incidences in
one shear row or a triangle with two distinct coordinates in a higher row. -/

@[expose] public noncomputable section

namespace NHBandPoisson

def crossoverFrameComplexComponentEdge {k : ℕ} :
    GinibreHermitianComponent k → Fin k × Fin k
  | .inl i => (i, i)
  | .inr (.inl p) => (p.1, p.2.val)
  | .inr (.inr p) => (p.2.val, p.1)

theorem crossoverShearCharge_crossoverFrameComplexComponentEdge {k : ℕ}
    (p : GinibreHermitianComponent k) (i : Fin k) :
    crossoverShearCharge (crossoverFrameComplexComponentEdge p) i =
      (crossoverFrameComplexPositiveCharge p i : ℤ) - crossoverFrameComplexNegativeCharge p i := by
  have castIndicator (b : Prop) [Decidable b] :
      ((if b then 1 else 0 : ℕ) : ℤ) = if b then 1 else 0 := by
    split_ifs <;> norm_num
  rcases p with j | (p | p) <;>
    simp [crossoverFrameComplexComponentEdge, crossoverShearCharge, crossoverFrameComplexPositiveCharge,
      crossoverFrameComplexNegativeCharge, crossoverFrameComplexComponentEndpoints, castIndicator] <;>
    first | rfl | exact sub_self _

theorem crossoverFrameCubicBalanced_iff_charge_zero {k : ℕ}
    (r : Fin 3 → Fin 2 × GinibreHermitianComponent (k + 1)) :
    crossoverFrameCubicBalanced r ↔ ∀ i : Fin (k + 1),
      crossoverShearCharge (crossoverFrameComplexComponentEdge (r 0).2) i +
        crossoverShearCharge (crossoverFrameComplexComponentEdge (r 1).2) i +
        crossoverShearCharge (crossoverFrameComplexComponentEdge (r 2).2) i = 0 := by
  unfold crossoverFrameCubicBalanced
  refine forall_congr' fun i ↦ ?_
  simp only [Fin.sum_univ_three, crossoverShearCharge_crossoverFrameComplexComponentEdge]
  omega

private theorem crossoverShearRow_incidence {I : Type*} [LinearOrder I] (e : I × I) :
    e.1 = crossoverShearRow e ∨ e.2 = crossoverShearRow e := by
  unfold crossoverShearRow
  rcases le_total e.1 e.2 with h | h
  · exact Or.inr (max_eq_right h).symm
  · exact Or.inl (max_eq_left h).symm

private theorem crossoverPairedShear_reverse {I : Type*} [DecidableEq I]
    (a b : I × I) (ha : a.1 ≠ a.2)
    (h : ∀ i, crossoverShearCharge a i + crossoverShearCharge b i = 0) :
    a.1 = b.2 ∧ a.2 = b.1 := by
  have h₁ := (crossoverShearCharge_eq_one_iff a a.1).mpr ⟨rfl, ha.symm⟩
  have h₂ := (crossoverShearCharge_eq_neg_one_iff a a.2).mpr ⟨ha, rfl⟩
  have hb₁ : crossoverShearCharge b a.1 = -1 := by
    have := h a.1
    omega
  have hb₂ : crossoverShearCharge b a.2 = 1 := by
    have := h a.2
    omega
  exact ⟨((crossoverShearCharge_eq_neg_one_iff b a.1).mp hb₁).2.symm,
    ((crossoverShearCharge_eq_one_iff b a.2).mp hb₂).1.symm⟩

/-- A row cannot contain all three factors of a balanced cubic. -/
theorem crossoverCubic_not_three_same_shearRow {I : Type*} [LinearOrder I]
    (a b c : I × I) (ha : a.1 ≠ a.2) (hb : b.1 ≠ b.2) (hc : c.1 ≠ c.2)
    (h : ∀ i, crossoverShearCharge a i + crossoverShearCharge b i + crossoverShearCharge c i = 0)
    (hba : crossoverShearRow b = crossoverShearRow a) (hca : crossoverShearRow c = crossoverShearRow a) :
    False := by
  apply crossoverCubic_charge_ne_zero_of_three_rowIncidences a b c (crossoverShearRow a) ha hb hc
  · exact crossoverShearRow_incidence a
  · simpa only [hba] using crossoverShearRow_incidence b
  · simpa only [hca] using crossoverShearRow_incidence c
  · exact h _

/-- If the first factor is the only one in its shear row, the other
two factors are off diagonal in a higher common row and use distinct coordinates. -/
theorem crossoverCubic_unique_shearRow_higher_pair {I : Type*} [LinearOrder I]
    (a b c : I × I) (ha : a.1 ≠ a.2)
    (h : ∀ i, crossoverShearCharge a i + crossoverShearCharge b i + crossoverShearCharge c i = 0)
    (hba : b.1 = b.2 ∨ crossoverShearRow b ≠ crossoverShearRow a)
    (hca : c.1 = c.2 ∨ crossoverShearRow c ≠ crossoverShearRow a) :
    b.1 ≠ b.2 ∧ c.1 ≠ c.2 ∧ crossoverShearRow a < crossoverShearRow b ∧
      crossoverShearRow b = crossoverShearRow c ∧ b ≠ c ∧ b ≠ (c.2, c.1) := by
  have hNotReverse (d : I × I)
      (hd : d.1 = d.2 ∨ crossoverShearRow d ≠ crossoverShearRow a)
      (hd' : ∀ i, crossoverShearCharge a i + crossoverShearCharge d i = 0) : False := by
    obtain ⟨h₁, h₂⟩ := crossoverPairedShear_reverse a d ha hd'
    rcases hd with hd | hd
    · exact ha (h₁.trans (hd.symm.trans h₂.symm))
    · apply hd
      simp only [crossoverShearRow, ← h₁, ← h₂, max_comm]
  have hb : b.1 ≠ b.2 := by
    intro hb
    apply hNotReverse c hca
    intro i
    simpa [crossoverShearCharge, hb] using h i
  have hc : c.1 ≠ c.2 := by
    intro hc
    apply hNotReverse b hba
    intro i
    simpa [crossoverShearCharge, hc] using h i
  have hRows := crossoverCubic_triangle_other_rows_eq_and_higher a b c ha hb hc h
    (hba.resolve_left hb) (hca.resolve_left hc)
  refine ⟨hb, hc, hRows.1, hRows.2, ?_, ?_⟩
  · intro he
    rcases crossoverCubic_triangle_of_offDiagonal_balance a b c ha hb hc h with h₁ | h₁
    · exact hb (h₁.2.1.trans (congrArg Prod.fst he).symm).symm
    · exact hc (h₁.2.1.trans (congrArg Prod.fst he)).symm
  · intro he
    rcases crossoverCubic_triangle_of_offDiagonal_balance a b c ha hb hc h with h₁ | h₁
    · exact ha (h₁.2.2.symm.trans ((congrArg Prod.fst he).symm.trans h₁.1.symm))
    · exact ha (h₁.2.2.symm.trans ((congrArg Prod.snd he).trans h₁.1.symm))

end NHBandPoisson
