module

public import NHBandPoisson.FiniteStrictRanks
public import Mathlib.Order.Prod.Lex.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-! Measurable readout of a finite family in increasing score order.
The label itself resolves ties. -/

@[expose] public section

noncomputable section

open MeasureTheory Set Function
open scoped Classical

namespace NHBandPoisson

variable {I Ω X : Type*} [Fintype I] [LinearOrder I]

def finiteTieRank (s : I → ℝ) (i : I) : ℕ :=
  finiteStrictRank (fun j ↦ toLex (s j, j)) i

theorem finiteTieRank_injective (s : I → ℝ) : Injective (finiteTieRank s) :=
  finiteStrictRank_injective _ (fun _ _ h ↦ congrArg (fun a ↦ (ofLex a).2) h)

theorem measurable_finiteTieRank [MeasurableSpace Ω] (s : Ω → I → ℝ)
    (hS : ∀ i, Measurable (fun x ↦ s x i)) (i : I) :
    Measurable (fun x ↦ finiteTieRank (s x) i) := by
  simp only [finiteTieRank, finiteStrictRank, Fintype.card_subtype, Finset.card_filter, Prod.Lex.toLex_lt_toLex]
  apply Finset.measurable_fun_sum
  intro j _
  apply Measurable.ite _ measurable_const measurable_const
  have hlt := measurableSet_lt (hS j) (hS i)
  have heq := measurableSet_eq_fun (hS j) (hS i)
  by_cases h : j < i
  · change MeasurableSet {x | s x j < s x i ∨ s x j = s x i ∧ j < i}
    convert hlt.union heq using 1
    ext x
    simp [h]
  · simpa only [h, and_false, or_false] using hlt

def finiteRankedLabel (s : I → ℝ) (k : ℕ) : Option I :=
  if h : ∃ i, finiteTieRank s i = k then some h.choose else none

theorem finiteRankedLabel_eq_some_iff (s : I → ℝ) (k : ℕ) (i : I) :
    finiteRankedLabel s k = some i ↔ finiteTieRank s i = k := by
  unfold finiteRankedLabel
  split_ifs with h
  · rw [Option.some.injEq]
    exact ⟨fun he ↦ he ▸ h.choose_spec, fun hi ↦ (finiteTieRank_injective s) (h.choose_spec.trans hi.symm)⟩
  · exact iff_of_false (by simp) (fun hi ↦ h ⟨i, hi⟩)

theorem measurable_finiteRankedLabel [MeasurableSpace Ω]
    (s : Ω → I → ℝ) (hS : ∀ i, Measurable (fun x ↦ s x i)) (k : ℕ) :
    @Measurable Ω (Option I) _ ⊤ (fun x ↦ finiteRankedLabel (s x) k) := by
  let : MeasurableSpace (Option I) := ⊤
  apply measurable_to_countable'
  intro a
  cases a with
  | some i =>
      have he : (fun x ↦ finiteRankedLabel (s x) k) ⁻¹' {some i} =
          {x | finiteTieRank (s x) i = k} := by
        ext x
        exact finiteRankedLabel_eq_some_iff (s x) k i
      rw [he]
      exact measurableSet_eq_fun (measurable_finiteTieRank s hS i) measurable_const
  | none =>
      have he : (fun x ↦ finiteRankedLabel (s x) k) ⁻¹' {none} =
          (⋃ i, {x | finiteTieRank (s x) i = k})ᶜ := by
        ext x
        change finiteRankedLabel (s x) k = none ↔ _
        simp only [mem_compl_iff, mem_iUnion, mem_ofPred_eq]
        unfold finiteRankedLabel
        by_cases h : ∃ i, finiteTieRank (s x) i = k <;> simp [h]
      rw [he]
      exact (MeasurableSet.iUnion fun i ↦ measurableSet_eq_fun
        (measurable_finiteTieRank s hS i) measurable_const).compl

def finiteRankedReadout (s : I → ℝ) (f : I → X) (fallback : X) (k : ℕ) : X :=
  (finiteRankedLabel s k).elim fallback f

theorem finiteRankedReadout_eq {s : I → ℝ} (f : I → X) (fallback : X) {k : ℕ} {i : I}
    (hi : finiteTieRank s i = k) : finiteRankedReadout s f fallback k = f i := by
  rw [finiteRankedReadout, (finiteRankedLabel_eq_some_iff s k i).mpr hi]
  rfl

theorem measurable_finiteRankedReadout [MeasurableSpace Ω] [MeasurableSpace X]
    (s : Ω → I → ℝ) (hS : ∀ i, Measurable (fun x ↦ s x i))
    (f : Ω → I → X) (hF : ∀ i, Measurable (fun x ↦ f x i)) (fallback : X) (k : ℕ) :
    Measurable (fun x ↦ finiteRankedReadout (s x) (f x) fallback k) := by
  let : MeasurableSpace (Option I) := ⊤
  have : DiscreteMeasurableSpace (Option I) := ⟨fun _ ↦ MeasurableSpace.measurableSet_top⟩
  let R (p : Option I × Ω) : X := p.1.elim fallback (f p.2)
  have hR : Measurable R := by
    apply measurable_from_prod_countable_right
    intro a
    cases a
    · exact measurable_const
    · exact hF _
  exact hR.comp ((measurable_finiteRankedLabel s hS k).prodMk measurable_id)

end NHBandPoisson
