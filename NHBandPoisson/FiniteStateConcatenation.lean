module

public import NHBandPoisson.FinitePlanarPoissonLaw

/-! Concatenating finite labeled point configurations retains all
locations and multiplicities. -/

@[expose] public section

open MeasureTheory Filter
open scoped BigOperators

namespace NHBandPoisson.FinitePlanarPoisson

def appendState (p q : State) : State :=
  (p.1 + q.1, fun j ↦ if j < p.1 then p.2 j else q.2 (j-p.1))

theorem measurable_appendState : Measurable (fun p : State × State ↦ appendState p.1 p.2) := by
  let f (p : ℕ × ((ℕ → ℂ) × State)) := appendState (p.1,p.2.1) p.2.2
  have hf : Measurable f := by
    apply measurable_from_prod_countable_right
    intro n
    apply Measurable.prodMk
    · exact measurable_const.add (measurable_fst.comp measurable_snd)
    · apply Measurable.of_eval
      intro j
      change Measurable (fun p : (ℕ → ℂ) × State ↦ if j < n then p.1 j else p.2.2 (j-n))
      by_cases h : j < n
      · simp only [ite_eq_left h]
        exact (measurable_fst : Measurable (Prod.fst : (ℕ → ℂ) × State → ℕ → ℂ)).eval
      · simp only [ite_eq_right h]
        exact (measurable_snd.comp
          (measurable_snd : Measurable (Prod.snd : (ℕ → ℂ) × State → State))).eval

  exact hf.comp (MeasurableEquiv.prodAssoc : (State × State) ≃ᵐ ℕ × ((ℕ → ℂ) × State)).measurable

theorem measure_configuration_appendState (p q : State) :
    (configuration (appendState p q)).measure = (configuration p).measure + (configuration q).measure := by
  rw [measure_configuration,measure_configuration,measure_configuration]
  change (∑ j ∈ Finset.range (p.1+q.1),
    Measure.dirac (if j < p.1 then p.2 j else q.2 (j-p.1))) = _
  rw [Finset.sum_range_add]
  congr 1
  · apply Finset.sum_congr rfl
    intro j hj
    rw [ite_eq_left (Finset.mem_range.mp hj)]
  · apply Finset.sum_congr rfl
    intro j _
    rw [ite_eq_right (Nat.not_lt_of_ge (Nat.le_add_right _ _)),Nat.add_sub_cancel_left]

end NHBandPoisson.FinitePlanarPoisson
