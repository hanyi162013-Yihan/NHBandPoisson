module

public import NHBandPoisson.FiniteStateConcatenation

/-! A finite family of labeled configurations has a measurable
concatenation that adds the counting measures. -/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped BigOperators

namespace NHBandPoisson.FinitePlanarPoisson

def appendFinStates : {n : ℕ} → (Fin n → State) → State
  | 0, _ => (0,fun _ ↦ 0)
  | n+1, p => appendState (p 0) (appendFinStates (fun i : Fin n ↦ p i.succ))

theorem measurable_appendFinStates (n : ℕ) : Measurable (appendFinStates (n:=n)) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    let tail (p : Fin (n+1) → State) (i : Fin n) := p i.succ
    have hTail : Measurable tail := Measurable.of_eval fun i ↦ measurable_pi_apply i.succ
    exact measurable_appendState.comp ((measurable_pi_apply (0 : Fin (n+1))).prodMk (ih.comp hTail))

theorem measure_configuration_appendFinStates (n : ℕ) (p : Fin n → State) :
    (configuration (appendFinStates p)).measure=∑ i,(configuration (p i)).measure := by
  induction n with
  | zero => simp [appendFinStates,measure_configuration]
  | succ n ih =>
    rw [appendFinStates,measure_configuration_appendState,ih,Fin.sum_univ_succ]

def appendFamilyStates {I : Type*} [Fintype I] (p : I → State) : State :=
  appendFinStates (fun i : Fin (Fintype.card I) ↦ p ((Fintype.equivFin I).symm i))

theorem measurable_appendFamilyStates {I : Type*} [Fintype I] :
    Measurable (appendFamilyStates (I:=I)) :=
  (measurable_appendFinStates _).comp (Measurable.of_eval fun _ ↦ measurable_pi_apply _)

theorem measure_configuration_appendFamilyStates {I : Type*} [Fintype I] (p : I → State) :
    (configuration (appendFamilyStates p)).measure=∑ i,(configuration (p i)).measure := by
  rw [appendFamilyStates,measure_configuration_appendFinStates]
  exact (Fintype.equivFin I).symm.sum_comp (fun i ↦ (configuration (p i)).measure)

end NHBandPoisson.FinitePlanarPoisson
