module

public import NHBandPoisson.CriticalRingMesoscopicCircleReadout
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap

/-! Taking logarithms of positive continuous paths is measurable,
and commutes with translations of their periodic time domain. -/

@[expose] public noncomputable section

open Function MeasureTheory Set
open scoped Topology

namespace NHBandPoisson

variable {X : Type*} [TopologicalSpace X]

def positiveContinuousPathLog (f : C(X, ℝ)) : C(X, ℝ) := by
  classical
  exact if h : ∀ t, 0 < f t then
    ⟨Real.log ∘ f,continuous_iff_continuousAt.mpr fun t ↦
      (Real.continuousAt_log (h t).ne').comp f.continuous.continuousAt⟩ else 0

theorem positiveContinuousPathLog_apply_of_pos (f : C(X, ℝ)) (h : ∀ t, 0 < f t) (t : X) :
    positiveContinuousPathLog f t = Real.log (f t) := by
  unfold positiveContinuousPathLog
  rw [dite_eq_left h]
  rfl

theorem positiveContinuousPathLog_eq_zero_of_not_pos (f : C(X, ℝ)) (h : ¬ ∀ t, 0 < f t) :
    positiveContinuousPathLog f = 0 := by
  unfold positiveContinuousPathLog
  rw [dite_eq_right h]

theorem isOpen_positiveContinuousPaths [CompactSpace X] :
    IsOpen {f : C(X, ℝ) | ∀ t, 0 < f t} := by
  have he : {f : C(X, ℝ) | ∀ t, 0 < f t} = {f : C(X, ℝ) | range f ⊆ Ioi (0:ℝ)} := by
    ext f
    change (∀ t, 0 < f t) ↔ range f ⊆ Ioi (0:ℝ)
    constructor
    · intro hf x hx
      obtain ⟨t,ht⟩ := hx
      rw [← ht]
      exact hf t
    · intro hf t
      exact hf ⟨t,rfl⟩
  rw [he]
  exact ContinuousMap.isOpen_setOfPred_range_subset isOpen_Ioi

theorem measurable_positiveContinuousPathLog [CompactSpace X] [LocallyCompactSpace X] [SecondCountableTopology X] :
    Measurable (positiveContinuousPathLog : C(X, ℝ) → C(X, ℝ)) := by
  classical
  apply ContinuousMap.measurable_iff_eval.mpr
  intro t
  have hC : MeasurableSet {f : C(X, ℝ) | ∀ s, 0 < f s} :=
    isOpen_positiveContinuousPaths.measurableSet
  have hPt : (fun f : C(X, ℝ) ↦ positiveContinuousPathLog f t) =
      fun f ↦ if ∀ s, 0 < f s then Real.log (f t) else 0 := by
    funext f
    by_cases h : ∀ s, 0 < f s
    · rw [ite_eq_left h,positiveContinuousPathLog_apply_of_pos _ h]
    · rw [ite_eq_right h,positiveContinuousPathLog_eq_zero_of_not_pos _ h]
      rfl
  rw [hPt]
  exact Measurable.ite hC (Real.measurable_log.comp (ContinuousMap.measurable_eval t)) measurable_const

theorem positiveContinuousPathLog_circleMassTranslate (u : UnitAddCircle) (f : C(UnitAddCircle, ℝ)) :
    positiveContinuousPathLog (circleMassTranslate u f) =
      circleMassTranslate u (positiveContinuousPathLog f) := by
  have hPos : (∀ t, 0 < circleMassTranslate u f t) ↔ ∀ t, 0 < f t := by
    constructor
    · intro h t
      have ht := h (t-u)
      change 0 < f (t-u+u) at ht
      rwa [sub_add_cancel] at ht
    · intro h t
      exact h (t+u)
  by_cases hf : ∀ t, 0 < f t
  · ext t
    rw [positiveContinuousPathLog_apply_of_pos _ (hPos.mpr hf)]
    change Real.log (f (t+u)) = positiveContinuousPathLog f (t+u)
    rw [positiveContinuousPathLog_apply_of_pos _ hf]
  · rw [positiveContinuousPathLog_eq_zero_of_not_pos _ (mt hPos.mp hf),positiveContinuousPathLog_eq_zero_of_not_pos _ hf]
    rfl

end NHBandPoisson
