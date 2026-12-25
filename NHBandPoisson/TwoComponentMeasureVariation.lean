module

public import Mathlib.MeasureTheory.Measure.Real

/-! If one component grows and a second shrinks by the same mass,
their change in every event probability is bounded by that mass. -/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace NHBandPoisson

theorem abs_real_add_sub_add_le_of_opposite_measure_le {Y : Type*} [MeasurableSpace Y]
    {A A' B B' : Measure Y} [IsFiniteMeasure A] [IsFiniteMeasure A']
    [IsFiniteMeasure B] [IsFiniteMeasure B'] (hA : A ≤ A') (hB : B' ≤ B)
    (hMass : (A+B).real univ = (A'+B').real univ) {S : Set Y} (hS : MeasurableSet S) :
    |(A+B).real S-(A'+B').real S| ≤ A'.real univ-A.real univ := by
  have hAl (T : Set Y) : A.real T ≤ A'.real T :=
    ENNReal.toReal_mono (measure_ne_top _ _) (hA T)
  have hBl (T : Set Y) : B'.real T ≤ B.real T :=
    ENNReal.toReal_mono (measure_ne_top _ _) (hB T)
  have hAc := hAl Sᶜ
  have hBc := hBl Sᶜ
  rw [measureReal_compl hS,measureReal_compl hS] at hAc hBc
  rw [measureReal_add_apply,measureReal_add_apply] at hMass ⊢
  exact abs_le.mpr ⟨by linarith [hAl S,hBl S],by linarith [hAl S,hBl S]⟩

end NHBandPoisson
