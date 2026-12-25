module

public import NHBandPoisson.PlanarVagueWindowContinuity
public import Mathlib.MeasureTheory.Measure.GiryMonad

/-! Evaluation on a bounded Borel set is measurable for the vague
configuration space. -/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace NHBandPoisson.PlanarVagueMeasure

theorem measurable_restrict_compact {K : Set ℂ} (hK : IsCompact K) :
    Measurable (fun p : PlanarVagueMeasure ↦ p.measure.restrict K) := by
  let : ∀ p : PlanarVagueMeasure, IsFiniteMeasure (p.measure.restrict K) := fun p ↦
    ⟨by rw [Measure.restrict_apply_univ]; exact hK.measure_lt_top⟩
  apply Measurable.measure_of_isPiSystem (borel_eq_generateFrom_isClosed (α:=ℂ)) isPiSystem_isClosed
  · intro S hS
    have hClosed : IsClosed S := hS
    have hCompact : IsCompact (S∩K) := hK.inter_left hClosed
    have he (p : PlanarVagueMeasure) : p.measure.restrict K S=ENNReal.ofReal (p.measure.real (S∩K)) := by
      rw [Measure.restrict_apply hClosed.measurableSet,measureReal_def,
        ENNReal.ofReal_toReal hCompact.measure_lt_top.ne]
    simp_rw [he]
    exact ENNReal.measurable_ofReal.comp (measurable_compactWindowMass hCompact)
  · have he (p : PlanarVagueMeasure) : p.measure.restrict K univ=ENNReal.ofReal (p.measure.real K) := by
      rw [Measure.restrict_apply_univ,measureReal_def,ENNReal.ofReal_toReal hK.measure_lt_top.ne]
    simp_rw [he]
    exact ENNReal.measurable_ofReal.comp (measurable_compactWindowMass hK)

theorem measurable_borelWindowMass {B : Set ℂ} (hB : MeasurableSet B)
    (hBb : Bornology.IsBounded B) : Measurable (fun p : PlanarVagueMeasure ↦ p.measure.real B) := by
  have hF := (Measure.measurable_coe hB).comp (measurable_restrict_compact hBb.isCompact_closure)
  have he (p : PlanarVagueMeasure) : (p.measure.restrict (closure B)) B=p.measure B := by
    rw [Measure.restrict_apply hB,inter_eq_left.mpr subset_closure]
  have h := hF.ennreal_toReal
  simp_rw [Function.comp_apply,he] at h
  exact h

end NHBandPoisson.PlanarVagueMeasure
