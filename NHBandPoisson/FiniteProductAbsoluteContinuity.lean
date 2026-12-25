module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Prod

/-! Absolute continuity of finite products follows by splitting off
one coordinate and transporting the two-factor result. -/

@[expose] public section

namespace NHBandPoisson

open MeasureTheory MeasureTheory.Measure

private theorem absolutelyContinuous_pi_fin {n : ℕ} {X : Fin n → Type*}
    [∀ i, MeasurableSpace (X i)] (μ ν : ∀ i, Measure (X i))
    [∀ i, SigmaFinite (μ i)] [∀ i, SigmaFinite (ν i)] (h : ∀ i, μ i ≪ ν i) :
    Measure.pi μ ≪ Measure.pi ν := by
  induction n with
  | zero => rw [Measure.pi_of_empty, Measure.pi_of_empty]
  | succ n ih =>
    let e := (MeasurableEquiv.piFinSuccAbove X 0).symm
    have hν := (measurePreserving_piFinSuccAbove ν 0).symm _
    have hμ := (measurePreserving_piFinSuccAbove μ 0).symm _
    rw [← hμ.map_eq, ← hν.map_eq]
    exact e.measurableEmbedding.absolutelyContinuous_map ((h 0).prod
      (ih (fun i ↦ μ (Fin.succ i)) (fun i ↦ ν (Fin.succ i)) (fun i ↦ h (Fin.succ i))))

theorem absolutelyContinuous_pi_fintype {I : Type*} [Fintype I] {X : I → Type*}
    [∀ i, MeasurableSpace (X i)] (μ ν : ∀ i, Measure (X i))
    [∀ i, SigmaFinite (μ i)] [∀ i, SigmaFinite (ν i)] (h : ∀ i, μ i ≪ ν i) :
    Measure.pi μ ≪ Measure.pi ν := by
  let e := (Fintype.equivFin I).symm
  let E := MeasurableEquiv.piCongrLeft X e
  have hμ := measurePreserving_piCongrLeft μ e
  have hν := measurePreserving_piCongrLeft ν e
  rw [← hμ.map_eq, ← hν.map_eq]
  exact E.measurableEmbedding.absolutelyContinuous_map
    (absolutelyContinuous_pi_fin _ _ (fun i ↦ h (e i)))

end NHBandPoisson
