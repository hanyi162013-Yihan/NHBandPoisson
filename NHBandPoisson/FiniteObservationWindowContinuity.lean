module

public import NHBandPoisson.FiniteObservationLaplaceConvergence

/-! Evaluation of the mass of a continuity set in a finite measure is
continuous at every measure that gives its boundary zero mass. -/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set Topology
open scoped Topology NNReal ENNReal

namespace NHBandPoisson.FiniteBorelObservation

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
  [HasOuterApproxClosed X] [Nonempty X]

theorem continuousAt_windowMass {D : Set X} {q : FiniteBorelObservation X}
    (hD : (q.finiteMeasure:Measure X) (frontier D)=0) :
    ContinuousAt (fun p : FiniteBorelObservation X ↦ (p.finiteMeasure:Measure X).real D) q := by
  have ht := (isEmbedding_finiteMeasure (X:=X)).continuous.continuousAt (x:=q)
  change Tendsto (fun p : FiniteBorelObservation X ↦ p.finiteMeasure) (𝓝 q) (𝓝 q.finiteMeasure) at ht
  by_cases hq : q.finiteMeasure=0
  · have hM := NNReal.tendsto_coe.mpr ht.mass
    change Tendsto (fun p : FiniteBorelObservation X ↦ (p.finiteMeasure:Measure X).real univ)
      (𝓝 q) (𝓝 ((q.finiteMeasure:Measure X).real univ)) at hM
    change Tendsto (fun p : FiniteBorelObservation X ↦ (p.finiteMeasure:Measure X).real D)
      (𝓝 q) (𝓝 ((q.finiteMeasure:Measure X).real D))
    rw [hq] at hM ⊢
    simp only [FiniteMeasure.toMeasure_zero,measureReal_zero] at hM ⊢
    exact squeeze_zero (fun _ ↦ measureReal_nonneg) (fun p ↦ measureReal_mono (subset_univ D)) hM
  · have hN := FiniteMeasure.tendsto_normalize_of_tendsto ht hq
    have h0 : q.finiteMeasure.normalize (frontier D)=0 := by
      rw [FiniteMeasure.normalize_eq_of_nonzero _ hq]
      change q.finiteMeasure.mass⁻¹*((q.finiteMeasure:Measure X) (frontier D)).toNNReal=0
      simp [hD]
    have hNM := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto hN h0
    have hP := ht.mass.mul hNM
    have hLim : Tendsto (fun p : FiniteBorelObservation X ↦ p.finiteMeasure D) (𝓝 q) (𝓝 (q.finiteMeasure D)) := by
      rw [q.finiteMeasure.self_eq_mass_mul_normalize D]
      exact hP.congr fun p ↦ (p.finiteMeasure.self_eq_mass_mul_normalize D).symm
    exact NNReal.tendsto_coe.mpr hLim

end NHBandPoisson.FiniteBorelObservation
