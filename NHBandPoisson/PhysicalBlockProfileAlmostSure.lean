module

public import NHBandPoisson.PhysicalBlockProfileWeakLaw

/-! A full-sequence coupling realizes joint vague convergence of the
block profiles and the two scalar location observations almost surely. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory TopologicalSpace
open scoped Topology

namespace NHBandPoisson

def BulkPhysicalBlockProfileAlmostSure : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < 1 → ∀ W L : ℕ → ℕ,
    (∀ n, 1 ≤ W n) → (∀ n, 4 ≤ L n) → Tendsto (fun n ↦ W n * L n) atTop atTop →
    Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n * L n)) atTop (𝓝 0) →
    ∀ (z : ℕ → ℂ), (∀ n, z n ∈ bulk δ) →
      let s n := Real.sqrt (((W n * L n : ℕ) : ℝ) * bulkMeanDensityLimit (W n) (z n))
      ∃ P : Measure (WholeLocationCouplingSpace W L),
        P.map (fun p ↦ p.1.1) = MarkedPoissonSample.law ∧
          (∀ n, P.map (fun p ↦ p.2 n) = matrixLaw (W n) (L n)) ∧
          ∀ᵐ p ∂P, Tendsto (fun n ↦ periodicBlockProfileJointObservation (s n) (z n) (p.2 n))
            atTop (𝓝 (markedPoissonBlockProfileJointObservation p.1.1))

theorem bulkPhysicalBlockProfileAlmostSure_of_weakLaw
    (hWeak : BulkPhysicalBlockProfileWeakLaw) : BulkPhysicalBlockProfileAlmostSure := by
  intro δ hδ hδ' W L hW hL hN hScale z hz s
  exact exists_fullSequenceObservationCoupling_of_pseudometrizable
    (fun n ↦ matrixLaw (W n) (L n)) MarkedPoissonSample.law
    (fun n ↦ periodicBlockProfileJointObservation (s n) (z n))
    (fun n ↦ measurable_periodicBlockProfileJointObservation (s n) (z n))
    markedPoissonBlockProfileJointObservation measurable_markedPoissonBlockProfileJointObservation
    (hWeak δ hδ hδ' W L hW hL hN hScale z hz)

end NHBandPoisson
