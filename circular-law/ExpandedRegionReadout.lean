module

public import CrossoverCountInterpolation
public import NHBandPoisson.ExpandedCountProjectionLaw

/-! The joint count law on overlapping windows is the count readout
of the proportional planar Poisson process at each positive intensity. -/

@[expose] public noncomputable section

open MeasureTheory Set

namespace NHBandPoisson

theorem expandedPoissonRegionLaw_eq_readout {I : Type} [Fintype I] (p : Ioi (0:ℝ))
    {B : I → Set ℂ} (hB : ∀ i, MeasurableSet (B i)) (hb : ∀ i, Bornology.IsBounded (B i)) :
    expandedPoissonRegionLaw p B =
      (crossoverCountReadoutLaw (proportionalPlanarPoissonLaw p) B hB : Measure (I → ℕ)) :=
  expandedPoissonRegionLaw_eq_map p hB hb

end NHBandPoisson
