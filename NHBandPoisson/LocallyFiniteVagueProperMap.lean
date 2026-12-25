module

public import NHBandPoisson.LocallyFiniteObservation
public import Mathlib.Topology.Maps.Proper.CompactlyGenerated

/-! Proper continuous maps preserve local finiteness and act
continuously on vague observations. -/

@[expose] public section

noncomputable section

open MeasureTheory Set Function Topology
open scoped CompactlySupported

namespace NHBandPoisson.LocallyFiniteBorelObservation

variable {X Y : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
  [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y] [LocallyCompactSpace Y] [T2Space Y]
  {F : X → Y}

def mapProper (hF : IsProperMap F) (p : LocallyFiniteBorelObservation X) : LocallyFiniteBorelObservation Y :=
  ⟨p.measure.map F, by
    constructor
    intro y
    obtain ⟨K, hK, hy⟩ := exists_compact_mem_nhds y
    refine ⟨K, hy, ?_⟩
    rw [Measure.map_apply hF.continuous.measurable hK.isClosed.measurableSet]
    exact (hF.isCompact_preimage hK).measure_lt_top⟩

private def properPullback (hF : IsProperMap F) (f : C_c(Y, ℝ)) : C_c(X, ℝ) :=
  ⟨⟨f ∘ F, f.continuous.comp hF.continuous⟩, by
    apply (hF.isCompact_preimage f.hasCompactSupport).of_isClosed_subset isClosed_closure
    exact closure_minimal (fun _ hx ↦ subset_closure hx) (isClosed_closure.preimage hF.continuous)⟩

theorem continuous_mapProper (hF : IsProperMap F) : Continuous (mapProper hF) := by
  apply continuous_iff_testIntegral.mpr
  intro f
  have he (p : LocallyFiniteBorelObservation X) :
      testIntegral f (mapProper hF p) = testIntegral (properPullback hF f) p :=
    integral_map hF.continuous.measurable.aemeasurable f.continuous.measurable.aestronglyMeasurable
  rw [show testIntegral f ∘ mapProper hF = testIntegral (properPullback hF f) from funext he]
  exact continuous_testIntegral _

theorem mapProper_finite_ofAtoms (hF : IsProperMap F) {I : Type*} (S : Finset I) (p : I → X) :
    mapProper hF (finite (FiniteBorelObservation.ofAtoms S p)) =
      finite (FiniteBorelObservation.ofAtoms S (F ∘ p)) := by
  apply ext_measure
  change (∑ i ∈ S, Measure.dirac (p i)).map F = ∑ i ∈ S, Measure.dirac (F (p i))
  have h := hF.continuous.measurable
  rw [← Measure.mapₗ_apply_of_measurable h, map_sum]
  simp only [Measure.mapₗ_apply_of_measurable h, Measure.map_dirac' h]

end NHBandPoisson.LocallyFiniteBorelObservation
