module

public import NHBandPoisson.PlanarLaplaceLawIdentity
public import Mathlib.Topology.Maps.Proper.CompactlyGenerated

/-! A continuous proper change of location is continuous for
locally finite measures in the vague topology. -/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set Metric
open scoped Topology CompactlySupported BigOperators

namespace NHBandPoisson.PlanarVagueMeasure

theorem locallyFinite_map_of_proper {F : ℂ → ℂ} (hF : IsProperMap F) (p : PlanarVagueMeasure) :
    IsLocallyFiniteMeasure (p.measure.map F) := by
  constructor
  intro x
  refine ⟨closedBall x 1,closedBall_mem_nhds _ zero_lt_one,?_⟩
  rw [Measure.map_apply hF.continuous.measurable measurableSet_closedBall]
  exact (hF.isCompact_preimage (isCompact_closedBall _ _)).measure_lt_top

def mapProper {F : ℂ → ℂ} (hF : IsProperMap F) (p : PlanarVagueMeasure) : PlanarVagueMeasure :=
  ⟨p.measure.map F,locallyFinite_map_of_proper hF p⟩

def properMapVagueTest {F : ℂ → ℂ} (hF : IsProperMap F) (f : C_c(ℂ,ℝ)) : C_c(ℂ,ℝ) :=
  ⟨⟨f ∘ F,f.continuous.comp hF.continuous⟩,by
    apply (hF.isCompact_preimage f.hasCompactSupport).of_isClosed_subset isClosed_closure
    change closure (Function.support (fun z ↦ f (F z)))⊆F ⁻¹' tsupport (f:ℂ→ℝ)
    refine closure_minimal ?_ (isClosed_closure.preimage hF.continuous)
    intro z hz
    exact subset_closure (show F z∈Function.support (f:ℂ→ℝ) from hz)⟩

theorem testIntegral_mapProper {F : ℂ → ℂ} (hF : IsProperMap F) (f : C_c(ℂ,ℝ)) (p : PlanarVagueMeasure) :
    testIntegral f (mapProper hF p)=testIntegral (properMapVagueTest hF f) p :=
  integral_map hF.continuous.measurable.aemeasurable f.continuous.measurable.aestronglyMeasurable

theorem continuous_mapProper {F : ℂ → ℂ} (hF : IsProperMap F) : Continuous (mapProper hF) := by
  apply continuous_iff_testIntegral.mpr
  intro f
  rw [show testIntegral f ∘ mapProper hF = testIntegral (properMapVagueTest hF f) from
    funext (testIntegral_mapProper hF f)]
  exact continuous_testIntegral _

theorem mapProper_ofFinite {F : ℂ → ℂ} (hF : IsProperMap F) {I : Type*} [Fintype I] (x : I → ℂ) :
    mapProper hF (ofFinite x)=ofFinite (F ∘ x) := by
  apply ext_measure
  change (∑ j,Measure.dirac (x j)).map F=∑ j,Measure.dirac (F (x j))
  have h := hF.continuous.measurable
  rw [← Measure.mapₗ_apply_of_measurable h,map_sum]
  simp only [Measure.mapₗ_apply_of_measurable h,Measure.map_dirac' h]

end NHBandPoisson.PlanarVagueMeasure
