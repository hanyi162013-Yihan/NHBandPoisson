module

public import NHBandPoisson.PlanarPoissonIndependentConfigurations
public import NHBandPoisson.ExactObservationCoupling

/-! A single planar sample and independent finite samples can be
coupled to give exactly the same configurations in prescribed
bounded windows with pairwise null intersections. -/

@[expose] public section

noncomputable section

open Function Filter MeasureTheory Metric Set
open scoped Topology ENNReal

namespace NHBandPoisson.PlanarPoissonSample

open FinitePlanarPoisson (stateLaw windowLaw boundedWindow_volume_lt_top)

set_option maxHeartbeats 14000000 in
theorem exists_independentPoissonRestrictionCoupling {I : Type*} [Fintype I]
    (D : I → Set ℂ) (hD : ∀ i, MeasurableSet (D i)) (hB : ∀ i, Bornology.IsBounded (D i))
    (hArea : ∀ i j, i ≠ j → volume (D i ∩ D j) = 0) :
    let ν := Measure.pi (fun i ↦ stateLaw ((volume : Measure ℂ).restrict (D i)))
    ∃ P : Measure (State × (I → FinitePlanarPoisson.State)),
      P.map Prod.fst = law ∧ P.map Prod.snd = ν ∧
      ∀ᵐ p ∂P, ∀ i, (FinitePlanarPoisson.configuration (p.2 i)).measure = (atoms p.1).restrict (D i) := by
  intro ν
  let σ i := (volume : Measure ℂ).restrict (D i)
  letI (i : I) : IsFiniteMeasure (σ i) := ⟨by
    change (volume.restrict (D i)) univ < ∞
    rw [Measure.restrict_apply_univ]
    exact boundedWindow_volume_lt_top (hB i)⟩
  let U (p : State) (i : I) := restrictedConfiguration (D i) p
  let V (q : I → FinitePlanarPoisson.State) (i : I) := FinitePlanarPoisson.configuration (q i)
  have hU : Measurable U := measurable_pi_iff.mpr fun i ↦ measurable_restrictedConfiguration (hD i) (hB i)
  have hV : Measurable V := measurable_pi_iff.mpr fun i ↦
    FinitePlanarPoisson.continuous_configuration.measurable.comp (measurable_pi_apply i)
  have hMap : law.map U = ν.map V := by
    rw [map_law_restrictedConfigurations_eq_pi_of_areaDisjoint D hD hB
      (fun i j hij ↦ hArea i j hij)]
    change Measure.pi (fun i ↦ (windowLaw (D i) (hB i) : Measure PlanarVagueMeasure)) =
      (Measure.pi (fun i ↦ stateLaw (σ i))).map V
    rw [Measure.pi_map_pi (fun _ ↦ FinitePlanarPoisson.continuous_configuration.measurable.aemeasurable)]
    rfl
  haveI : IsProbabilityMeasure ν := Measure.pi.instIsProbabilityMeasure _
  obtain ⟨P,hS,hT,hCfg⟩ := exists_exactObservationCoupling law ν hU hV hMap
  refine ⟨P,hS,hT,?_⟩
  filter_upwards [hCfg] with p hp
  intro i
  exact congrArg (fun z : I → PlanarVagueMeasure ↦ (z i).measure) hp.symm

end NHBandPoisson.PlanarPoissonSample
