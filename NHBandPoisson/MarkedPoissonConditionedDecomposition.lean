module

public import NHBandPoisson.MarkedPoissonConditionedOutside

/-! Assemble the conditioned full-plane law by adding an independent
fixed-size sample inside the window to the unchanged outside sample. -/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped Topology ENNReal CompactlySupported

namespace NHBandPoisson.MarkedPoissonSample

open LocallyFiniteBorelObservation

def assembleInsideOutside (p : BarycenterObservation×MarkedVagueSpectrum) : MarkedVagueSpectrum := by
  refine ⟨(p.1.finiteMeasure:Measure OrientedBarycenterPoint)+p.2.measure,⟨?_⟩⟩
  intro z
  obtain ⟨U,hz,hU,hFin⟩ := p.2.measure.exists_isOpen_measure_lt_top z
  refine ⟨U,hU.mem_nhds hz,?_⟩
  rw [Measure.add_apply]
  exact ENNReal.add_lt_top.mpr ⟨measure_lt_top _ _,hFin⟩

theorem continuous_assembleInsideOutside : Continuous assembleInsideOutside := by
  apply continuous_iff_testIntegral.mpr
  intro f
  have hEq (p : BarycenterObservation×MarkedVagueSpectrum) :
      testIntegral f (assembleInsideOutside p)=testIntegral f (finite p.1)+testIntegral f p.2 := by
    change (∫ x,f x ∂((p.1.finiteMeasure:Measure OrientedBarycenterPoint)+p.2.measure))=_
    exact integral_add_measure f.integrable f.integrable
  change Continuous (fun p ↦ testIntegral f (assembleInsideOutside p))
  simp_rw [hEq]
  exact ((continuous_testIntegral f).comp (continuous_finiteOrientedObservation.comp continuous_fst)).add
    ((continuous_testIntegral f).comp continuous_snd)

theorem assembleInsideOutside_eq_configuration (x : State) {B : Set ℂ}
    (hB : MeasurableSet B) (hBb : Bornology.IsBounded B) :
    assembleInsideOutside (boundedWindowObservation B hBb x,outsideObservation B x)=configuration x := by
  let C := (fun p : OrientedBarycenterPoint ↦ p.2.1) ⁻¹' B
  have hC : MeasurableSet C := (measurable_fst.comp measurable_snd) hB
  apply ext_measure
  change ((boundedWindowObservation B hBb x).finiteMeasure:Measure OrientedBarycenterPoint)+
    (atoms x).restrict Cᶜ=atoms x
  rw [measure_boundedWindowObservation x hB hBb]
  exact Measure.restrict_add_restrict_compl hC

def wholePoissonOutsideLaw (B : Set ℂ) (hB : MeasurableSet B) : ProbabilityMeasure MarkedVagueSpectrum :=
  observationLaw law (measurable_outsideObservation hB)

theorem conditionedMarkedPoissonPairLaw_eq_assembled {B : Set ℂ}
    (hB : MeasurableSet B) (hBb : Bornology.IsBounded B) (hArea : 0<volume.real B) (m : ℕ) :
    conditionedObservationLaw law measurable_markedPoissonLocationPair (poissonSpectralCountEvent B m)=
      ((boundedWindowBarycenterFixedCountLaw B hBb m).prod (wholePoissonOutsideLaw B hB)).map
        (fun p ↦ (assembleInsideOutside p,assembleInsideOutside p)) := by
  let E := poissonSpectralCountEvent B m
  have hPos : 0<law.real E := by
    change 0<law.real {x | spectralWindowCount B x=m}
    rw [real_spectralWindowCountEvent hB hBb m]
    exact poissonMeasure_real_singleton_pos m (by exact hArea)
  have hNonzero : law E≠0 := fun hZero ↦ hPos.ne' (by rw [measureReal_def,hZero,ENNReal.toReal_zero])
  let F (x : State) := (boundedWindowObservation B hBb x,outsideObservation B x)
  let G (p : BarycenterObservation×MarkedVagueSpectrum) :=
    (assembleInsideOutside p,assembleInsideOutside p)
  have hF : Measurable F := (measurable_boundedWindowObservation hB hBb).prodMk (measurable_outsideObservation hB)
  have hG : Measurable G :=
    continuous_assembleInsideOutside.measurable.prodMk continuous_assembleInsideOutside.measurable
  have hEq : G ∘ F=markedPoissonLocationPair := by
    funext x
    change (assembleInsideOutside (F x),assembleInsideOutside (F x))=
      (configuration x,configuration x)
    rw [assembleInsideOutside_eq_configuration x hB hBb]
  apply ProbabilityMeasure.toMeasure_injective
  rw [conditionedObservationLaw_toMeasure_of_ne_zero law measurable_markedPoissonLocationPair hNonzero]
  change (cond law E).map markedPoissonLocationPair=
    ((boundedWindowBarycenterFixedCountLaw B hBb m:Measure BarycenterObservation).prod
      (law.map (outsideObservation B))).map G
  rw [← hEq,← Measure.map_map hG hF,map_cond_law_insideOutsideObservation_eq_prod hB hBb hArea m]

end NHBandPoisson.MarkedPoissonSample
