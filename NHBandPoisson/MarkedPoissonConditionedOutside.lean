module

public import NHBandPoisson.MarkedPoissonConditionedWindows
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable

/-! Conditioning on the count within a bounded window leaves the
entire marked process outside the window independent and unchanged. -/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Metric
open scoped Topology ENNReal CompactlySupported

namespace NHBandPoisson.MarkedPoissonSample

open LocallyFiniteBorelObservation

def outsideObservation (B : Set ℂ) (x : State) : MarkedVagueSpectrum :=
  ⟨(atoms x).restrict ((fun q : OrientedBarycenterPoint ↦ q.2.1) ⁻¹' Bᶜ),inferInstance⟩

def outsideWindow (B : Set ℂ) (n : ℕ) : Set ℂ := Bᶜ∩ball (0:ℂ) n

theorem measurableSet_outsideWindow {B : Set ℂ} (hB : MeasurableSet B) (n : ℕ) :
    MeasurableSet (outsideWindow B n) := hB.compl.inter measurableSet_ball

theorem isBounded_outsideWindow (B : Set ℂ) (n : ℕ) : Bornology.IsBounded (outsideWindow B n) :=
  isBounded_ball.subset inter_subset_right

def outsideWindowObservation (B : Set ℂ) (n : ℕ) (x : State) : MarkedVagueSpectrum :=
  finite (boundedWindowObservation (outsideWindow B n) (isBounded_outsideWindow B n) x)

theorem measurable_outsideWindowObservation {B : Set ℂ} (hB : MeasurableSet B) (n : ℕ) :
    Measurable (outsideWindowObservation B n) :=
  continuous_finiteOrientedObservation.measurable.comp
    (measurable_boundedWindowObservation (measurableSet_outsideWindow hB n) (isBounded_outsideWindow B n))

theorem tendsto_outsideWindowObservation {B : Set ℂ} (hB : MeasurableSet B) (x : State) :
    Tendsto (fun n ↦ outsideWindowObservation B n x) atTop (𝓝 (outsideObservation B x)) := by
  apply tendsto_iff_testIntegral.mpr
  intro f
  obtain ⟨k,hk⟩ := exists_nat_spectral_bound_on_tsupport f
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop k] with n hn
  let C := (fun q : OrientedBarycenterPoint ↦ q.2.1) ⁻¹' Bᶜ
  let D := (fun q : OrientedBarycenterPoint ↦ q.2.1) ⁻¹' outsideWindow B n
  have hC : MeasurableSet C := (measurable_fst.comp measurable_snd) hB.compl
  have hD : MeasurableSet D := (measurable_fst.comp measurable_snd) (measurableSet_outsideWindow hB n)
  change (∫ q,f q ∂(atoms x).restrict C)=
    ∫ q,f q ∂((boundedWindowObservation (outsideWindow B n) (isBounded_outsideWindow B n) x).finiteMeasure:
      Measure OrientedBarycenterPoint)
  rw [measure_boundedWindowObservation x (measurableSet_outsideWindow hB n) (isBounded_outsideWindow B n)]
  change (∫ q,f q ∂(atoms x).restrict C)=∫ q,f q ∂(atoms x).restrict D
  rw [← integral_indicator hC,← integral_indicator hD]
  apply integral_congr_ae
  exact ae_of_all _ fun q ↦ by
    by_cases hc : q∈C
    · by_cases hd : q∈D
      · rw [indicator_of_mem hc,indicator_of_mem hd]
      · have hOut : q.2.1∉ball (0:ℂ) n := fun h ↦ hd ⟨hc,h⟩
        have hNorm : (n:ℝ)≤‖q.2.1‖ := by simpa [mem_ball,dist_zero_right,not_lt] using hOut
        have hkn : (k:ℝ)≤n := by exact_mod_cast hn
        rw [indicator_of_mem hc,indicator_of_notMem hd,hk q.1 q.2.1 q.2.2 (hkn.trans hNorm)]
    · have hd : q∉D := fun hd ↦ hc hd.1
      rw [indicator_of_notMem hc,indicator_of_notMem hd]

theorem measurable_outsideObservation {B : Set ℂ} (hB : MeasurableSet B) :
    Measurable (outsideObservation B) :=
  measurable_of_tendsto_metrizable (fun n ↦ measurable_outsideWindowObservation hB n)
    (tendsto_pi_nhds.mpr (tendsto_outsideWindowObservation hB))

set_option maxHeartbeats 1300000 in
theorem map_cond_law_insideOutsideObservation_eq_prod {B : Set ℂ}
    (hB : MeasurableSet B) (hBb : Bornology.IsBounded B) (hArea : 0<volume.real B) (m : ℕ) :
    (cond law (poissonSpectralCountEvent B m)).map
        (fun x ↦ (boundedWindowObservation B hBb x,outsideObservation B x))=
      (boundedWindowBarycenterFixedCountLaw B hBb m:Measure BarycenterObservation).prod
        (law.map (outsideObservation B)) := by
  let E := poissonSpectralCountEvent B m
  let ν := cond law E
  have hPos : 0<law.real E := by
    change 0<law.real {x | spectralWindowCount B x=m}
    rw [real_spectralWindowCountEvent hB hBb m]
    exact poissonMeasure_real_singleton_pos m (by exact hArea)
  have : IsProbabilityMeasure ν := cond_isProbabilityMeasure
    (fun hZero ↦ hPos.ne' (by rw [measureReal_def,hZero,ENNReal.toReal_zero]))
  let Q := boundedWindowBarycenterFixedCountLaw B hBb m
  let F := boundedWindowObservation B hBb
  let G n := outsideWindowObservation B n
  let H := outsideObservation B
  have hF : Measurable F := measurable_boundedWindowObservation hB hBb
  have hG n : Measurable (G n) := measurable_outsideWindowObservation hB n
  have hH : Measurable H := measurable_outsideObservation hB
  let P n := observationLaw ν (hF.prodMk (hG n))
  let R n := observationLaw law (hG n)
  let P₀ := observationLaw ν (hF.prodMk hH)
  let R₀ := observationLaw law hH
  have hEq (n : ℕ) : P n=Q.prod (R n) := by
    let D := outsideWindow B n
    have hD : MeasurableSet D := measurableSet_outsideWindow hB n
    have hDb : Bornology.IsBounded D := isBounded_outsideWindow B n
    have hDis : volume (B∩D)=0 := by
      rw [show D=Bᶜ∩ball (0:ℂ) n from rfl,← inter_assoc,inter_compl_self,empty_inter,measure_empty]
    let A (x : State) := (F x,boundedWindowObservation D hDb x)
    let Ψ : BarycenterObservation×BarycenterObservation→BarycenterObservation×MarkedVagueSpectrum :=
      Prod.map id finite
    have hA : Measurable A := hF.prodMk (measurable_boundedWindowObservation hD hDb)
    have hΨ : Measurable Ψ := measurable_id.prodMap continuous_finiteOrientedObservation.measurable
    apply ProbabilityMeasure.toMeasure_injective
    change ν.map (Ψ ∘ A)=(Q:Measure BarycenterObservation).prod
      (law.map (fun x ↦ finite (boundedWindowObservation D hDb x)))
    rw [← Measure.map_map hΨ hA,
      show ν.map A=(Q:Measure BarycenterObservation).prod
        (boundedWindowBarycenterPoissonObservationLaw D hDb:Measure BarycenterObservation) from
          map_cond_law_boundedWindowObservationPair_of_areaDisjoint hB hD hBb hDb hArea hDis m,
      ← Measure.map_prod_map _ _ measurable_id continuous_finiteOrientedObservation.measurable,Measure.map_id]
    congr 1
    change (boundedWindowBarycenterPoissonObservationLaw D hDb:Measure BarycenterObservation).map finite=
      law.map (finite ∘ boundedWindowObservation D hDb)
    rw [← Measure.map_map continuous_finiteOrientedObservation.measurable (measurable_boundedWindowObservation hD hDb)]
    exact congrArg (fun M : Measure BarycenterObservation ↦ M.map finite)
      (congrArg ProbabilityMeasure.toMeasure (boundedWindowObservationLaw_eq hD hDb).symm)
  have hPLim : Tendsto P atTop (𝓝 P₀) :=
    tendsto_observationLaw_of_ae_tendsto ν (fun n ↦ hF.prodMk (hG n)) (hF.prodMk hH)
      (ae_of_all _ fun x ↦ tendsto_const_nhds.prodMk_nhds (tendsto_outsideWindowObservation hB x))
  have hRLim : Tendsto R atTop (𝓝 R₀) :=
    tendsto_observationLaw_of_ae_tendsto law hG hH (ae_of_all _ (tendsto_outsideWindowObservation hB))
  have : SecondCountableTopology BarycenterObservation := inferInstance
  have : SecondCountableTopology MarkedVagueSpectrum := inferInstance
  have : TopologicalSpace.PseudoMetrizableSpace BarycenterObservation := inferInstance
  have : TopologicalSpace.PseudoMetrizableSpace MarkedVagueSpectrum := inferInstance
  have : TopologicalSpace.PseudoMetrizableSpace (BarycenterObservation×MarkedVagueSpectrum) :=
    TopologicalSpace.pseudoMetrizableSpace_prod
  have hQLim : Tendsto (fun n ↦ Q.prod (R n)) atTop (𝓝 (Q.prod R₀)) :=
    ProbabilityMeasure.continuous_prod.continuousAt.tendsto.comp (tendsto_const_nhds.prodMk_nhds hRLim)
  have he : P₀=Q.prod R₀ := tendsto_nhds_unique hPLim (hQLim.congr (fun n ↦ (hEq n).symm))
  exact congrArg ProbabilityMeasure.toMeasure he

end NHBandPoisson.MarkedPoissonSample
