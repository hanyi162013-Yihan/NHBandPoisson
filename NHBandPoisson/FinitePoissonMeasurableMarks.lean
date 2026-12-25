module

public import NHBandPoisson.PlanarPoissonIndependentImages

/-! A finite Poisson configuration can be pushed to any measurable
space by applying the map to its independent locations. -/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Function
open scoped ENNReal BigOperators

namespace NHBandPoisson.FinitePlanarPoisson

variable {X : Type*} [MeasurableSpace X]

def prefixCountingMeasure (p : ℕ × (ℕ → X)) : Measure X :=
  ∑ j∈Finset.range p.1,Measure.dirac (p.2 j)

theorem measurable_prefixCountingMeasure : Measurable (prefixCountingMeasure (X:=X)) := by
  apply Measure.measurable_of_measurable_coe
  intro B hB
  apply measurable_from_prod_countable_right
  intro n
  simp_rw [prefixCountingMeasure,Measure.finsetSum_apply,Measure.dirac_apply' _ hB]
  exact Finset.measurable_fun_sum _ fun j _ ↦ (measurable_const.indicator hB).comp (measurable_pi_apply j)

theorem map_prefixCountingMeasure {T : ℂ → X} (hT : Measurable T) (p : State) :
    (configuration p).measure.map T=prefixCountingMeasure (p.1,T ∘ p.2) := by
  rw [measure_configuration,← Measure.mapₗ_apply_of_measurable hT,map_sum]
  simp only [Measure.mapₗ_apply_of_measurable hT,Measure.map_dirac' hT,prefixCountingMeasure,comp_apply]

theorem map_countingMeasureLaw_eq_markedPrefix
    (σ : Measure ℂ) [IsFiniteMeasure σ] {T : ℂ → X} (hT : Measurable T) :
    (countingMeasureLaw σ).map (Measure.map T)=
      ((poissonMeasure (rate σ)).prod (Measure.infinitePi (fun _ : ℕ ↦ (positions σ).map T))).map
        prefixCountingMeasure := by
  let g (q : ℕ → ℂ) := T ∘ q
  let G (p : State) := (p.1,g p.2)
  have hg : Measurable g := Measurable.of_eval fun j ↦ hT.comp (measurable_pi_apply j)
  have hG : Measurable G := measurable_fst.prodMk (hg.comp measurable_snd)
  have hGmap : (stateLaw σ).map G=
      (poissonMeasure (rate σ)).prod (Measure.infinitePi (fun _ : ℕ ↦ (positions σ).map T)) := by
    unfold stateLaw
    change ((poissonMeasure (rate σ)).prod (Measure.infinitePi (fun _ : ℕ ↦ positions σ))).map
      (Prod.map id g)=_
    rw [← Measure.map_prod_map _ _ measurable_id hg,Measure.map_id]
    congr 1
    exact Measure.infinitePi_map_pi (fun _ : ℕ ↦ positions σ) (fun _ ↦ hT)
  have hCfg : Measurable (PlanarVagueMeasure.measure ∘ configuration) :=
    PlanarVagueMeasure.measurable_measure.comp continuous_configuration.measurable
  have hEq : Measure.map T ∘ (PlanarVagueMeasure.measure ∘ configuration)=prefixCountingMeasure ∘ G :=
    funext (map_prefixCountingMeasure hT)
  rw [countingMeasureLaw,Measure.map_map (Measure.measurable_map T hT) hCfg,hEq,
    ← Measure.map_map measurable_prefixCountingMeasure hG,hGmap]

end NHBandPoisson.FinitePlanarPoisson
