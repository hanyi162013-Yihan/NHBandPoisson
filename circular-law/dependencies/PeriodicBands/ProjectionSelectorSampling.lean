module

public import PeriodicBands.FiniteFamilyBoundedComponents
public import PeriodicBands.SelectorPatternSampling

/-! # Original-law selector sampling with an independent bounded selected vector

The selected component is sampled as one bounded law. Its endpoint fair bit
has already been integrated out. Selectors and complementary samples form
independent outside data for the projection estimate.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2500000

abbrev ProjectionSelectorAux := Bool × ℝ

def projectionSelectorAuxMeasure (p : unitInterval) (ρ : Measure ℝ) : Measure ProjectionSelectorAux :=
  (bernoulliMeasure true false p).prod ρ

instance projectionSelectorAuxMeasure_probability (p : unitInterval) (ρ : Measure ℝ)
    [IsProbabilityMeasure ρ] : IsProbabilityMeasure (projectionSelectorAuxMeasure p ρ) := by
  unfold projectionSelectorAuxMeasure
  infer_instance

def directSelectedSample (z : ProjectionSelectorAux × ℝ) : ℝ := if z.1.1 then z.2 else z.1.2

theorem directSelectedSample_measurable : Measurable directSelectedSample := by
  exact Measurable.ite (measurableSet_eq_fun measurable_fst.fst measurable_const)
    measurable_snd measurable_fst.snd

theorem directSelectedSample_map (p : unitInterval) (ν ρ : Measure ℝ)
    [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ] :
    Measure.map directSelectedSample ((projectionSelectorAuxMeasure p ρ).prod ν) =
      (unitInterval.toNNReal p : ENNReal) • ν + (unitInterval.toNNReal (unitInterval.symm p) : ENNReal) • ρ := by
  have hReorder := ((MeasurePreserving.id (bernoulliMeasure true false p)).prod
    (Measure.measurePreserving_swap (μ := ρ) (ν := ν))).comp
      (measurePreserving_prodAssoc (bernoulliMeasure true false p) ρ ν)
  have hChoice : MeasurePreserving independentPairChoice
      ((bernoulliMeasure true false p).prod (ν.prod ρ))
      ((unitInterval.toNNReal p : ENNReal) • ν + (unitInterval.toNNReal (unitInterval.symm p) : ENNReal) • ρ) :=
    ⟨independentPairChoice_measurable, independentPairChoice_map ν ρ p⟩
  exact (hChoice.comp hReorder).map_eq

def projectionPatternSample {ι : Type*} (z : (ι → ProjectionSelectorAux) × (ι → ℝ)) : ι → ℝ :=
  fun i => directSelectedSample (z.1 i, z.2 i)

theorem projectionPatternSample_measurable {ι : Type*} : Measurable (projectionPatternSample (ι := ι)) := by
  apply measurable_pi_lambda
  intro i
  exact directSelectedSample_measurable.comp
    (((measurable_pi_apply i).comp measurable_fst).prodMk ((measurable_pi_apply i).comp measurable_snd))

theorem original_direct_selected_sampling (L : RealEntryLaw) (box : OriginalSelectorBox L)
    (p : unitInterval) (ρ : Measure ℝ) [IsProbabilityMeasure ρ]
    (hSample : MeasurePreserving independentSelectorSample
      ((selectorAuxMeasure p L.law[|Set.Icc box.ap box.bp] L.law[|Set.Icc box.an box.bn] ρ).prod
        (bernoulliMeasure true false fairChoiceParameter)) L.law) :
    MeasurePreserving directSelectedSample ((projectionSelectorAuxMeasure p ρ).prod box.selectedLaw) L.law := by
  letI := box.positive_probability
  letI := box.negative_probability
  refine ⟨directSelectedSample_measurable, ?_⟩
  rw [directSelectedSample_map]
  have h := hSample.map_eq
  rw [independentSelectorSample_map] at h
  exact h

theorem projectionPatternSample_measurePreserving {ι : Type*} [Fintype ι]
    (μ ν ρ : ι → Measure ℝ) (p : unitInterval)
    [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsProbabilityMeasure (ν i)] [∀ i, IsProbabilityMeasure (ρ i)]
    (hSample : ∀ i, MeasurePreserving directSelectedSample
      ((projectionSelectorAuxMeasure p (ρ i)).prod (ν i)) (μ i)) :
    MeasurePreserving (projectionPatternSample (ι := ι))
      ((Measure.pi (fun i => projectionSelectorAuxMeasure p (ρ i))).prod (Measure.pi ν)) (Measure.pi μ) := by
  have hPi := measurePreserving_pi
    (fun i => (projectionSelectorAuxMeasure p (ρ i)).prod (ν i)) μ hSample
  have hSplit := measurePreserving_arrowProdEquivProdArrow ProjectionSelectorAux ℝ ι
    (fun i => projectionSelectorAuxMeasure p (ρ i)) ν
  exact hPi.comp hSplit.symm

theorem projectionPattern_selector_measurePreserving {ι : Type*} [Fintype ι]
    (p : unitInterval) (ρ : ι → Measure ℝ) [∀ i, IsProbabilityMeasure (ρ i)] :
    MeasurePreserving (fun x : ι → ProjectionSelectorAux => fun i => (x i).1)
      (Measure.pi (fun i => projectionSelectorAuxMeasure p (ρ i))) (EllipticLaw.subsetSamplingMeasure p) :=
  measurePreserving_pi _ _ (fun _ => measurePreserving_fst)

end PeriodicBands
