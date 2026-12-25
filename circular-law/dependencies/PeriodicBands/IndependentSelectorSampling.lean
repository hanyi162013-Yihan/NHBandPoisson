module

public import PeriodicBands.IndependentMixtureChoice
public import PeriodicBands.FairProductSmallBall

/-! # The original mixture sampled with a separately exposed fair bit

All selector and endpoint variables are auxiliary independent samples.
Their output has exactly the specified original mixture law. The fair bit
is the final independent factor, permitting the conditional antichain bound.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

abbrev SelectorAux := Bool × ((ℝ × ℝ) × ℝ)

def selectorAuxMeasure (p : unitInterval) (νpos νneg ρ : Measure ℝ) : Measure SelectorAux :=
  (bernoulliMeasure true false p).prod ((νpos.prod νneg).prod ρ)

instance selectorAuxMeasure_probability (p : unitInterval) (νpos νneg ρ : Measure ℝ)
    [IsProbabilityMeasure νpos] [IsProbabilityMeasure νneg] [IsProbabilityMeasure ρ] :
    IsProbabilityMeasure (selectorAuxMeasure p νpos νneg ρ) := by
  unfold selectorAuxMeasure
  infer_instance

def independentSelectorSample (x : SelectorAux × Bool) : ℝ :=
  if x.1.1 then (if x.2 then x.1.2.1.1 else x.1.2.1.2) else x.1.2.2

theorem independentSelectorSample_measurable : Measurable independentSelectorSample := by
  apply Measurable.ite (measurableSet_eq_fun measurable_fst.fst measurable_const)
  · exact Measurable.ite (measurableSet_eq_fun measurable_snd measurable_const)
      measurable_fst.snd.fst.fst measurable_fst.snd.fst.snd
  · exact measurable_fst.snd.snd

theorem selector_sample_regroup (p : unitInterval) (νpos νneg ρ : Measure ℝ)
    [IsProbabilityMeasure νpos] [IsProbabilityMeasure νneg] [IsProbabilityMeasure ρ] :
    MeasurePreserving (fun x : SelectorAux × Bool => (x.1.1, ((x.2, x.1.2.1), x.1.2.2)))
      ((selectorAuxMeasure p νpos νneg ρ).prod (bernoulliMeasure true false fairChoiceParameter))
      ((bernoulliMeasure true false p).prod
        (((bernoulliMeasure true false fairChoiceParameter).prod (νpos.prod νneg)).prod ρ)) := by
  have hAssoc := measurePreserving_prodAssoc (bernoulliMeasure true false p)
    ((νpos.prod νneg).prod ρ) (bernoulliMeasure true false fairChoiceParameter)
  have hInner := (measurePreserving_prodAssoc (bernoulliMeasure true false fairChoiceParameter)
    (νpos.prod νneg) ρ).symm.comp
      (Measure.measurePreserving_swap (μ := (νpos.prod νneg).prod ρ)
        (ν := bernoulliMeasure true false fairChoiceParameter))
  have h := ((MeasurePreserving.id (bernoulliMeasure true false p)).prod hInner).comp hAssoc
  convert h using 1
  · funext x
    rfl
  · rfl

theorem independentSelectorSample_map (p : unitInterval) (νpos νneg ρ : Measure ℝ)
    [IsProbabilityMeasure νpos] [IsProbabilityMeasure νneg] [IsProbabilityMeasure ρ] :
    Measure.map independentSelectorSample
      ((selectorAuxMeasure p νpos νneg ρ).prod (bernoulliMeasure true false fairChoiceParameter)) =
      (unitInterval.toNNReal p : ENNReal) • fairComponentMixture νpos νneg +
        (unitInterval.toNNReal (unitInterval.symm p) : ENNReal) • ρ := by
  have hFair : MeasurePreserving independentPairChoice
      ((bernoulliMeasure true false fairChoiceParameter).prod (νpos.prod νneg))
      (fairComponentMixture νpos νneg) := by
    refine ⟨independentPairChoice_measurable, ?_⟩
    rw [independentPairChoice_map]
    have hc : (unitInterval.toNNReal fairChoiceParameter : ENNReal) = (2 : ENNReal)⁻¹ := by
      apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
      norm_num [fairChoiceParameter, unitInterval.coe_toNNReal]
    have hc' : (unitInterval.toNNReal (unitInterval.symm fairChoiceParameter) : ENNReal) = (2 : ENNReal)⁻¹ := by
      apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
      norm_num [fairChoiceParameter, unitInterval.coe_toNNReal]
    rw [hc, hc']
    rfl
  letI := fairComponentMixture_probability νpos νneg
  have hOuter := (MeasurePreserving.id (bernoulliMeasure true false p)).prod
    (hFair.prod (MeasurePreserving.id ρ))
  have hFinal : MeasurePreserving independentPairChoice
      ((bernoulliMeasure true false p).prod ((fairComponentMixture νpos νneg).prod ρ))
      ((unitInterval.toNNReal p : ENNReal) • fairComponentMixture νpos νneg +
        (unitInterval.toNNReal (unitInterval.symm p) : ENNReal) • ρ) :=
    ⟨independentPairChoice_measurable, independentPairChoice_map _ _ p⟩
  have h := hFinal.comp (hOuter.comp (selector_sample_regroup p νpos νneg ρ))
  exact h.map_eq

end PeriodicBands
