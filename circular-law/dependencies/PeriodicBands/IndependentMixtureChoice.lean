module

public import PeriodicBands.OriginalSelectorDecomposition
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Constructions.Pi

/-! # Realizing a mixture by an independent bit and independent endpoint draws -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

def independentPairChoice (x : Bool × (ℝ × ℝ)) : ℝ := if x.1 then x.2.1 else x.2.2

theorem independentPairChoice_measurable : Measurable independentPairChoice := by
  exact Measurable.ite (measurableSet_eq_fun measurable_fst measurable_const)
    measurable_snd.fst measurable_snd.snd

theorem independentPairChoice_true_map (νpos νneg : Measure ℝ)
    [IsProbabilityMeasure νpos] [IsProbabilityMeasure νneg] :
    Measure.map independentPairChoice ((Measure.dirac true).prod (νpos.prod νneg)) = νpos := by
  rw [Measure.dirac_prod, Measure.map_map independentPairChoice_measurable measurable_prodMk_left]
  change Measure.map Prod.fst (νpos.prod νneg) = νpos
  simp

theorem independentPairChoice_false_map (νpos νneg : Measure ℝ)
    [IsProbabilityMeasure νpos] [IsProbabilityMeasure νneg] :
    Measure.map independentPairChoice ((Measure.dirac false).prod (νpos.prod νneg)) = νneg := by
  rw [Measure.dirac_prod, Measure.map_map independentPairChoice_measurable measurable_prodMk_left]
  change Measure.map Prod.snd (νpos.prod νneg) = νneg
  simp

theorem independentPairChoice_map (νpos νneg : Measure ℝ)
    [IsProbabilityMeasure νpos] [IsProbabilityMeasure νneg] (p : unitInterval) :
    Measure.map independentPairChoice ((bernoulliMeasure true false p).prod (νpos.prod νneg)) =
      (unitInterval.toNNReal p : ENNReal) • νpos + (unitInterval.toNNReal (unitInterval.symm p) : ENNReal) • νneg := by
  rw [bernoulliMeasure, Measure.add_prod]
  simp only [Measure.prod_smul_left]
  rw [Measure.map_add _ _ independentPairChoice_measurable]
  rw [Measure.map_smul _ independentPairChoice_measurable.aemeasurable,
    Measure.map_smul _ independentPairChoice_measurable.aemeasurable,
    independentPairChoice_true_map, independentPairChoice_false_map]
  rfl

end PeriodicBands
