module

public import PeriodicBands.FiniteFamilySelectors

/-! # Exact selector sampling for prescribed independent nonidentical laws -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem selectorPatternSample_measurePreserving {ι : Type*} [Fintype ι]
    (laws : ι → RealEntryLaw) (p : unitInterval) (νpos νneg ρ : ι → Measure ℝ)
    [∀ i, IsProbabilityMeasure (νpos i)] [∀ i, IsProbabilityMeasure (νneg i)] [∀ i, IsProbabilityMeasure (ρ i)]
    (hSample : ∀ i, MeasurePreserving independentSelectorSample
      ((selectorAuxMeasure p (νpos i) (νneg i) (ρ i)).prod (bernoulliMeasure true false fairChoiceParameter)) (laws i).law) :
    MeasurePreserving (selectorVectorSample (ι := ι))
      ((Measure.pi (fun i : ι => selectorAuxMeasure p (νpos i) (νneg i) (ρ i))).prod
        (EllipticLaw.subsetSamplingMeasure fairChoiceParameter))
      (Measure.pi (fun i : ι => (laws i).law)) := by
  have hPi := measurePreserving_pi
    (fun i : ι => (selectorAuxMeasure p (νpos i) (νneg i) (ρ i)).prod (bernoulliMeasure true false fairChoiceParameter))
    (fun i : ι => (laws i).law) hSample
  have hSplit := measurePreserving_arrowProdEquivProdArrow SelectorAux Bool ι
    (fun i => selectorAuxMeasure p (νpos i) (νneg i) (ρ i))
    (fun _ => bernoulliMeasure true false fairChoiceParameter)
  exact hPi.comp hSplit.symm

theorem selectorPattern_selector_measurePreserving {ι : Type*} [Fintype ι]
    (p : unitInterval) (νpos νneg ρ : ι → Measure ℝ)
    [∀ i, IsProbabilityMeasure (νpos i)] [∀ i, IsProbabilityMeasure (νneg i)] [∀ i, IsProbabilityMeasure (ρ i)] :
    MeasurePreserving (fun x : ι → SelectorAux => fun i => (x i).1)
      (Measure.pi (fun i : ι => selectorAuxMeasure p (νpos i) (νneg i) (ρ i)))
      (EllipticLaw.subsetSamplingMeasure p) :=
  measurePreserving_pi _ _ (fun i => selectorAux_selector_measurePreserving p (νpos i) (νneg i) (ρ i))

theorem selectorPattern_separation_ae {ι : Type*} [Fintype ι]
    (p : unitInterval) (νpos νneg ρ : ι → Measure ℝ)
    [∀ i, IsProbabilityMeasure (νpos i)] [∀ i, IsProbabilityMeasure (νneg i)] [∀ i, IsProbabilityMeasure (ρ i)]
    {δ : ℝ} (hGap : ∀ i, ∀ᵐ x ∂selectorAuxMeasure p (νpos i) (νneg i) (ρ i),
      δ ≤ x.2.1.1 - x.2.1.2) :
    ∀ᵐ x : ι → SelectorAux ∂Measure.pi (fun i : ι => selectorAuxMeasure p (νpos i) (νneg i) (ρ i)),
      ∀ i, δ ≤ (x i).2.1.1 - (x i).2.1.2 := by
  apply ae_all_iff.mpr
  intro i
  exact (measurePreserving_eval (fun i : ι => selectorAuxMeasure p (νpos i) (νneg i) (ρ i)) i).quasiMeasurePreserving.ae
    (hGap i)

end PeriodicBands
