module

public import PeriodicBands.OriginalSelectorSampling
public import PeriodicBands.SelectedFairSmallBall

/-! # Independent original vectors with the fair bits exposed last -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal BigOperators
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

def selectorVectorSample {ι : Type*} (x : (ι → SelectorAux) × (ι → Bool)) : ι → ℝ :=
  fun i => independentSelectorSample (x.1 i, x.2 i)

theorem selectorVectorSample_measurePreserving {ι : Type*} [Fintype ι]
    (L : RealEntryLaw) (p : unitInterval) (νpos νneg ρ : Measure ℝ)
    [IsProbabilityMeasure νpos] [IsProbabilityMeasure νneg] [IsProbabilityMeasure ρ]
    (hSample : MeasurePreserving independentSelectorSample
      ((selectorAuxMeasure p νpos νneg ρ).prod (bernoulliMeasure true false fairChoiceParameter)) L.law) :
    MeasurePreserving (selectorVectorSample (ι := ι))
      ((Measure.pi (fun _ : ι => selectorAuxMeasure p νpos νneg ρ)).prod
        (EllipticLaw.subsetSamplingMeasure fairChoiceParameter))
      (Measure.pi (fun _ : ι => L.law)) := by
  have hSplit := measurePreserving_arrowProdEquivProdArrow SelectorAux Bool ι
    (fun _ => selectorAuxMeasure p νpos νneg ρ) (fun _ => bernoulliMeasure true false fairChoiceParameter)
  have h := (original_selector_product_sampling L p νpos νneg ρ hSample).comp hSplit.symm
  exact h

theorem selectorAux_selector_measurePreserving (p : unitInterval) (νpos νneg ρ : Measure ℝ)
    [IsProbabilityMeasure νpos] [IsProbabilityMeasure νneg] [IsProbabilityMeasure ρ] :
    MeasurePreserving (fun x : SelectorAux => x.1) (selectorAuxMeasure p νpos νneg ρ)
      (bernoulliMeasure true false p) := measurePreserving_fst

theorem selectorAux_positive_measurePreserving (p : unitInterval) (νpos νneg ρ : Measure ℝ)
    [IsProbabilityMeasure νpos] [IsProbabilityMeasure νneg] [IsProbabilityMeasure ρ] :
    MeasurePreserving (fun x : SelectorAux => x.2.1.1) (selectorAuxMeasure p νpos νneg ρ) νpos := by
  exact measurePreserving_fst.comp (measurePreserving_fst.comp measurePreserving_snd)

theorem selectorAux_negative_measurePreserving (p : unitInterval) (νpos νneg ρ : Measure ℝ)
    [IsProbabilityMeasure νpos] [IsProbabilityMeasure νneg] [IsProbabilityMeasure ρ] :
    MeasurePreserving (fun x : SelectorAux => x.2.1.2) (selectorAuxMeasure p νpos νneg ρ) νneg := by
  exact measurePreserving_snd.comp (measurePreserving_fst.comp measurePreserving_snd)

theorem selectorVector_selector_measurePreserving {ι : Type*} [Fintype ι]
    (p : unitInterval) (νpos νneg ρ : Measure ℝ)
    [IsProbabilityMeasure νpos] [IsProbabilityMeasure νneg] [IsProbabilityMeasure ρ] :
    MeasurePreserving (fun x : ι → SelectorAux => fun i => (x i).1)
      (Measure.pi (fun _ : ι => selectorAuxMeasure p νpos νneg ρ))
      (EllipticLaw.subsetSamplingMeasure p) :=
  measurePreserving_pi _ _ (fun _ => selectorAux_selector_measurePreserving p νpos νneg ρ)

theorem selectorAux_separation_ae (μ ρ : Measure ℝ) [IsFiniteMeasure μ] [IsProbabilityMeasure ρ]
    (p : unitInterval) (ap bp an bn : ℝ)
    [IsProbabilityMeasure μ[|Icc ap bp]] [IsProbabilityMeasure μ[|Icc an bn]] :
    ∀ᵐ x ∂selectorAuxMeasure p μ[|Icc ap bp] μ[|Icc an bn] ρ,
      ap - bn ≤ x.2.1.1 - x.2.1.2 := by
  have hPos : ∀ᵐ x ∂μ[|Icc ap bp], x ∈ Icc ap bp := by
    rw [ae_iff]
    exact conditional_component_supported μ measurableSet_Icc
  have hNeg : ∀ᵐ x ∂μ[|Icc an bn], x ∈ Icc an bn := by
    rw [ae_iff]
    exact conditional_component_supported μ measurableSet_Icc
  have hPos' := (selectorAux_positive_measurePreserving p μ[|Icc ap bp] μ[|Icc an bn] ρ).quasiMeasurePreserving.ae hPos
  have hNeg' := (selectorAux_negative_measurePreserving p μ[|Icc ap bp] μ[|Icc an bn] ρ).quasiMeasurePreserving.ae hNeg
  filter_upwards [hPos', hNeg'] with x hx hy
  linarith [hx.1, hy.2]

theorem selectorVector_separation_ae {ι : Type*} [Fintype ι]
    (μ ρ : Measure ℝ) [IsFiniteMeasure μ] [IsProbabilityMeasure ρ]
    (p : unitInterval) (ap bp an bn : ℝ)
    [IsProbabilityMeasure μ[|Icc ap bp]] [IsProbabilityMeasure μ[|Icc an bn]] :
    ∀ᵐ x : ι → SelectorAux ∂Measure.pi (fun _ : ι => selectorAuxMeasure p μ[|Icc ap bp] μ[|Icc an bn] ρ),
      ∀ i, ap - bn ≤ (x i).2.1.1 - (x i).2.1.2 := by
  apply ae_all_iff.mpr
  intro i
  exact (measurePreserving_eval (fun _ : ι => selectorAuxMeasure p μ[|Icc ap bp] μ[|Icc an bn] ρ) i).quasiMeasurePreserving.ae
    (selectorAux_separation_ae μ ρ p ap bp an bn)

end PeriodicBands
