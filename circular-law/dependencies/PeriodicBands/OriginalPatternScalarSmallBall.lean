module

public import PeriodicBands.OriginalRealScalarSmallBall
public import PeriodicBands.SelectorPatternSampling

/-! # Scalar concentration under prescribed independent original-law patterns

The coordinate laws may vary while sharing the proved selector mass and
separation. The product law and conditional fair-bit law are both explicit.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2500000

theorem scalar_concentration_from_selector_pattern {ι : Type*} [Fintype ι] [Nonempty ι]
    (laws : ι → RealEntryLaw) (p : unitInterval) (νpos νneg ρ : ι → Measure ℝ)
    [∀ i, IsProbabilityMeasure (νpos i)] [∀ i, IsProbabilityMeasure (νneg i)] [∀ i, IsProbabilityMeasure (ρ i)]
    (hSample : ∀ i, MeasurePreserving independentSelectorSample
      ((selectorAuxMeasure p (νpos i) (νneg i) (ρ i)).prod (bernoulliMeasure true false fairChoiceParameter)) (laws i).law)
    (hp : 0 < (p : ℝ)) {δ : ℝ} (hδ : 0 < δ)
    (hSep : ∀ᵐ x : ι → SelectorAux ∂Measure.pi (fun i : ι => selectorAuxMeasure p (νpos i) (νneg i) (ρ i)),
      ∀ i, δ ≤ (x i).2.1.1 - (x i).2.1.2)
    (a : ι → ℝ) {β u : ℝ} (hβ : 0 < β) (ha : ∀ i, β ≤ |a i|) :
    (Measure.pi (fun i : ι => (laws i).law)).real {x | |realLinearForm a x - u| < β * δ / 2} ≤
      4 * (1 - (p : ℝ)) / ((p : ℝ) * Fintype.card ι) +
        2 / Real.sqrt ((p : ℝ) * Fintype.card ι) := by
  classical
  let μA := Measure.pi (fun i : ι => selectorAuxMeasure p (νpos i) (νneg i) (ρ i))
  let μF := EllipticLaw.subsetSamplingMeasure (ι := ι) fairChoiceParameter
  have hmp := selectorPatternSample_measurePreserving (ι := ι) laws p νpos νneg ρ hSample
  let E0 : Set (ι → ℝ) := {x | |realLinearForm a x - u| < β * δ / 2}
  have hE0 : MeasurableSet E0 :=
    measurableSet_lt ((realLinearForm_continuous a).measurable.sub_const u).abs measurable_const
  let E : Set ((ι → SelectorAux) × (ι → Bool)) := selectorVectorSample ⁻¹' E0
  have hE : MeasurableSet E := hmp.measurable hE0
  let q : (ι → SelectorAux) → ℝ := fun x => μF.real {ε | (x, ε) ∈ E}
  have hq : Integrable q μA := section_probability_integrable μA μF hE
  let B0 : Set (ι → Bool) := {σ | ((selectedCoordinateSet σ).card : ℝ) < (p : ℝ) * Fintype.card ι / 2}
  have hB0 : MeasurableSet B0 := (Set.toFinite _).measurableSet
  let B : Set (ι → SelectorAux) := (fun x : ι → SelectorAux => fun i => (x i).1) ⁻¹' B0
  have hSel := selectorPattern_selector_measurePreserving (ι := ι) p νpos νneg ρ
  have hB : MeasurableSet B := hSel.measurable hB0
  let C := 2 / Real.sqrt ((p : ℝ) * Fintype.card ι)
  have hn : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hGood : ∀ᵐ x ∂μA, x ∉ B → q x ≤ C := by
    filter_upwards [hSep] with x hx
    intro hxB
    have hRet : (p : ℝ) * Fintype.card ι / 2 ≤ (selectedCoordinateSet (fun i => (x i).1)).card :=
      le_of_not_gt hxB
    have hFair := selected_fair_scalar_smallBall a (fun i => (x i).2.1.1)
      (fun i => (x i).2.1.2) (fun i => (x i).2.2) (fun i => (x i).1)
      (u := u) hβ hδ ha hx
    have hqBound : q x ≤ Real.sqrt 2 / Real.sqrt ((selectedCoordinateSet (fun i => (x i).1)).card + 1) := by
      simpa only [q, μF, E, E0, Set.mem_preimage, Set.mem_setOf_eq,
        selectorVectorSample, realLinearForm, selectedFairSum, independentSelectorSample] using hFair
    exact hqBound.trans (fair_count_bound_on_retention (mul_pos hp hn) (by positivity) hRet)
  have hIntBound := integral_le_constant_add_bad_probability μA q hq B hB (by dsimp [C]; positivity)
    (ae_of_all _ (fun _ => measureReal_le_one)) hGood
  have hBadEq := congrArg ENNReal.toReal (hSel.measure_preimage hB0.nullMeasurableSet)
  change μA.real B = (EllipticLaw.subsetSamplingMeasure p).real B0 at hBadEq
  have hBad : μA.real B ≤ 4 * (1 - (p : ℝ)) / ((p : ℝ) * Fintype.card ι) := by
    rw [hBadEq]
    exact independent_selector_retention p hp
  have hOrig := congrArg ENNReal.toReal (hmp.measure_preimage hE0.nullMeasurableSet)
  change (μA.prod μF).real E = (Measure.pi (fun i : ι => (laws i).law)).real E0 at hOrig
  rw [← hOrig, product_event_real_eq_integral_sections μA μF hE]
  change (∫ x, q x ∂μA) ≤ _
  exact hIntBound.trans ((add_le_add le_rfl hBad).trans_eq (by dsimp [C]; ring))

end PeriodicBands
