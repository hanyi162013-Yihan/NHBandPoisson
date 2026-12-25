module

public import PeriodicBands.SelectorVectorSampling
public import PeriodicBands.SelectorConcentrationAverage
public import PeriodicBands.BadEventIntegralBound

/-! # A scalar small-ball bound for actual original real iid entries

The original law is sampled through the proved selector coupling. Conditioning
on all auxiliary data, then integrating the fair-choice antichain estimate,
gives the explicit selector-error plus square-root bound. No density or
near-zero assumption is imposed.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2500000

def realLinearForm {ι : Type*} [Fintype ι] (a : ι → ℝ) (x : ι → ℝ) : ℝ := ∑ i, a i * x i

theorem realLinearForm_continuous {ι : Type*} [Fintype ι] (a : ι → ℝ) : Continuous (realLinearForm a) := by
  unfold realLinearForm
  fun_prop

theorem scalar_concentration_from_selector_sampling {ι : Type*} [Fintype ι] [Nonempty ι]
    (L : RealEntryLaw) (p : unitInterval) (νpos νneg ρ : Measure ℝ)
    [IsProbabilityMeasure νpos] [IsProbabilityMeasure νneg] [IsProbabilityMeasure ρ]
    (hSample : MeasurePreserving independentSelectorSample
      ((selectorAuxMeasure p νpos νneg ρ).prod (bernoulliMeasure true false fairChoiceParameter)) L.law)
    (hp : 0 < (p : ℝ)) {δ : ℝ} (hδ : 0 < δ)
    (hSep : ∀ᵐ x : ι → SelectorAux ∂Measure.pi (fun _ : ι => selectorAuxMeasure p νpos νneg ρ),
      ∀ i, δ ≤ (x i).2.1.1 - (x i).2.1.2)
    (a : ι → ℝ) {β u : ℝ} (hβ : 0 < β) (ha : ∀ i, β ≤ |a i|) :
    (Measure.pi (fun _ : ι => L.law)).real {x | |realLinearForm a x - u| < β * δ / 2} ≤
      4 * (1 - (p : ℝ)) / ((p : ℝ) * Fintype.card ι) +
        2 / Real.sqrt ((p : ℝ) * Fintype.card ι) := by
  classical
  let μA := Measure.pi (fun _ : ι => selectorAuxMeasure p νpos νneg ρ)
  let μF := EllipticLaw.subsetSamplingMeasure (ι := ι) fairChoiceParameter
  have hmp := selectorVectorSample_measurePreserving (ι := ι) L p νpos νneg ρ hSample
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
  have hSel := selectorVector_selector_measurePreserving (ι := ι) p νpos νneg ρ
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
  change (μA.prod μF).real E = (Measure.pi (fun _ : ι => L.law)).real E0 at hOrig
  rw [← hOrig, product_event_real_eq_integral_sections μA μF hE]
  change (∫ x, q x ∂μA) ≤ _
  exact hIntBound.trans ((add_le_add le_rfl hBad).trans_eq (by dsimp [C]; ring))

theorem RealEntryLaw.original_real_scalar_smallBall (L : RealEntryLaw) :
    ∃ δ : ℝ, ∃ p : unitInterval, 0 < δ ∧ 0 < (p : ℝ) ∧
      ∀ k : ℕ, 0 < k → ∀ a : Fin k → ℝ, ∀ β u : ℝ, 0 < β → (∀ i, β ≤ |a i|) →
      (Measure.pi (fun _ : Fin k => L.law)).real {x | |realLinearForm a x - u| < β * δ / 2} ≤
        4 * (1 - (p : ℝ)) / ((p : ℝ) * k) + 2 / Real.sqrt ((p : ℝ) * k) := by
  obtain ⟨ap, bp, an, bn, p, ρ, hap, habp, habn, hbn, hp, hpHalf, hPos, hNeg, hρ, hSample⟩ :=
    L.original_selector_sampling
  letI := hPos
  letI := hNeg
  letI := hρ
  refine ⟨ap - bn, p, by linarith, hp, ?_⟩
  intro k hk a β u hβ ha
  letI : NeZero k := ⟨hk.ne'⟩
  have hSep := selectorVector_separation_ae (ι := Fin k) L.law ρ p ap bp an bn
  simpa using scalar_concentration_from_selector_sampling L p L.law[|Icc ap bp] L.law[|Icc an bn] ρ
    hSample hp (by linarith : 0 < ap - bn) hSep a (u := u) hβ ha

end PeriodicBands
