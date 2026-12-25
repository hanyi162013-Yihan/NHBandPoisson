module

public import PeriodicBands.ComplexFairSubsetConcentration
public import PeriodicBands.IndependentComplexPairSampling
public import PeriodicBands.ComplexPairSeparation
public import PeriodicBands.EventSelectorSampling
public import PeriodicBands.SelectorConcentrationAverage
public import PeriodicBands.BadEventIntegralBound

/-! # Actual complex-entry scalar concentration from independent pairs -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory EllipticLaw EllipticLaw.Section4 Set
open scoped BigOperators ENNReal
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

def complexEntryLinearForm {ι : Type*} [Fintype ι] (a x : ι → ℂ) : ℂ := ∑ i, a i * x i

theorem complex_entry_linear_form_continuous {ι : Type*} [Fintype ι] (a : ι → ℂ) :
    Continuous (complexEntryLinearForm a) := by unfold complexEntryLinearForm; fun_prop

theorem complex_fair_count_bound_on_retention {n : ℕ} {v : ℝ} (hv : 0 < v)
    (hRet : v / 2 ≤ n) : 2 / Real.sqrt (n + 1) ≤ 4 / Real.sqrt v := by
  have hFair := fair_count_bound_on_retention hv (by positivity : (0 : ℝ) ≤ n) hRet
  have hRoot : (1 : ℝ) ≤ Real.sqrt 2 := by norm_num
  calc
    2 / Real.sqrt (n + 1) ≤ (2 * Real.sqrt 2) / Real.sqrt (n + 1) :=
      div_le_div_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)
    _ = 2 * (Real.sqrt 2 / Real.sqrt (n + 1)) := by ring
    _ ≤ 2 * (2 / Real.sqrt v) := mul_le_mul_of_nonneg_left hFair (by norm_num)
    _ = 4 / Real.sqrt v := by ring

theorem complex_scalar_concentration_from_pairs {ι : Type*} [Fintype ι] [Nonempty ι]
    (μ : Measure ℂ) [IsProbabilityMeasure μ] {δ : ℝ} (hδ : 0 < δ)
    (hp : 0 < (μ.prod μ).real {q : ℂ × ℂ | δ ≤ ‖q.1 - q.2‖})
    (a : ι → ℂ) {β : ℝ} {u : ℂ} (hβ : 0 < β) (ha : ∀ i, β ≤ ‖a i‖) :
    let p := (μ.prod μ).real {q : ℂ × ℂ | δ ≤ ‖q.1 - q.2‖}
    (Measure.pi (fun _ : ι => μ)).real {x | ‖complexEntryLinearForm a x - u‖ < β * δ / 4} ≤
      4 * (1 - p) / (p * Fintype.card ι) + 4 / Real.sqrt (p * Fintype.card ι) := by
  classical
  let D := {q : ℂ × ℂ | δ ≤ ‖q.1 - q.2‖}
  have hD : MeasurableSet D := measurableSet_le measurable_const (by fun_prop)
  let p := eventSelectorParameter (μ.prod μ) D
  let μA := Measure.pi (fun _ : ι => μ.prod μ)
  let μF := EllipticLaw.subsetSamplingMeasure (ι := ι) fairChoiceParameter
  have hMP := complex_pair_vector_sample_measurePreserving (ι := ι) μ
  let E₀ : Set (ι → ℂ) := {x | ‖complexEntryLinearForm a x - u‖ < β * δ / 4}
  have hE₀ : MeasurableSet E₀ := measurableSet_lt
    ((complex_entry_linear_form_continuous a).measurable.sub_const u).norm measurable_const
  let E := (complexPairVectorSample (ι := ι)) ⁻¹' E₀
  have hE : MeasurableSet E := hMP.measurable hE₀
  let q : (ι → ℂ × ℂ) → ℝ := fun x => μF.real {ε | (x, ε) ∈ E}
  have hq : Integrable q μA := section_probability_integrable μA μF hE
  let B₀ : Set (ι → Bool) := {σ | ((selectedCoordinateSet σ).card : ℝ) < (p : ℝ) * Fintype.card ι / 2}
  have hB₀ : MeasurableSet B₀ := (Set.toFinite _).measurableSet
  let σ : (ι → ℂ × ℂ) → ι → Bool := fun x i => eventSelector D (x i)
  let B := σ ⁻¹' B₀
  have hSel := event_selector_vector_measurePreserving (ι := ι) (μ.prod μ) D hD
  have hB : MeasurableSet B := hSel.measurable hB₀
  let C := 4 / Real.sqrt ((p : ℝ) * Fintype.card ι)
  have hn : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hp' : 0 < (p : ℝ) := hp
  have hGood : ∀ᵐ x ∂μA, x ∉ B → q x ≤ C := by
    apply ae_of_all
    intro x hxB
    have hRet : (p : ℝ) * Fintype.card ι / 2 ≤ (selectedCoordinateSet (σ x)).card := le_of_not_gt hxB
    have hSep (i : ι) (hi : i ∈ selectedCoordinateSet (σ x)) : δ ≤ ‖(x i).1 - (x i).2‖ := by
      have hi' := (Finset.mem_filter.mp hi).2
      simpa [σ, eventSelector, D] using hi'
    have hFair := complex_fair_pair_subset_small_ball a (fun i => (x i).1) (fun i => (x i).2)
      (selectedCoordinateSet (σ x)) (u := u) hβ hδ (fun i _ => ha i) hSep
    have hqBound : q x ≤ 2 / Real.sqrt ((selectedCoordinateSet (σ x)).card + 1) := by
      simpa only [q, μF, E, E₀, Set.mem_preimage, Set.mem_setOf_eq, complexPairVectorSample,
        complexPairSample, complexEntryLinearForm] using hFair
    exact hqBound.trans (complex_fair_count_bound_on_retention (mul_pos hp' hn) hRet)
  have hIntBound := integral_le_constant_add_bad_probability μA q hq B hB (by dsimp [C]; positivity)
    (ae_of_all _ (fun _ => measureReal_le_one)) hGood
  have hBadEq := congrArg ENNReal.toReal (hSel.measure_preimage hB₀.nullMeasurableSet)
  change μA.real B = (EllipticLaw.subsetSamplingMeasure p).real B₀ at hBadEq
  have hBad : μA.real B ≤ 4 * (1 - (p : ℝ)) / ((p : ℝ) * Fintype.card ι) := by
    rw [hBadEq]
    exact independent_selector_retention p hp'
  have hOrig := congrArg ENNReal.toReal (hMP.measure_preimage hE₀.nullMeasurableSet)
  change (μA.prod μF).real E = (Measure.pi (fun _ : ι => μ)).real E₀ at hOrig
  rw [← hOrig, product_event_real_eq_integral_sections μA μF hE]
  change (∫ x, q x ∂μA) ≤ _
  exact hIntBound.trans ((add_le_add le_rfl hBad).trans_eq (by dsimp [C, p, eventSelectorParameter, D]; ring))

theorem centered_complex_entry_scalar_small_ball (L : CenteredUnitLaw) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ k : ℕ, 0 < k → ∀ a : Fin k → ℂ, ∀ β : ℝ, ∀ u : ℂ,
        0 < β → (∀ i, β ≤ ‖a i‖) →
        (Measure.pi (fun _ : Fin k => L.law)).real {x | ‖complexEntryLinearForm a x - u‖ < c * β} ≤
          C / Real.sqrt k := by
  obtain ⟨δ, hδ, hp⟩ := complex_entry_independent_pair_separation L
  let D := {q : ℂ × ℂ | δ ≤ ‖q.1 - q.2‖}
  let p := eventSelectorParameter (L.law.prod L.law) D
  let C := 2 * (4 * (1 - (p : ℝ)) / (p : ℝ) + 2 / Real.sqrt (p : ℝ))
  have hp' : 0 < (p : ℝ) := hp
  have hp1 : (p : ℝ) ≤ 1 := p.property.2
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨δ / 4, C, by positivity, hC, ?_⟩
  intro k hk a β u hβ ha
  letI : NeZero k := ⟨hk.ne'⟩
  have h := complex_scalar_concentration_from_pairs L.law hδ hp a (u := u) hβ ha
  dsimp only at h
  simp only [Fintype.card_fin] at h
  change (Measure.pi (fun _ : Fin k => L.law)).real _ ≤
    4 * (1 - (p : ℝ)) / ((p : ℝ) * k) + 4 / Real.sqrt ((p : ℝ) * k) at h
  have hRate := selector_error_le_sqrt_rate p hp' hk
  have hNon : 0 ≤ 4 * (1 - (p : ℝ)) / ((p : ℝ) * k) := by positivity
  have hBound : 4 * (1 - (p : ℝ)) / ((p : ℝ) * k) + 4 / Real.sqrt ((p : ℝ) * k) ≤ C / Real.sqrt k := by
    dsimp only [C]
    have hTwice := mul_le_mul_of_nonneg_left hRate (by norm_num : (0 : ℝ) ≤ 2)
    ring_nf at hTwice hNon ⊢
    linarith only [hTwice, hNon]
  have hRadius : (δ / 4) * β = β * δ / 4 := by ring
  rw [hRadius]
  exact h.trans hBound

end PeriodicBands
