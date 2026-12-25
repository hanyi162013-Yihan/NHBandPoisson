module

public import PeriodicBands.FairSmallBallFiniteIndex
public import PeriodicBands.OriginalDeepCutProbability
public import PeriodicBands.ProductEventSections

/-! # Fair-bit concentration with only a subset of large increments -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 700000

theorem fair_sampled_mass_subset_small_ball {ι : Type*} [Fintype ι]
    (a : ι → ℝ) (s : Finset ι) {β u : ℝ} (hβ : 0 < β)
    (ha : ∀ i ∈ s, β ≤ |a i|) :
    (EllipticLaw.subsetSamplingMeasure fairChoiceParameter).real
      {ω | |EllipticLaw.sampledMass a ω - u| < β / 2} ≤
      Real.sqrt 2 / Real.sqrt (s.card + 1) := by
  classical
  let μ := bernoulliMeasure true false fairChoiceParameter
  let μA := Measure.pi (fun _ : s => μ)
  let μO := Measure.pi (fun _ : {i // i ∉ s} => μ)
  let e : (ι → Bool) ≃ᵐ (({i // i ∉ s} → Bool) × (s → Bool)) :=
    (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => Bool) (fun i => i ∈ s)).trans MeasurableEquiv.prodComm
  have hFI : Subtype.fintype (fun i : ι => i ∈ s) = Finset.Subtype.fintype s := Subsingleton.elim _ _
  have hSplit := measurePreserving_piEquivPiSubtypeProd (fun _ : ι => μ) (fun i => i ∈ s)
  rw [hFI] at hSplit
  have hMP : MeasurePreserving e (EllipticLaw.subsetSamplingMeasure fairChoiceParameter) (μO.prod μA) := by
    exact (Measure.measurePreserving_swap (μ := μA) (ν := μO)).comp hSplit
  let E₀ : Set (ι → Bool) := {ω | |EllipticLaw.sampledMass a ω - u| < β / 2}
  let E := e.symm ⁻¹' E₀
  have hE₀ : MeasurableSet E₀ := (Set.toFinite _).measurableSet
  have hE : MeasurableSet E := e.symm.measurable hE₀
  have hSum (x : {i // i ∉ s} → Bool) (y : s → Bool) :
      EllipticLaw.sampledMass a (e.symm (x, y)) =
      EllipticLaw.sampledMass (fun i : s => a i) y +
        EllipticLaw.sampledMass (fun i : {i // i ∉ s} => a i) x := by
    have hXY := e.apply_symm_apply (x, y)
    have hAct : (fun i : s => e.symm (x, y) i) = y := congrArg Prod.snd hXY
    have hOut : (fun i : {i // i ∉ s} => e.symm (x, y) i) = x := congrArg Prod.fst hXY
    have hRaw := (Fintype.sum_subtype_add_sum_subtype (fun i => i ∈ s)
      (fun i => a i * EllipticLaw.bernoulliBit (e.symm (x, y) i))).symm
    rw [hFI] at hRaw
    change EllipticLaw.sampledMass a (e.symm (x, y)) =
      EllipticLaw.sampledMass (fun i : s => a i) (fun i : s => e.symm (x, y) i) +
        EllipticLaw.sampledMass (fun i : {i // i ∉ s} => a i) (fun i : {i // i ∉ s} => e.symm (x, y) i) at hRaw
    rw [hAct, hOut] at hRaw
    exact hRaw
  have hSection (x : {i // i ∉ s} → Bool) :
      μA.real {y | (x, y) ∈ E} ≤ Real.sqrt 2 / Real.sqrt (s.card + 1) := by
    have hSet : {y | (x, y) ∈ E} = {y | |EllipticLaw.sampledMass (fun i : s => a i) y -
        (u - EllipticLaw.sampledMass (fun i : {i // i ∉ s} => a i) x)| < β / 2} := by
      ext y
      change |EllipticLaw.sampledMass a (e.symm (x, y)) - u| < β / 2 ↔
        |EllipticLaw.sampledMass (fun i : s => a i) y -
          (u - EllipticLaw.sampledMass (fun i : {i // i ∉ s} => a i) x)| < β / 2
      rw [hSum]
      congr 2
      ring
    rw [hSet]
    change (EllipticLaw.subsetSamplingMeasure fairChoiceParameter).real _ ≤ _
    simpa only [Fintype.card_coe] using signed_fair_scalar_smallBall_finite (fun i : s => a i)
      (u := u - EllipticLaw.sampledMass (fun i : {i // i ∉ s} => a i) x) hβ (fun i => ha i i.property)
  have hEq := congrArg ENNReal.toReal (hMP.symm.measure_preimage hE₀.nullMeasurableSet)
  change (μO.prod μA).real E = (EllipticLaw.subsetSamplingMeasure fairChoiceParameter).real E₀ at hEq
  rw [← hEq, product_event_real_eq_integral_sections μO μA hE]
  have hBound := integral_mono (section_probability_integrable μO μA hE) (integrable_const _) hSection
  simpa using hBound

end PeriodicBands
