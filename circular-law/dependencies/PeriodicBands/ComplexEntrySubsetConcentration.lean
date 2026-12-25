module

public import PeriodicBands.ComplexEntryScalarConcentration
public import PeriodicBands.OriginalCoordinateSelection

/-! # Conditioning out untested complex entries in a scalar linear form -/

@[expose] public section
noncomputable section
open MeasureTheory EllipticLaw.Section4 Set
open scoped BigOperators ENNReal
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

theorem complex_linear_form_subset_probability_bound {ι : Type*} [Fintype ι]
    (μ : ι → Measure ℂ) [∀ i, IsProbabilityMeasure (μ i)]
    (a : ι → ℂ) (s : Finset ι) (radius B : ℝ)
    (hBound : ∀ u : ℂ, (Measure.pi (fun i : s => μ i)).real
      {y | ‖complexEntryLinearForm (fun i : s => a i) y - u‖ < radius} ≤ B) (u : ℂ) :
    (Measure.pi μ).real {x | ‖complexEntryLinearForm a x - u‖ < radius} ≤ B := by
  classical
  let e : (ι → ℂ) ≃ᵐ (({i // i ∉ s} → ℂ) × (s → ℂ)) :=
    (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => ℂ) (fun i => i ∈ s)).trans MeasurableEquiv.prodComm
  let μA := Measure.pi (fun i : s => μ i)
  let μO := Measure.pi (fun i : {i // i ∉ s} => μ i)
  have hFI : Subtype.fintype (fun i : ι => i ∈ s) = Finset.Subtype.fintype s := Subsingleton.elim _ _
  have hSplit := measurePreserving_piEquivPiSubtypeProd μ (fun i => i ∈ s)
  rw [hFI] at hSplit
  have hMP : MeasurePreserving e (Measure.pi μ) (μO.prod μA) :=
    (Measure.measurePreserving_swap (μ := μA) (ν := μO)).comp hSplit
  let E₀ : Set (ι → ℂ) := {x | ‖complexEntryLinearForm a x - u‖ < radius}
  have hE₀ : MeasurableSet E₀ := measurableSet_lt
    ((complex_entry_linear_form_continuous a).measurable.sub_const u).norm measurable_const
  let E := e.symm ⁻¹' E₀
  have hE : MeasurableSet E := e.symm.measurable hE₀
  have hSum (x : {i // i ∉ s} → ℂ) (y : s → ℂ) : complexEntryLinearForm a (e.symm (x, y)) =
      complexEntryLinearForm (fun i : s => a i) y + complexEntryLinearForm (fun i : {i // i ∉ s} => a i) x := by
    have hXY := e.apply_symm_apply (x, y)
    have hAct : (fun i : s => e.symm (x, y) i) = y := congrArg Prod.snd hXY
    have hOut : (fun i : {i // i ∉ s} => e.symm (x, y) i) = x := congrArg Prod.fst hXY
    have hRaw := (Fintype.sum_subtype_add_sum_subtype (fun i => i ∈ s) (fun i => a i * e.symm (x, y) i)).symm
    rw [hFI] at hRaw
    change complexEntryLinearForm a (e.symm (x, y)) =
      complexEntryLinearForm (fun i : s => a i) (fun i : s => e.symm (x, y) i) +
      complexEntryLinearForm (fun i : {i // i ∉ s} => a i) (fun i : {i // i ∉ s} => e.symm (x, y) i) at hRaw
    rw [hAct, hOut] at hRaw
    exact hRaw
  have hSection (x : {i // i ∉ s} → ℂ) : μA.real {y | (x, y) ∈ E} ≤ B := by
    have hSet : {y | (x, y) ∈ E} = {y | ‖complexEntryLinearForm (fun i : s => a i) y -
        (u - complexEntryLinearForm (fun i : {i // i ∉ s} => a i) x)‖ < radius} := by
      ext y
      change ‖complexEntryLinearForm a (e.symm (x, y)) - u‖ < radius ↔
        ‖complexEntryLinearForm (fun i : s => a i) y -
          (u - complexEntryLinearForm (fun i : {i // i ∉ s} => a i) x)‖ < radius
      rw [hSum]
      congr 2
      ring
    rw [hSet]
    exact hBound _
  have hEq := congrArg ENNReal.toReal (hMP.symm.measure_preimage hE₀.nullMeasurableSet)
  change (μO.prod μA).real E = (Measure.pi μ).real E₀ at hEq
  rw [← hEq, product_event_real_eq_integral_sections μO μA hE]
  have h := integral_mono (section_probability_integrable μO μA hE) (integrable_const _) hSection
  simpa using h

theorem complex_scalar_bound_finite_index (L : CenteredUnitLaw) {c C : ℝ}
    (hSmall : ∀ k : ℕ, 0 < k → ∀ a : Fin k → ℂ, ∀ β : ℝ, ∀ u : ℂ,
      0 < β → (∀ i, β ≤ ‖a i‖) →
      (Measure.pi (fun _ : Fin k => L.law)).real {x | ‖complexEntryLinearForm a x - u‖ < c * β} ≤ C / Real.sqrt k)
    {ι : Type*} [Fintype ι] [Nonempty ι] (a : ι → ℂ) {β : ℝ} {u : ℂ}
    (hβ : 0 < β) (ha : ∀ i, β ≤ ‖a i‖) :
    (Measure.pi (fun _ : ι => L.law)).real {x | ‖complexEntryLinearForm a x - u‖ < c * β} ≤
      C / Real.sqrt (Fintype.card ι) := by
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  let f := fun x : ι → ℂ => fun j => x (e j)
  have hMP := independent_coordinate_restriction_measurePreserving (fun _ : ι => L.law) e e.injective
  have hMeas : MeasurableSet {x : Fin (Fintype.card ι) → ℂ |
      ‖complexEntryLinearForm (fun j => a (e j)) x - u‖ < c * β} := measurableSet_lt
    ((complex_entry_linear_form_continuous _).measurable.sub_const u).norm measurable_const
  have hEq := congrArg ENNReal.toReal (hMP.measure_preimage hMeas.nullMeasurableSet)
  have hSum (x : ι → ℂ) : complexEntryLinearForm (fun j => a (e j)) (f x) = complexEntryLinearForm a x :=
    Equiv.sum_comp e (fun i => a i * x i)
  have hSet : f ⁻¹' {x | ‖complexEntryLinearForm (fun j => a (e j)) x - u‖ < c * β} =
      {x | ‖complexEntryLinearForm a x - u‖ < c * β} := by
    ext x
    simp only [Set.mem_preimage, Set.mem_setOf_eq, hSum]
  change (Measure.pi (fun _ : ι => L.law)).real (f ⁻¹' _) = _ at hEq
  rw [hSet] at hEq
  exact hEq.trans_le (hSmall _ Fintype.card_pos _ β u hβ (fun j => ha (e j)))

theorem centered_complex_entry_subset_small_ball (L : CenteredUnitLaw) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ (ι : Type) [Fintype ι], ∀ a : ι → ℂ, ∀ s : Finset ι, s.Nonempty →
        ∀ β : ℝ, ∀ u : ℂ, 0 < β → (∀ i ∈ s, β ≤ ‖a i‖) →
        (Measure.pi (fun _ : ι => L.law)).real {x | ‖complexEntryLinearForm a x - u‖ < c * β} ≤
          C / Real.sqrt s.card := by
  classical
  obtain ⟨c, C, hc, hC, hSmall⟩ := centered_complex_entry_scalar_small_ball L
  refine ⟨c, C, hc, hC, ?_⟩
  intro ι _ a s hs β u hβ ha
  letI : Nonempty s := hs.coe_sort
  apply complex_linear_form_subset_probability_bound (fun _ => L.law) a s (c * β) (C / Real.sqrt s.card) _ u
  intro v
  simpa only [Fintype.card_coe] using complex_scalar_bound_finite_index L hSmall
    (fun i : s => a i) (u := v) hβ (fun i => ha i i.property)

end PeriodicBands
