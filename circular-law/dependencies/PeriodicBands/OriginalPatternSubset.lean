module

public import PeriodicBands.FinitePatternScalarRate
public import PeriodicBands.OriginalCoordinateSelection
public import PeriodicBands.OriginalScalarSubset

/-! # Conditioning out untested coordinates under prescribed original-law patterns -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2500000

theorem RealPatternConcentration.finite_index {F : Type*} {laws : F → RealEntryLaw} {c C : ℝ}
    (hSmall : RealPatternConcentration laws c C) {ι : Type*} [Fintype ι] [Nonempty ι]
    (tags : ι → F) (a : ι → ℝ) {β u : ℝ} (hβ : 0 < β) (ha : ∀ i, β ≤ |a i|) :
    (Measure.pi (fun i : ι => (laws (tags i)).law)).real {x | |realLinearForm a x - u| < c * β} ≤
      C / Real.sqrt (Fintype.card ι) := by
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  let f : (ι → ℝ) → Fin (Fintype.card ι) → ℝ := fun x j => x (e j)
  have hmp := independent_coordinate_restriction_measurePreserving (fun i : ι => (laws (tags i)).law) e e.injective
  have hMeas : MeasurableSet {x : Fin (Fintype.card ι) → ℝ |
      |realLinearForm (fun j => a (e j)) x - u| < c * β} :=
    measurableSet_lt ((realLinearForm_continuous _).measurable.sub_const u).abs measurable_const
  have hEq := congrArg ENNReal.toReal (hmp.measure_preimage hMeas.nullMeasurableSet)
  have hSum (x : ι → ℝ) : realLinearForm (fun j => a (e j)) (f x) = realLinearForm a x :=
    Equiv.sum_comp e (fun i => a i * x i)
  have hSet : f ⁻¹' {x | |realLinearForm (fun j => a (e j)) x - u| < c * β} =
      {x | |realLinearForm a x - u| < c * β} := by
    ext x
    simp only [Set.mem_preimage, Set.mem_setOf_eq, hSum]
  change (Measure.pi (fun i : ι => (laws (tags i)).law)).real (f ⁻¹' _) = _ at hEq
  rw [hSet] at hEq
  exact hEq.trans_le (hSmall _ Fintype.card_pos (fun j => tags (e j)) _ β u hβ (fun j => ha (e j)))

theorem RealPatternConcentration.subset {F : Type*} {laws : F → RealEntryLaw} {c C : ℝ}
    (hSmall : RealPatternConcentration laws c C) {ι : Type*} [Fintype ι]
    (tags : ι → F) (a : ι → ℝ) (s : Finset ι) (hs : s.Nonempty) {β u : ℝ}
    (hβ : 0 < β) (ha : ∀ i ∈ s, β ≤ |a i|) :
    (Measure.pi (fun i : ι => (laws (tags i)).law)).real {x | |realLinearForm a x - u| < c * β} ≤
      C / Real.sqrt s.card := by
  classical
  letI : Nonempty s := hs.coe_sort
  let e : (ι → ℝ) ≃ᵐ (({i // i ∉ s} → ℝ) × (s → ℝ)) :=
    (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => ℝ) (fun i => i ∈ s)).trans MeasurableEquiv.prodComm
  let μA := Measure.pi (fun i : s => (laws (tags i)).law)
  let μO := Measure.pi (fun i : {i // i ∉ s} => (laws (tags i)).law)
  have hFI : Subtype.fintype (fun i : ι => i ∈ s) = Finset.Subtype.fintype s := Subsingleton.elim _ _
  have hSplit := measurePreserving_piEquivPiSubtypeProd (fun i : ι => (laws (tags i)).law) (fun i => i ∈ s)
  rw [hFI] at hSplit
  have hmp : MeasurePreserving e (Measure.pi (fun i : ι => (laws (tags i)).law)) (μO.prod μA) := by
    have hRaw := (Measure.measurePreserving_swap
      (μ := Measure.pi (fun i : s => (laws (tags i)).law))
      (ν := Measure.pi (fun i : {i // i ∉ s} => (laws (tags i)).law))).comp hSplit
    convert hRaw using 1 <;> rfl
  have hInv := hmp.symm
  let E0 : Set (ι → ℝ) := {x | |realLinearForm a x - u| < c * β}
  have hE0 : MeasurableSet E0 :=
    measurableSet_lt ((realLinearForm_continuous _).measurable.sub_const u).abs measurable_const
  let E : Set (({i // i ∉ s} → ℝ) × (s → ℝ)) := e.symm ⁻¹' E0
  have hE : MeasurableSet E := e.symm.measurable hE0
  have hSum (x : {i // i ∉ s} → ℝ) (y : s → ℝ) : realLinearForm a (e.symm (x, y)) =
      realLinearForm (fun i : s => a i) y + realLinearForm (fun i : {i // i ∉ s} => a i) x := by
    have hXY := e.apply_symm_apply (x, y)
    have hAct : (fun i : s => e.symm (x, y) i) = y := congrArg Prod.snd hXY
    have hOut : (fun i : {i // i ∉ s} => e.symm (x, y) i) = x := congrArg Prod.fst hXY
    rw [realLinearForm_split (fun i => i ∈ s), hAct, hOut]
    rw [hFI]
  have hSection (x : {i // i ∉ s} → ℝ) : μA.real {y | (x, y) ∈ E} ≤ C / Real.sqrt s.card := by
    have hSet : {y | (x, y) ∈ E} =
        {y | |realLinearForm (fun i : s => a i) y -
          (u - realLinearForm (fun i : {i // i ∉ s} => a i) x)| < c * β} := by
      ext y
      change |realLinearForm a (e.symm (x, y)) - u| < c * β ↔ _
      rw [hSum]
      have hArg : realLinearForm (fun i : s => a i) y +
          realLinearForm (fun i : {i // i ∉ s} => a i) x - u =
          realLinearForm (fun i : s => a i) y -
            (u - realLinearForm (fun i : {i // i ∉ s} => a i) x) := by ring
      rw [hArg]
      rfl
    rw [hSet]
    simpa using hSmall.finite_index (fun i : s => tags i) (fun i : s => a i) (u := u - realLinearForm (fun i : {i // i ∉ s} => a i) x)
      hβ (fun i => ha i i.property)
  have hProb := congrArg ENNReal.toReal (hInv.measure_preimage hE0.nullMeasurableSet)
  change (μO.prod μA).real E = (Measure.pi (fun i : ι => (laws (tags i)).law)).real E0 at hProb
  rw [← hProb, product_event_real_eq_integral_sections μO μA hE]
  have h := integral_mono (section_probability_integrable μO μA hE) (integrable_const _ ) hSection
  simpa using h

end PeriodicBands
