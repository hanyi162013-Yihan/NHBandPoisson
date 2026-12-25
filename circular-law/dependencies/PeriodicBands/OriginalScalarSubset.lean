module

public import PeriodicBands.OriginalRealSmallBallRate
public import PeriodicBands.OriginalDeepCutProbability

/-! # Small balls when only a subset of real coefficients is large

The other original coordinates are conditioned out through a proved
product-space splitting. They contribute an arbitrary shift, so the same
concentration constant depends only on the number of tested coordinates.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2500000

def RealScalarConcentration (L : RealEntryLaw) (c C : ℝ) : Prop :=
  ∀ k : ℕ, 0 < k → ∀ a : Fin k → ℝ, ∀ β u : ℝ, 0 < β → (∀ i, β ≤ |a i|) →
    (Measure.pi (fun _ : Fin k => L.law)).real {x | |realLinearForm a x - u| < c * β} ≤ C / Real.sqrt k

theorem RealEntryLaw.exists_realScalarConcentration (L : RealEntryLaw) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ RealScalarConcentration L c C :=
  L.real_scalar_smallBall_sqrt_bound

theorem RealScalarConcentration.finite_index {L : RealEntryLaw} {c C : ℝ}
    (hSmall : RealScalarConcentration L c C) {ι : Type*} [Fintype ι] [Nonempty ι]
    (a : ι → ℝ) {β u : ℝ} (hβ : 0 < β) (ha : ∀ i, β ≤ |a i|) :
    (Measure.pi (fun _ : ι => L.law)).real {x | |realLinearForm a x - u| < c * β} ≤
      C / Real.sqrt (Fintype.card ι) := by
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  let f : (ι → ℝ) → Fin (Fintype.card ι) → ℝ := fun x j => x (e j)
  have hmp := iid_coordinate_restriction_measurePreserving L.law e e.injective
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
  change (Measure.pi (fun _ : ι => L.law)).real (f ⁻¹' _) = _ at hEq
  rw [hSet] at hEq
  exact hEq.trans_le (hSmall _ Fintype.card_pos _ β u hβ (fun j => ha (e j)))

theorem realLinearForm_split {ι : Type*} [Fintype ι] (p : ι → Prop) [DecidablePred p]
    (a x : ι → ℝ) : realLinearForm a x =
      realLinearForm (fun i : {i // p i} => a i) (fun i => x i) +
      realLinearForm (fun i : {i // ¬p i} => a i) (fun i => x i) := by
  exact (Fintype.sum_subtype_add_sum_subtype p (fun i => a i * x i)).symm

theorem RealScalarConcentration.subset {L : RealEntryLaw} {c C : ℝ}
    (hSmall : RealScalarConcentration L c C) {ι : Type*} [Fintype ι]
    (a : ι → ℝ) (s : Finset ι) (hs : s.Nonempty) {β u : ℝ}
    (hβ : 0 < β) (ha : ∀ i ∈ s, β ≤ |a i|) :
    (Measure.pi (fun _ : ι => L.law)).real {x | |realLinearForm a x - u| < c * β} ≤
      C / Real.sqrt s.card := by
  classical
  letI : Nonempty s := hs.coe_sort
  let e : (ι → ℝ) ≃ᵐ (({i // i ∉ s} → ℝ) × (s → ℝ)) :=
    (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => ℝ) (fun i => i ∈ s)).trans MeasurableEquiv.prodComm
  let μA := Measure.pi (fun _ : s => L.law)
  let μO := Measure.pi (fun _ : {i // i ∉ s} => L.law)
  have hFI : Subtype.fintype (fun i : ι => i ∈ s) = Finset.Subtype.fintype s := Subsingleton.elim _ _
  have hSplit := measurePreserving_piEquivPiSubtypeProd (fun _ : ι => L.law) (fun i => i ∈ s)
  rw [hFI] at hSplit
  have hmp : MeasurePreserving e (Measure.pi (fun _ : ι => L.law)) (μO.prod μA) := by
    have hRaw := (Measure.measurePreserving_swap
      (μ := Measure.pi (fun _ : s => L.law))
      (ν := Measure.pi (fun _ : {i // i ∉ s} => L.law))).comp hSplit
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
    simpa using hSmall.finite_index (fun i : s => a i) (u := u - realLinearForm (fun i : {i // i ∉ s} => a i) x)
      hβ (fun i => ha i i.property)
  have hProb := congrArg ENNReal.toReal (hInv.measure_preimage hE0.nullMeasurableSet)
  change (μO.prod μA).real E = (Measure.pi (fun _ : ι => L.law)).real E0 at hProb
  rw [← hProb, product_event_real_eq_integral_sections μO μA hE]
  have h := integral_mono (section_probability_integrable μO μA hE) (integrable_const _ ) hSection
  simpa using h

end PeriodicBands
