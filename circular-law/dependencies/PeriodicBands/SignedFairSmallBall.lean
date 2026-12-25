module

public import PeriodicBands.FairProductSmallBall

/-! # Arbitrary real signs in the fair-product scalar small-ball bound

Coordinatewise fair-bit reversal makes each increment positive and preserves
the actual product law. All coefficients may therefore have arbitrary signs.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem fair_bit_not_measurePreserving :
    MeasurePreserving Bool.not (bernoulliMeasure true false fairChoiceParameter)
      (bernoulliMeasure true false fairChoiceParameter) := by
  refine ⟨measurable_of_finite _, Measure.ext_of_singleton (fun b => ?_)⟩
  rw [Measure.map_apply (measurable_of_finite _) (measurableSet_singleton b)]
  have hpre : Bool.not ⁻¹' {b} = {!b} := by
    ext c
    cases b <;> cases c <;> simp
  rw [hpre, fair_bit_singleton, fair_bit_singleton]

def orientFairBit (a : ℝ) (b : Bool) : Bool := if 0 ≤ a then b else !b

def orientFairBits {k : ℕ} (a : Fin k → ℝ) (ω : Fin k → Bool) : Fin k → Bool :=
  fun i => orientFairBit (a i) (ω i)

theorem orientFairBit_measurePreserving (a : ℝ) :
    MeasurePreserving (orientFairBit a) (bernoulliMeasure true false fairChoiceParameter)
      (bernoulliMeasure true false fairChoiceParameter) := by
  change MeasurePreserving (fun b => orientFairBit a b) _ _
  by_cases ha : 0 ≤ a
  · simp only [orientFairBit, if_pos ha]
    exact ⟨measurable_id, Measure.map_id⟩
  · simpa [orientFairBit, ha] using fair_bit_not_measurePreserving

theorem orientFairBits_measurePreserving {k : ℕ} (a : Fin k → ℝ) :
    MeasurePreserving (orientFairBits a) (EllipticLaw.subsetSamplingMeasure fairChoiceParameter)
      (EllipticLaw.subsetSamplingMeasure fairChoiceParameter) := by
  exact measurePreserving_pi (fun _ => bernoulliMeasure true false fairChoiceParameter)
    (fun _ => bernoulliMeasure true false fairChoiceParameter) (fun i => orientFairBit_measurePreserving (a i))

def orientationShift {k : ℕ} (a : Fin k → ℝ) : ℝ := ∑ i, min (a i) 0

theorem sampledMass_orientation {k : ℕ} (a : Fin k → ℝ) (ω : Fin k → Bool) :
    EllipticLaw.sampledMass a ω = orientationShift a +
      EllipticLaw.sampledMass (fun i => |a i|) (orientFairBits a ω) := by
  simp only [EllipticLaw.sampledMass, orientationShift, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : 0 ≤ a i
  · cases hb : ω i <;> simp [orientFairBits, orientFairBit, hi,
      abs_of_nonneg hi, min_eq_right hi, EllipticLaw.bernoulliBit, hb]
  · have hi' : a i < 0 := lt_of_not_ge hi
    cases hb : ω i <;> simp [orientFairBits, orientFairBit, hi,
      abs_of_neg hi', min_eq_left hi'.le, EllipticLaw.bernoulliBit, hb]

theorem signed_fair_product_scalar_smallBall {k : ℕ} (a : Fin k → ℝ) {u β : ℝ}
    (hβ : 0 < β) (ha : ∀ i, β ≤ |a i|) :
    (EllipticLaw.subsetSamplingMeasure fairChoiceParameter).real
      {ω | |EllipticLaw.sampledMass a ω - u| < β / 2} ≤ Real.sqrt 2 / Real.sqrt (k + 1) := by
  let v := u - orientationShift a - β / 2
  have hMeas : MeasurableSet {ω : Fin k → Bool |
      v ≤ EllipticLaw.sampledMass (fun i => |a i|) ω ∧
      EllipticLaw.sampledMass (fun i => |a i|) ω < v + β} := (Set.toFinite _).measurableSet
  have hmp := orientFairBits_measurePreserving a
  have he := congrArg ENNReal.toReal (hmp.measure_preimage hMeas.nullMeasurableSet)
  have hsub : {ω | |EllipticLaw.sampledMass a ω - u| < β / 2} ⊆
      orientFairBits a ⁻¹' {ω | v ≤ EllipticLaw.sampledMass (fun i => |a i|) ω ∧
        EllipticLaw.sampledMass (fun i => |a i|) ω < v + β} := by
    intro ω hω
    change |EllipticLaw.sampledMass a ω - u| < β / 2 at hω
    have hBounds := abs_lt.mp hω
    have hId := sampledMass_orientation a ω
    change v ≤ _ ∧ _ < v + β
    dsimp only [v]
    constructor <;> linarith
  exact (measureReal_mono (μ := EllipticLaw.subsetSamplingMeasure fairChoiceParameter)
    (h₂ := measure_ne_top _ _) hsub).trans (he.trans_le (fair_product_scalar_smallBall _ hβ ha))

end PeriodicBands
