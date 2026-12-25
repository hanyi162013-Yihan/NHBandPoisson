module

public import PeriodicBands.FairScalarSmallBall
public import EllipticLaw.Appendix.BernoulliSubsets

/-! # Scalar small balls for the actual independent fair-bit product law -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

def fairChoiceParameter : unitInterval := ⟨1 / 2, by norm_num⟩

def subsetBits {k : ℕ} (s : Finset (Fin k)) : Fin k → Bool :=
  fun i => decide (i ∈ s)

theorem sampledSubset_subsetBits {k : ℕ} (s : Finset (Fin k)) :
    EllipticLaw.sampledSubset (subsetBits s) = s := by
  ext i
  simp [EllipticLaw.sampledSubset, subsetBits]

theorem subsetBits_sampledSubset {k : ℕ} (ω : Fin k → Bool) :
    subsetBits (EllipticLaw.sampledSubset ω) = ω := by
  funext i
  cases h : ω i <;> simp [subsetBits, EllipticLaw.sampledSubset, h]

theorem fair_bit_singleton (b : Bool) :
    bernoulliMeasure true false fairChoiceParameter {b} = (2 : ENNReal)⁻¹ := by
  cases b <;> norm_num [bernoulliMeasure_apply, fairChoiceParameter,
    unitInterval.toNNReal, unitInterval.symm]
  all_goals
    apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
    norm_num
    rfl

theorem sampledSubset_fair_measurePreserving (k : ℕ) :
    MeasurePreserving (EllipticLaw.sampledSubset (ι := Fin k))
      (EllipticLaw.subsetSamplingMeasure fairChoiceParameter) (fairSubsetMeasure k) := by
  refine ⟨measurable_of_finite _, Measure.ext_of_singleton (fun s => ?_)⟩
  rw [Measure.map_apply (measurable_of_finite _) (measurableSet_singleton s)]
  have hpre : EllipticLaw.sampledSubset ⁻¹' {s} = {subsetBits s} := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    constructor
    · intro h
      rw [← subsetBits_sampledSubset ω, h]
    · rintro rfl
      exact sampledSubset_subsetBits s
  rw [hpre]
  simp [EllipticLaw.subsetSamplingMeasure, Measure.pi_singleton, fair_bit_singleton,
    fairSubsetMeasure, ENNReal.inv_pow]

theorem fair_product_scalar_smallBall {k : ℕ} (a : Fin k → ℝ) {u β : ℝ}
    (hβ : 0 < β) (ha : ∀ i, β ≤ a i) :
    (EllipticLaw.subsetSamplingMeasure fairChoiceParameter).real
      {ω | u ≤ EllipticLaw.sampledMass a ω ∧ EllipticLaw.sampledMass a ω < u + β} ≤
      Real.sqrt 2 / Real.sqrt (k + 1) := by
  have hmp := sampledSubset_fair_measurePreserving k
  have hMeas : MeasurableSet {s : Finset (Fin k) | u ≤ ∑ i ∈ s, a i ∧ ∑ i ∈ s, a i < u + β} :=
    (Set.toFinite _).measurableSet
  have he := hmp.measure_preimage hMeas.nullMeasurableSet
  have hr := congrArg ENNReal.toReal he
  simp only [Set.preimage_setOf_eq, ← EllipticLaw.sampledMass_eq_sum_subset] at hr
  exact hr.trans_le (fair_subset_scalar_smallBall a hβ ha)

end PeriodicBands
