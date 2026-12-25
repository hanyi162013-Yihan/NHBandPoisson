module

public import NHBandPoisson.UnitExponentialMoments
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Independence.InfinitePi

/-! Thresholds on distinct coordinates of an iid exponential sequence
give independent Bernoulli variables with explicit tail probabilities. -/

@[expose] public section

noncomputable section

open Function MeasureTheory ProbabilityTheory Set unitInterval
open scoped ENNReal

namespace NHBandPoisson

def unitExponentialThresholdParameter (t : ℝ) : Set.Icc (0 : ℝ) 1 :=
  ⟨Real.exp (-max t 0), (Real.exp_pos _).le,
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (le_max_right _ _))⟩

theorem real_unitExp_Ioi_eq_thresholdParameter (t : ℝ) :
    (expMeasure 1).real (Ioi t) = (unitExponentialThresholdParameter t : ℝ) := by
  rw [← compl_Iic, measureReal_compl measurableSet_Iic, ← ProbabilityTheory.cdf_eq_real, cdf_expMeasure_eq zero_lt_one]
  by_cases ht : 0 ≤ t
  · simp [unitExponentialThresholdParameter, ht, max_eq_left ht]
  · simp [unitExponentialThresholdParameter, ht, max_eq_right (le_of_not_ge ht)]

theorem measurable_unitExponentialThreshold (t : ℝ) : Measurable (fun x : ℝ ↦ decide (t < x)) := by
  apply measurable_to_bool
  change MeasurableSet {x : ℝ | decide (t < x) = true}
  rw [show {x : ℝ | decide (t < x) = true} = Ioi t by ext x; simp]
  exact measurableSet_Ioi

theorem map_unitExp_threshold_eq_bernoulli (t : ℝ) :
    (expMeasure 1).map (fun x : ℝ ↦ decide (t < x)) =
      bernoulliMeasure true false (unitExponentialThresholdParameter t) := by
  let T (x : ℝ) := decide (t < x)
  have hT : Measurable T := measurable_unitExponentialThreshold t
  have hTrue : T ⁻¹' {true} = Ioi t := by ext x; simp [T]
  have hFalse : T ⁻¹' {false} = (Ioi t)ᶜ := by ext x; simp [T]
  have : IsProbabilityMeasure ((expMeasure 1).map T) :=
    (Measure.isProbabilityMeasure_map_iff hT.aemeasurable).mpr inferInstance
  change (expMeasure 1).map T = _
  apply ext_iff_measureReal_singleton.mpr
  intro b
  cases b
  · rw [map_measureReal_apply hT (measurableSet_singleton false), hFalse, measureReal_compl measurableSet_Ioi,
      real_unitExp_Ioi_eq_thresholdParameter]
    simp [bernoulliMeasure_real_apply _ (measurableSet_singleton false)]
  · rw [map_measureReal_apply hT (measurableSet_singleton true), hTrue, real_unitExp_Ioi_eq_thresholdParameter]
    simp [bernoulliMeasure_real_apply _ (measurableSet_singleton true)]

theorem map_orderedUnitExp_thresholds_eq_pi {k : ℕ} (r : Fin k → ℕ) (hr : Injective r)
    (t : Fin k → ℝ) :
    (Measure.infinitePi (fun _ : ℕ ↦ expMeasure 1)).map (fun x j ↦ decide (t j < x (r j))) =
      Measure.pi (fun j ↦ bernoulliMeasure true false (unitExponentialThresholdParameter (t j))) := by
  let T (x : Fin k → ℝ) (j : Fin k) := decide (t j < x j)
  let S (x : ℕ → ℝ) (j : Fin k) := x (r j)
  have hS : Measurable S := measurable_pi_iff.mpr fun j ↦ measurable_pi_apply (r j)
  have hT : Measurable T := measurable_pi_iff.mpr fun j ↦
    (measurable_unitExponentialThreshold (t j)).comp (measurable_pi_apply j)
  change (Measure.infinitePi (fun _ : ℕ ↦ expMeasure 1)).map (T ∘ S) = _
  rw [← Measure.map_map hT hS, show (Measure.infinitePi (fun _ : ℕ ↦ expMeasure 1)).map S =
      Measure.pi (fun _ : Fin k ↦ expMeasure 1) by
    change (Measure.infinitePi (fun _ : ℕ ↦ expMeasure 1)).map (fun x j ↦ x (r j)) = _
    rw [Measure.map_infinitePi_infinitePi_of_inj hr, Measure.infinitePi_eq_pi]]
  exact (measurePreserving_pi _ _ fun j ↦ ⟨measurable_unitExponentialThreshold (t j),
    map_unitExp_threshold_eq_bernoulli (t j)⟩).map_eq

end NHBandPoisson
