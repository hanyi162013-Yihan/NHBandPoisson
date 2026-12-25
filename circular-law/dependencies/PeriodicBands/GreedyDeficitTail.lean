module

public import PeriodicBands.GreedyPotentialIteration

/-! # Uniform exponential tails for the finite adaptive deficit process

These are actual finite product-law probability bounds, conditional on the
explicit geometric rejection hypothesis. The constants do not depend on
the initial deficit or the number of trials.
-/

@[expose] public section
noncomputable section
open MeasureTheory
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4000000

theorem greedy_deficit_failure_bound {Ω : Type*} [MeasurableSpace Ω]
    (μ : ℕ → Measure Ω) [∀ n, IsProbabilityMeasure (μ n)] (k : ℕ)
    (bad : (n : ℕ) → (Fin n → Ω) → Ω → Bool)
    (hBad : ∀ n, Measurable (fun z : (Fin n → Ω) × Ω => bad n z.1 z.2))
    {p t : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1) (ht : 1 ≤ t) (htp : t * p < 1)
    (hReject : GreedyConditionalRejectionBound μ k bad p) (n : ℕ) :
    (Measure.pi (fun j : Fin n => μ j.val)).real {x | 0 < greedyDeficitState k bad n x} ≤
      Real.exp ((t / (1 - t * p)) * (p / (1 - p))) * t ^ k * (1 / t) ^ n := by
  classical
  let ν := Measure.pi (fun j : Fin n => μ j.val)
  let E : Set (Fin n → Ω) := {x | 0 < greedyDeficitState k bad n x}
  let W : (Fin n → Ω) → ℝ := fun x => greedyDeficitPotential p t (greedyDeficitState k bad n x)
  have ht0 : 0 ≤ t := zero_le_one.trans ht
  have hE : MeasurableSet E := measurableSet_lt measurable_const (greedyDeficitState_measurable k bad hBad n)
  have hWInt : Integrable W ν := greedyDeficitState_potential_integrable μ k bad hBad hp0 hp1 ht htp n
  have hIndicatorInt : Integrable (E.indicator (fun _ => (1 : ℝ))) ν := (integrable_const _).indicator hE
  have hPoint (x : Fin n → Ω) : E.indicator (fun _ => (1 : ℝ)) x ≤ W x := by
    by_cases hx : x ∈ E
    · rw [Set.indicator_of_mem hx]
      have hNe : greedyDeficitState k bad n x ≠ 0 := Nat.ne_of_gt hx
      change 1 ≤ greedyDeficitPotential p t (greedyDeficitState k bad n x)
      rw [greedyDeficitPotential, if_neg hNe]
      exact greedyDeficitMajorant_lower_bound hp0 hp1 ht htp _
    · rw [Set.indicator_of_notMem hx]
      exact (greedyDeficitPotential_bounds hp0 hp1 ht0 htp _).1
  have hProbability : ν.real E ≤ ∫ x, W x ∂ν := by
    have h := integral_mono hIndicatorInt hWInt hPoint
    simpa only [integral_indicator_const (1 : ℝ) hE, smul_eq_mul, mul_one] using h
  have hIteration := greedy_potential_expectation_iterated μ k bad hBad hp0 hp1 ht htp hReject n
  have hInitial : greedyDeficitPotential p t k ≤ Real.exp ((t / (1 - t * p)) * (p / (1 - p))) * t ^ k :=
    (greedyDeficitPotential_bounds hp0 hp1 ht0 htp k).2.trans (greedyDeficitMajorant_upper_bound hp0 hp1 ht0 htp k)
  apply (hProbability.trans hIteration).trans
  have h := mul_le_mul_of_nonneg_left hInitial (show (0 : ℝ) ≤ (1 / t) ^ n by positivity)
  convert h using 1 <;> ring

theorem greedy_deficit_failure_after_surplus {Ω : Type*} [MeasurableSpace Ω]
    (μ : ℕ → Measure Ω) [∀ n, IsProbabilityMeasure (μ n)] (k : ℕ)
    (bad : (n : ℕ) → (Fin n → Ω) → Ω → Bool)
    (hBad : ∀ n, Measurable (fun z : (Fin n → Ω) × Ω => bad n z.1 z.2))
    {p t : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1) (ht : 1 ≤ t) (htp : t * p < 1)
    (hReject : GreedyConditionalRejectionBound μ k bad p) (m : ℕ) :
    (Measure.pi (fun j : Fin (k + m) => μ j.val)).real {x | 0 < greedyDeficitState k bad (k + m) x} ≤
      Real.exp ((t / (1 - t * p)) * (p / (1 - p))) * (1 / t) ^ m := by
  apply (greedy_deficit_failure_bound μ k bad hBad hp0 hp1 ht htp hReject (k + m)).trans_eq
  have htPos : 0 < t := zero_lt_one.trans_le ht
  have hCancel : t ^ k * (1 / t) ^ k = 1 := by
    rw [← mul_pow]
    simp only [one_div, mul_inv_cancel₀ htPos.ne', one_pow]
  rw [pow_add]
  calc
    _ = Real.exp ((t / (1 - t * p)) * (p / (1 - p))) * (t ^ k * (1 / t) ^ k) * (1 / t) ^ m := by ring
    _ = _ := by rw [hCancel, mul_one]

def greedyExponentialParameter (p : ℝ) : ℝ := (1 + p) / (2 * p)

theorem greedyExponentialParameter_bounds {p : ℝ} (hp : 0 < p) (hp1 : p < 1) :
    1 < greedyExponentialParameter p ∧ greedyExponentialParameter p * p < 1 := by
  have hDen : 0 < 2 * p := by positivity
  constructor
  · apply (lt_div_iff₀ hDen).mpr
    linarith
  · have hIdentity : greedyExponentialParameter p * p = (1 + p) / 2 := by
      dsimp only [greedyExponentialParameter]
      field_simp
      <;> ring
    rw [hIdentity]
    linarith

theorem greedy_deficit_failure_exponential {Ω : Type*} [MeasurableSpace Ω]
    (μ : ℕ → Measure Ω) [∀ n, IsProbabilityMeasure (μ n)] (k : ℕ)
    (bad : (n : ℕ) → (Fin n → Ω) → Ω → Bool)
    (hBad : ∀ n, Measurable (fun z : (Fin n → Ω) × Ω => bad n z.1 z.2))
    {p : ℝ} (hp : 0 < p) (hp1 : p < 1) (hReject : GreedyConditionalRejectionBound μ k bad p) (m : ℕ) :
    (Measure.pi (fun j : Fin (k + m) => μ j.val)).real {x | 0 < greedyDeficitState k bad (k + m) x} ≤
      Real.exp ((greedyExponentialParameter p / (1 - greedyExponentialParameter p * p)) * (p / (1 - p))) *
        Real.exp (-Real.log (greedyExponentialParameter p) * m) := by
  have hBounds := greedyExponentialParameter_bounds hp hp1
  have ht : 0 < greedyExponentialParameter p := zero_lt_one.trans hBounds.1
  have h := greedy_deficit_failure_after_surplus μ k bad hBad hp.le hp1 hBounds.1.le hBounds.2 hReject m
  have hPow : (1 / greedyExponentialParameter p) ^ m = Real.exp (-Real.log (greedyExponentialParameter p) * m) := by
    rw [mul_comm (-Real.log (greedyExponentialParameter p)) (m : ℝ), Real.exp_nat_mul,
      Real.exp_neg, Real.exp_log ht]
    simp only [one_div]
  rwa [hPow] at h

end PeriodicBands
