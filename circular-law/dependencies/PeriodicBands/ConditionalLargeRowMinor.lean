module

public import PeriodicBands.LargeRowMinorScaling

/-! # Large original-law row minors after independent outside data -/

@[expose] public section
noncomputable section
open MeasureTheory Matrix
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4000000

theorem FixedEntryConcentration.large_row_minor_independent_outside_data
    {F : Type*} {laws : F → RealEntryLaw} {ell δ p : ℝ}
    (hSmall : FixedEntryConcentration laws ell δ p) (hδ : 0 < δ) (hp : 0 < p) (hp1 : p < 1)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {k : ℕ} (hk : 0 < k) (tags : ℕ → Fin k → F)
    (θ : Ω → ℕ → Fin k → ℝ) (b : Ω → ℕ → Fin k → ℂ)
    (hθMeas : ∀ n j, Measurable (fun ω => θ ω n j))
    (hbMeas : ∀ n j, Measurable (fun ω => b ω n j))
    (hθ : ∀ᵐ ω ∂μ, ∀ n j, ell ≤ θ ω n j) (m : ℕ) :
    (μ.prod (Measure.pi (fun i : Fin (k + m) => Measure.pi (fun j => (laws (tags i.val j)).law)))).real
      {z | ¬HasLargeRowMinor (δ / k)
        (fun i j => ((θ z.1 i.val j * z.2 i j : ℝ) : ℂ) + b z.1 i.val j)} ≤
      Real.exp ((greedyExponentialParameter p / (1 - greedyExponentialParameter p * p)) * (p / (1 - p))) *
        Real.exp (-Real.log (greedyExponentialParameter p) * m) := by
  let ν := Measure.pi (fun i : Fin (k + m) => Measure.pi (fun j => (laws (tags i.val j)).law))
  let E : Set (Ω × (Fin (k + m) → Fin k → ℝ)) :=
    {z | ¬HasLargeRowMinor (δ / k)
      (fun i j => ((θ z.1 i.val j * z.2 i j : ℝ) : ℂ) + b z.1 i.val j)}
  have hMatrix : Measurable (fun z : Ω × (Fin (k + m) → Fin k → ℝ) =>
      (fun i j => ((θ z.1 i.val j * z.2 i j : ℝ) : ℂ) + b z.1 i.val j : Matrix (Fin (k + m)) (Fin k) ℂ)) := by
    apply Measurable.of_eval
    intro i
    apply Measurable.of_eval
    intro j
    exact (Complex.measurable_ofReal.comp (((hθMeas i.val j).comp measurable_fst).mul
      ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp measurable_snd)))).add
        ((hbMeas i.val j).comp measurable_fst)
  have hE : MeasurableSet E := hMatrix ((hasLargeRowMinor_measurableSet (δ / k)).compl)
  rw [product_event_real_eq_integral_sections μ ν hE]
  have hPoint : ∀ᵐ ω ∂μ, ν.real {x | (ω, x) ∈ E} ≤
      Real.exp ((greedyExponentialParameter p / (1 - greedyExponentialParameter p * p)) * (p / (1 - p))) *
        Real.exp (-Real.log (greedyExponentialParameter p) * m) := by
    filter_upwards [hθ] with ω hω
    exact hSmall.original_large_row_minor_exponential hδ hp hp1 hk tags (θ ω) hω (b ω) m
  have h := integral_mono_ae (section_probability_integrable μ ν hE) (integrable_const _) hPoint
  simpa using h

end PeriodicBands
