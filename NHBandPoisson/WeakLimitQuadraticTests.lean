module

public import NHBandPoisson.DensitySquareMomentFromContinuousTests
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-! Bounded continuous tests preserve the two Cauchy–Schwarz bounds
under joint weak convergence, with vanishing comparison errors. -/

@[expose] public noncomputable section

open Filter MeasureTheory
open scoped Topology BoundedContinuousFunction

namespace NHBandPoisson

theorem abs_integral_comparison_of_tendsto_probabilityMeasure
    {X : Type*} [MeasurableSpace X] [TopologicalSpace X] [OpensMeasurableSpace X]
    {P Q : ℕ → ProbabilityMeasure X} {P₀ Q₀ : ProbabilityMeasure X}
    (hP : Tendsto P atTop (𝓝 P₀)) (hQ : Tendsto Q atTop (𝓝 Q₀))
    {C B : ℝ} {d : ℕ → ℝ} (hd : Tendsto d atTop (𝓝 0)) (g : BoundedContinuousFunction X ℝ)
    (h : ∀ᶠ n in atTop,
      |∫ x, g x ∂(P n : Measure X)| ≤ 2 * B * d n + C * Real.sqrt (∫ x, g x ^ 2 ∂(Q n : Measure X)) ∧
      |∫ x, g x ∂(Q n : Measure X)| ≤ C * Real.sqrt ((∫ x, g x ^ 2 ∂(P n : Measure X)) + 2 * B ^ 2 * d n)) :
    |∫ x, g x ∂(P₀ : Measure X)| ≤ C * Real.sqrt (∫ x, g x ^ 2 ∂(Q₀ : Measure X)) ∧
      |∫ x, g x ∂(Q₀ : Measure X)| ≤ C * Real.sqrt (∫ x, g x ^ 2 ∂(P₀ : Measure X)) := by
  have hP₁ := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hP g
  have hQ₁ := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hQ g
  have hP₂ := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hP (g ^ 2)
  have hQ₂ := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hQ (g ^ 2)
  simp only [BoundedContinuousFunction.pow_apply] at hP₂ hQ₂
  have hε := hd.const_mul (2 * B)
  have hε₂ := hd.const_mul (2 * B ^ 2)
  rw [mul_zero] at hε hε₂
  have hR := hε.add (((Real.continuous_sqrt.tendsto _).comp hQ₂).const_mul C)
  have hL := ((Real.continuous_sqrt.tendsto _).comp (hP₂.add hε₂)).const_mul C
  simp only [zero_add, add_zero] at hR hL
  have hPabs := continuous_abs.continuousAt.tendsto.comp hP₁
  have hQabs := continuous_abs.continuousAt.tendsto.comp hQ₁
  exact ⟨le_of_tendsto_of_tendsto hPabs hR (h.mono fun _ hn ↦ hn.1),
    le_of_tendsto_of_tendsto hQabs hL (h.mono fun _ hn ↦ hn.2)⟩

end NHBandPoisson
