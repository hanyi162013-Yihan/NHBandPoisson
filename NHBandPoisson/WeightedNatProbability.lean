module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

/-! Normalized nonnegative summable weights define a real probability
law on the natural numbers and give its integral formula. -/

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal

namespace NHBandPoisson

def weightedNatProbability (w : ℕ → ℝ) (h₀ : ∀ k, 0 ≤ w k)
    (hS : Summable w) (h₁ : ∑' k, w k = 1) : ProbabilityMeasure ℕ :=
  ⟨Measure.count.withDensity (fun k ↦ ENNReal.ofReal (w k)),
    ⟨by rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,lintegral_count,
      ← ENNReal.ofReal_tsum_of_nonneg h₀ hS,h₁,ENNReal.ofReal_one]⟩⟩

theorem integral_weightedNatProbability {w : ℕ → ℝ} (h₀ : ∀ k, 0 ≤ w k)
    (hS : Summable w) (h₁ : ∑' k, w k = 1) {F : ℕ → ℝ}
    (hF : Integrable F (weightedNatProbability w h₀ hS h₁ : Measure ℕ)) :
    (∫ k, F k ∂(weightedNatProbability w h₀ hS h₁ : Measure ℕ)) = ∑' k, w k*F k := by
  let μ := (weightedNatProbability w h₀ hS h₁ : Measure ℕ)
  rw [integral_countable hF]
  apply tsum_congr
  intro k
  have he : μ.real {k} = w k := by
    change (Measure.count.withDensity (fun j ↦ ENNReal.ofReal (w j))).real {k} = _
    rw [measureReal_def,withDensity_apply _ (measurableSet_singleton k),Measure.restrict_singleton,
      lintegral_smul_measure,lintegral_dirac,Measure.count_singleton,one_smul,ENNReal.toReal_ofReal (h₀ k)]
  rw [he,smul_eq_mul]

end NHBandPoisson
