module

public import NHBandPoisson.PoissonRatioDeviation

/-! Two-sided exponential moments of the log block mass ratio. The scale
τ is the block distance divided by Wα, where α = 2(1−q)/3. -/

@[expose] public noncomputable section

open MeasureTheory Metric Set Filter
open scoped ENNReal Matrix

namespace NHBandPoisson

variable {W n : ℕ}


/-- A uniform additive tolerance in the coefficient of τ, simultaneously
for all tilts in the closed unit interval and their negatives. -/
def PoissonRatioSharpMGF (δ : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ D > 0, ∀ᶠ W : ℕ in atTop, ∀ n : ℕ, 2 ≤ n → n ≤ W^2 →
    ∀ z ∈ bulk δ, ∀ i : Site W n, ∀ j : Fin n, ∀ p : ℝ, |p| ≤ 1 →
    let τ := poissonColumnTime i j z
    let F := fun X ↦ Real.exp (-p * openColumnLogRatio i j z X)
    let μ := openMatrixLaw W n
    Integrable F μ ∧
    Real.exp (τ * ((p^2-p)/2 - ε) - D) / 2 ≤ (∫ X, F X ∂μ) ∧
    (∫ X, F X ∂μ) ≤ 2 * Real.exp (τ * ((p^2-p)/2 + ε) + D)

end NHBandPoisson

