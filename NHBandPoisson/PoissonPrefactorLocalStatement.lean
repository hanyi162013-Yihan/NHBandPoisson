module

public import NHBandPoisson.PoissonPrefactorBound

/-! Fixed-tolerance concentration for a branch of the pinned path. -/

@[expose] public noncomputable section

open Filter

namespace NHBandPoisson

/-- For a fixed tolerance the row needs only a fixed distance from the pin
and the two endpoints. The padding is measured using the auxiliary parameter
`B` in `ProbeInteriorRow` and is independent of the actual width `W`. -/
def ProbeFixedRowTail : Prop :=
  ∀ δ : ℝ, 0<δ → δ<1 → ∀ D : ℝ, 0≤D → ∀ ε : ℝ, 0<ε → ε≤2 →
    ∃ B : ℕ, ∀ᶠ W : ℕ in atTop,
    ∀ n : ℕ, n+1 ≤ W^2 →
    ∀ (r : Fin (n+1)) (b : Bool) (κ : OpenPathEdgeAssignment n) (q : ℝ),
    0≤q → q≤1-δ → ∀ y : Fin n → ℝ, (∀ e, |y e|≤D) →
    ∀ i, ProbeInteriorRow B r i →
    (∑ z∈growingDensityPinnedFeasibleTables W r,
      if kernelReferenceRowBad W q ε (kernelReferenceRowsOfTable z i)
      then growingDensityPinnedFixedSignTableProbability W r b κ q y z else 0) ≤
        (W:ℝ)^((-1:ℝ)-2)

end NHBandPoisson
