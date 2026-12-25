module

public import NHBandPoisson.PoissonPrefactorSignInterior
public import NHBandPoisson.PoissonPrefactorLocalTail

/-! Appendix B.4, Step 6. The sign window and the exceptional layers are fixed
before the width is chosen. -/

@[expose] public noncomputable section

open Filter Set
open scoped Topology

namespace NHBandPoisson

/-- A fixed interior layer for every geometrically decaying pin profile with
vanishing uniform error. -/
theorem poisson_fixed_interior_score
    {δ θ A : ℝ} (hδ : 0<δ) (hδ' : δ<1)
    (hθ : θ∈Ico (0:ℝ) 1) (hA : 0≤A) {f : ℕ → ℝ} (hf : Tendsto f atTop (𝓝 0)) :
    ∃ d : ℕ, ∀ᶠ W : ℕ in atTop, ∀ n : ℕ, n+1≤W^2 → ∀ q∈Icc 0 (1-δ),
      ∀ (r : Fin (n+1)) (y : Fin n → ℝ),
      (∀ i, |y i| ≤ f W + A*θ^growingDensityPinBondDepth r i) →
      ∀ i, d≤growingDensityPinBondDepth r i → ∀ b,
        |growingDensityPinnedBranchLogScore W r b q y i| ≤ 1/64 :=
  probe_fixed_interior_of_row_tail poisson_fixed_row_tail hδ hδ' hθ hA hf

theorem poisson_fixed_flat_score : ProbeFixedFlatScore :=
  probe_fixed_flat_score_of_row_tail poisson_fixed_row_tail

end NHBandPoisson
