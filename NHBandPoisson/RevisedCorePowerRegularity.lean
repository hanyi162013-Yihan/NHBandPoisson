module

public import NHBandPoisson.PoissonDirectionEndRegularity

/-! Direction regularity for the quantitative form of (6.4). The
margin is chosen before the polynomial order of the error. -/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace NHBandPoisson

def RevisedCorePowerOpen : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < 1 → ∃ c ∈ Ioc (0:ℝ) 1, ∀ K : ℕ, ∃ M : ℕ,
    ∀ W n : ℕ, M ≤ W → 1 ≤ W → W ≤ n → n ≤ W^2 → ∀ w ∈ bulk δ,
    ∀ i : Site W n, ∀ a : Fin n,
      openMatrixLaw W n {X | 1-c < directionEnergy w (revisedCoreOpenWindow i a w X)} ≤
        ENNReal.ofReal (1/(W:ℝ)^K)

def RevisedCorePowerRing : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < 1 → ∃ c ∈ Ioc (0:ℝ) 1, ∀ K : ℕ, ∃ M : ℕ,
    ∀ W n : ℕ, M ≤ W → 1 ≤ W → W ≤ n → n ≤ W^2 → ∀ w ∈ bulk δ,
    ∀ L s : ℕ, ∀ h : s+n ≤ L, L ≤ W^2 → ∀ i : Site W n, ∀ a : Fin n,
      0 < a.val → a.val+1 < n →
      matrixLaw W L {X | 1-c < directionEnergy w
        (directionColumn (boxIntervalSiteEmbedding W s h) i a w X)} ≤
          ENNReal.ofReal (1/(W:ℝ)^K)

end NHBandPoisson
