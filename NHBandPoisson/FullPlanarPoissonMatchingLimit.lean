module

public import NHBandPoisson.BorelWindowPoissonMatchingLimit
public import NHBandPoisson.FullPlanarPoissonMatching

/-! Fixed-window spatial matching to the restriction of an entire
Poisson sample with its exact unit planar law. -/

@[expose] public section

open MeasureTheory Metric Set Filter
open scoped Topology

namespace NHBandPoisson

def BulkBorelWindowFullPlanarPoissonMatchingLimit (μ : ∀ W L : ℕ, Measure (BandMatrix W L)) : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < 1 →
    ∀ W L : ℕ → ℕ, (∀ n, 1 ≤ W n) → (∀ n, 4 ≤ L n) →
      Tendsto (fun n ↦ W n * L n) atTop atTop →
      Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n * L n)) atTop (𝓝 0) →
      ∀ U : Set ℂ, MeasurableSet U → ∀ k : ℕ, U ⊆ ball (0:ℂ) k →
        ∀ r > 0, ∀ ε > 0, ∀ᶠ n in atTop, ∀ z ∈ bulk δ,
          let s := Real.sqrt (((W n * L n:ℕ):ℝ) * bulkMeanDensityLimit (W n) z)
          FullPlanarWindowPoissonMatching (μ (W n) (L n)) s z U k r ε

theorem bulkBorelWindowFullPlanarPoissonMatchingLimit_of_counts
    {μ : ∀ W L : ℕ, Measure (BandMatrix W L)} [∀ W L, IsProbabilityMeasure (μ W L)]
    (hCount : BulkPoissonBorelWindowCountVariationLimit μ bulkMeanDensityLimit)
    (hNull : ∀ W L : ℕ, 0 < W → 0 < L → ∀ s > 0, ∀ z : ℂ, ∀ B : Set ℂ,
      MeasurableSet B → volume B = 0 → ∀ᵐ A ∂μ W L, scaledBandWindowCount s z B A = 0)
    (hLower : ∀ δ : ℝ, 0 < δ → δ < 1 →
      ∃ c > 0, ∀ W : ℕ, 1 ≤ W → ∀ z ∈ bulk δ, c ≤ bulkMeanDensityLimit W z) :
    BulkBorelWindowFullPlanarPoissonMatchingLimit μ := by
  intro δ hδ hδ' W L hW hL hN hScale U hU k hUk r hr ε hε
  obtain ⟨R,m,cells,hR,hm₀,hSquare,hmR,hEst⟩ :=
    exists_eventually_borelWindowGridCountVariation hCount hδ hδ' W L hW hL hN hScale
      hU (isBounded_ball.subset hUk) hr hε
  obtain ⟨c,hc,hLower⟩ := hLower δ hδ hδ'
  filter_upwards [hEst] with n hn
  intro z hz s
  have hW₀ : 0 < W n := Nat.succ_le_iff.mp (hW n)
  have hL₀ : 0 < L n := (by decide : 0 < 4).trans_le (hL n)
  have hN₀ : 0 < ((W n * L n:ℕ):ℝ) := by exact_mod_cast Nat.mul_pos hW₀ hL₀
  have hs : 0 < s := Real.sqrt_pos_of_pos (mul_pos hN₀ (hc.trans_le (hLower _ (hW n) z hz)))
  exact (fullPlanarWindowPoissonMatching_of_gridCounts _ s z hR.le hm₀ cells hU hSquare k hUk
    (hNull _ _ hW₀ hL₀ s hs z) (hn z hz)).mono hmR le_rfl

end NHBandPoisson
