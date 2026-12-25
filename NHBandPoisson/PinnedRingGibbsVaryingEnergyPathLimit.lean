module

public import NHBandPoisson.PinnedRingGibbsSublinearWidthLimit
public import NHBandPoisson.CyclicGaussianBridgeVaryingEnergy

/-! The sublinear Gibbs bridge converges at any convergent sequence
of bulk energies, with the variance evaluated at the limiting energy. -/

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped Topology ENNReal

namespace NHBandPoisson

theorem tendsto_ringIncrementPathReadout_of_totalVariation_varyingEnergy
    (q : ℕ → ℝ) {q₀ δ : ℝ} (hq₀ : 0 ≤ q₀) (hq₀' : q₀ < 1) (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (hq : ∀ n, 0 ≤ q n) (hBulk : ∀ᶠ n in atTop, q n ≤ 1 - δ) (hQL : Tendsto q atTop (𝓝 q₀))
    (k : ℕ → ℕ) (hk : Tendsto k atTop atTop) (W : ℕ → ℝ) (hW : ∀ n, 0 < W n)
    (P : ∀ n, ProbabilityMeasure (RingIncrements (k n + 1)))
    (hTV : Tendsto (fun n ↦ tvDist (P n : Measure (RingIncrements (k n + 1)))
      (quadraticRingGaussianIncrementLaw (q n) (W n) (k n) : Measure (RingIncrements (k n + 1)))) atTop (𝓝 0)) :
    Tendsto (fun n ↦ (P n).map
      (ringIncrementPathReadout (k n + 1) (Real.sqrt (W n / ((k n + 1 : ℕ) : ℝ))))) atTop
      (𝓝 (quadraticRingBrownianBridgePathLaw q₀ hq₀ hq₀')) := by
  let T (n : ℕ) := ringIncrementPathReadout (k n + 1) (Real.sqrt (W n / ((k n + 1 : ℕ) : ℝ)))
  let Q (n : ℕ) := quadraticRingGaussianIncrementLaw (q n) (W n) (k n)
  let a (n : ℕ) := min (q n) (1 - δ)
  have ha (n : ℕ) : 0 ≤ a n := le_min (hq n) (sub_nonneg.mpr hδ')
  have hA (n : ℕ) : a n ≤ 1 - δ := min_le_right _ _
  have hEq : ∀ᶠ n in atTop, q n = a n := hBulk.mono fun _ hn ↦ (min_eq_left hn).symm
  have hAL : Tendsto a atTop (𝓝 q₀) := hQL.congr' hEq
  have hGaussian := tendsto_quadraticRingInterpolatedPathLaw_bridge_of_varyingEnergy
    a hq₀ hq₀' hδ hδ' ha hA hAL k hk W hW
  refine tendsto_probabilityMeasure_map_of_tvDist_tendsto_zero P Q T
    (fun _ ↦ (continuous_ringIncrementPathReadout _ _).measurable) hTV (hGaussian.congr' ?_)
  filter_upwards [hEq] with n h
  rw [← h]
  exact (quadraticRingGaussianIncrementLaw_map_path (q n) (W n) (k n)).symm

theorem tendsto_pinnedRingGibbsInterpolatedPathLaw_of_sublinearWidth_varyingEnergyAndSlope
    (q : ℕ → ℝ) {q₀ δ : ℝ} (hq₀ : 0 ≤ q₀) (hq₀' : q₀ < 1)
    (hq : ∀ n, 0 ≤ q n) (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (hBulk : ∀ᶠ n in atTop, q n ≤ 1 - δ) (hQL : Tendsto q atTop (𝓝 q₀))
    (k : ℕ → ℕ) (hk : ∀ n, 2 ≤ k n + 1) (hK : Tendsto k atTop atTop)
    (W L : ℕ → ℝ) (hW : ∀ n, 0 < W n) (hL : ∀ n, 0 ≤ L n) (hWidth : Tendsto W atTop atTop)
    (H : ∀ n, RingIncrements (k n + 1) → ℝ) (hH : ∀ n, Measurable (H n))
    (hLip : ∀ n y z, H n y - H n z ≤ L n * ∑ i, |y.val i - z.val i|)
    (hFin : ∀ n, (∫⁻ y, gibbsWeight (q n) (W n) (H n) y ∂pinnedIncrementMeasure (k n)) ≠ ∞)
    (hScale : Tendsto (fun n ↦ ((k n + 1 : ℕ) : ℝ) / W n) atTop (𝓝 0))
    (hSlope : Tendsto (fun n ↦ ((k n + 1 : ℕ) : ℝ) * L n ^ 2 / W n) atTop (𝓝 0)) :
    Tendsto (fun n ↦ (pinnedRingGibbsProbabilityLaw (k n) (q n) (W n) (H n) (hFin n)).map
      (ringIncrementPathReadout (k n + 1) (Real.sqrt (W n / ((k n + 1 : ℕ) : ℝ))))) atTop
      (𝓝 (quadraticRingBrownianBridgePathLaw q₀ hq₀ hq₀')) :=
  tendsto_ringIncrementPathReadout_of_totalVariation_varyingEnergy
    q hq₀ hq₀' hδ hδ' hq hBulk hQL k hK W hW _
    (tendsto_tvDist_pinnedRingGibbsProbabilityLaw_of_sublinearWidth_varyingEnergyAndSlope
      q hq hδ hδ' hBulk k hk W L hW hL hWidth H hH hLip hFin hScale hSlope)

end NHBandPoisson
