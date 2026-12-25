module

public import NHBandPoisson.CrossoverScalarFrameLimit
public import NHBandPoisson.CriticalRingMassReadout
public import NHBandPoisson.WeakConvergenceVaryingReadout

/-! The positive scalar reference frame, after exponential
normalization by its finite grid mass, converges to the
integral-one exponential bridge profile. -/

@[expose] public noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace NHBandPoisson

theorem tendsto_crossoverScalarFrameMassPathLaw
    (q : ℕ → ℝ) {q₀ δ τ : ℝ} (hq₀ : 0≤q₀) (hq₀' : q₀<1) (hδ : 0<δ) (hδ' : δ≤1)
    (hq : ∀ n, 0≤q n) (hBulk : ∀ n, q n≤1-δ) (hQL : Tendsto q atTop (𝓝 q₀))
    (l : ℕ → ℕ) (hl : ∀ n, 2≤l n+1) (hL : Tendsto l atTop atTop)
    (W : ℕ → ℝ) (hW : ∀ n, 0<W n) (hWidth : Tendsto W atTop atTop)
    (hτ : 0≤τ) (hRatio : Tendsto (fun n ↦ (l n+1:ℝ)/W n) atTop (𝓝 τ)) :
    Tendsto (fun n ↦
      ((crossoverScalarFrameLaw (l n) (hq n) ((hBulk n).trans (by linarith only [hδ])) (hW n)).map
        (ringIncrementPathReadout (l n+1) 1)).map (ringScaledBlockMassPath (l n+1) 1)) atTop
      (𝓝 ((crossoverBrownianBridgePathLaw (3*τ/(2*(1-q₀)))).map
        (unitIntervalNormalizedExponentialPath 1))) := by
  have hRef := tendsto_crossoverScalarFrameLogPathLaw q hq₀ hq₀' hδ hδ' hq hBulk hQL
    l hl hL W hW hWidth hτ hRatio
  let L (n : ℕ) := l n+1
  have hLen : Tendsto L atTop atTop :=
    tendsto_atTop_mono (fun n ↦ Nat.le_succ (l n)) hL
  exact tendsto_probabilityMeasure_map_of_varying_readout hRef
    (fun n ↦ ringScaledBlockMassPath (L n) 1)
    (fun n ↦ (continuous_ringScaledBlockMassPath (Nat.succ_pos (l n)) 1).measurable)
    (unitIntervalNormalizedExponentialPath 1) (continuous_unitIntervalNormalizedExponentialPath 1)
    (fun θ hθ _ _ hX ↦ tendsto_ringScaledBlockMassPath_of_tendsto (L ∘ θ)
      (fun _ ↦ Nat.succ_pos _) (hLen.comp hθ) tendsto_const_nhds hX)

end NHBandPoisson
