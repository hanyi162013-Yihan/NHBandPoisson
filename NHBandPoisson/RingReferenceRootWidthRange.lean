module

public import NHBandPoisson.PinnedRingGibbsRootWidthLimit
public import NHBandPoisson.RingLogMassRangeKuiperLaw

/-! The log-mass range and its threshold probabilities converge under
the root-width length condition of the localized moment comparison. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace NHBandPoisson

open PlanarPoissonSample

theorem tendsto_positiveRingReferenceLogMassRangeLaw_of_rootWidth
    (z : ℂ) (hBulk : ‖z‖ ^ 2 < 1)
    (k W : ℕ → ℕ) (hk : ∀ n, 2 ≤ k n+1) (hK : Tendsto k atTop atTop)
    (a : ∀ n, Fin (W n)) (hW : ∀ n, 31 ≤ W n)
    (hWidth : Tendsto (fun n ↦ (W n:ℝ)) atTop atTop)
    (hScale : Tendsto (fun n ↦ ((k n+1:ℕ):ℝ)/Real.sqrt (W n:ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ (positiveRingReferenceProbabilityLaw (k n) (a n) z hBulk (hW n)).map
      (fun y ↦ Real.sqrt ((W n:ℝ)/((k n+1:ℕ):ℝ))*ringLogMassRange y))
      atTop (𝓝 (quadraticRingBridgeRangeLaw (‖z‖^2) (sq_nonneg ‖z‖) hBulk)) :=
  tendsto_ringLogMassRangeLaw_of_path (fun _ ↦ Nat.zero_lt_succ _) (fun _ ↦ Real.sqrt_nonneg _)
    (tendsto_positiveRingReferenceInterpolatedPathLaw_of_rootWidth z hBulk k W hk hK a hW hWidth hScale)

theorem tendsto_positiveRingReferenceLogMassRangeTail_of_rootWidth
    (z : ℂ) (hBulk : ‖z‖ ^ 2 < 1)
    (k W : ℕ → ℕ) (hk : ∀ n, 2 ≤ k n+1) (hK : Tendsto k atTop atTop)
    (a : ∀ n, Fin (W n)) (hW : ∀ n, 31 ≤ W n)
    (hWidth : Tendsto (fun n ↦ (W n:ℝ)) atTop atTop)
    (hScale : Tendsto (fun n ↦ ((k n+1:ℕ):ℝ)/Real.sqrt (W n:ℝ)) atTop (𝓝 0))
    (x : ℝ) :
    Tendsto (fun n ↦ ((positiveRingReferenceProbabilityLaw (k n) (a n) z hBulk (hW n)).map
      (fun y ↦ Real.sqrt ((W n:ℝ)/((k n+1:ℕ):ℝ))*ringLogMassRange y) : Measure ℝ).real (Ioi x))
      atTop (𝓝 (poissonSwitchBridgeKuiperTail (x/quadraticRingBridgeScale (‖z‖^2)))) :=
  tendsto_measureReal_quadraticRingBridgeRangeLaw_tail (sq_nonneg ‖z‖) hBulk
    (tendsto_positiveRingReferenceLogMassRangeLaw_of_rootWidth z hBulk k W hk hK a hW hWidth hScale) x

end NHBandPoisson
