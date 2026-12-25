module

public import NHBandPoisson.GibbsScoreCubeLogWidthRates
public import NHBandPoisson.PinnedRingGibbsThirdPowerLimit
public import Mathlib.Analysis.Complex.ExponentialBounds

/-! The Gibbs reference functional limit with a logarithmic score cutoff. -/

@[expose] public noncomputable section

open Filter
open scoped Topology

namespace NHBandPoisson

theorem tendsto_pinnedRingGibbsInterpolatedPathLaw_of_logWidth
    {q δ L : ℝ} (hq : 0 ≤ q) (hδ : 0 < δ) (hδ' : δ ≤ 1) (hBulk : q ≤ 1-δ) (hL : 0 ≤ L)
    (k : ℕ → ℕ) (hk : ∀ n, 2 ≤ k n+1) (hK : Tendsto k atTop atTop)
    (W : ℕ → ℝ) (hW : ∀ n, Real.exp 1 ≤ W n) (hgap : ∀ n, L < W n/2)
    (H : ∀ n, RingIncrements (k n+1) → ℝ) (hH : ∀ n, Measurable (H n))
    (hLip : ∀ n y z, H n y-H n z ≤ L*∑ i, |y.val i-z.val i|)
    (hScale : Tendsto (fun n ↦ ((k n+1:ℕ):ℝ)*(Real.sqrt (Real.log (W n)))^3/Real.sqrt (W n))
      atTop (𝓝 0)) :
    let hq' : q < 1 := by linarith
    let hFin (n : ℕ) := gibbsWeight_lintegral_ne_top (k n) hq hq'.le
      ((Real.exp_pos 1).le.trans (hW n)) (hgap n) (hH n) (hLip n)
    Tendsto (fun n ↦ (pinnedRingGibbsProbabilityLaw (k n) q (W n) (H n) (hFin n)).map
      (ringIncrementPathReadout (k n+1) (Real.sqrt (W n/((k n+1:ℕ):ℝ)))))
      atTop (𝓝 (quadraticRingBrownianBridgePathLaw q hq hq')) := by
  obtain ⟨hu,hCubic,hLinear,hTail⟩ :=
    scoreCubeRates_of_logWidth hδ hL (fun n ↦ k n+1) W hW hScale
  exact tendsto_pinnedRingGibbsInterpolatedPathLaw_bridge hq hδ hδ' hBulk hL k hk hK W
    (fun n ↦ 2*Real.log (W n)) (fun n ↦ (Real.exp_pos 1).trans_le (hW n)) hgap hu
    H hH hLip hCubic hLinear hTail

theorem tendsto_positiveRingReferenceInterpolatedPathLaw_of_logWidth
    (z : ℂ) (hBulk : ‖z‖ ^ 2 < 1)
    (k W : ℕ → ℕ) (hk : ∀ n, 2 ≤ k n+1) (hK : Tendsto k atTop atTop)
    (a : ∀ n, Fin (W n)) (hW : ∀ n, 31 ≤ W n)
    (hScale : Tendsto
      (fun n ↦ ((k n+1:ℕ):ℝ)*(Real.sqrt (Real.log (W n:ℝ)))^3/Real.sqrt (W n:ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ (positiveRingReferenceProbabilityLaw (k n) (a n) z hBulk (hW n)).map
      (ringIncrementPathReadout (k n+1) (Real.sqrt ((W n:ℝ)/((k n+1:ℕ):ℝ)))))
      atTop (𝓝 (quadraticRingBrownianBridgePathLaw (‖z‖ ^ 2) (sq_nonneg ‖z‖) hBulk)) := by
  have hWidth (n : ℕ) : (31:ℝ) ≤ W n := by exact_mod_cast hW n
  exact tendsto_pinnedRingGibbsInterpolatedPathLaw_of_logWidth
    (sq_nonneg ‖z‖) (show 0 < 1-‖z‖ ^ 2 by linarith) (by nlinarith [sq_nonneg ‖z‖])
    (by ring_nf; exact le_rfl) (by norm_num : (0:ℝ) ≤ 15) k hk hK
    (fun n ↦ (W n:ℝ)) (fun n ↦ Real.exp_one_lt_three.le.trans (by linarith [hWidth n]))
    (fun n ↦ by linarith [hWidth n])
    (fun n y ↦ Real.log (positiveRingReference (a n) z y))
    (fun n ↦ (continuous_log_positiveRingReference (a n) z).measurable)
    (fun n ↦ log_positiveRingReference_sub_le (a n) z) hScale

end NHBandPoisson
