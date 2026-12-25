module

public import NHBandPoisson.GibbsScoreCubeThirdPowerRates
public import NHBandPoisson.PinnedRingGibbsBridgePathLimit
public import NHBandPoisson.TheoremOneOne

/-! The nonlinear Gibbs bridge limit at a concrete length-to-width scaling. -/

@[expose] public noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace NHBandPoisson

theorem tendsto_pinnedRingGibbsInterpolatedPathLaw_of_thirdPowerWidth
    {q δ L : ℝ} (hq : 0 ≤ q) (hδ : 0 < δ) (hδ' : δ ≤ 1) (hBulk : q ≤ 1-δ) (hL : 0 ≤ L)
    (k : ℕ → ℕ) (hk : ∀ n, 2 ≤ k n+1) (hK : Tendsto k atTop atTop)
    (W : ℕ → ℝ) (hW : ∀ n, 1 ≤ W n) (hWidth : Tendsto W atTop atTop)
    (hgap : ∀ n, L < W n/2)
    (H : ∀ n, RingIncrements (k n+1) → ℝ) (hH : ∀ n, Measurable (H n))
    (hLip : ∀ n y z, H n y-H n z ≤ L*∑ i, |y.val i-z.val i|)
    (hScale : Tendsto (fun n ↦ ((k n+1:ℕ):ℝ)/(W n)^((1:ℝ)/3)) atTop (𝓝 0)) :
    let hq' : q < 1 := by linarith
    let hFin (n : ℕ) := gibbsWeight_lintegral_ne_top (k n) hq hq'.le
      (zero_le_one.trans (hW n)) (hgap n) (hH n) (hLip n)
    Tendsto (fun n ↦ (pinnedRingGibbsProbabilityLaw (k n) q (W n) (H n) (hFin n)).map
      (ringIncrementPathReadout (k n+1) (Real.sqrt (W n/((k n+1:ℕ):ℝ)))))
      atTop (𝓝 (quadraticRingBrownianBridgePathLaw q hq hq')) := by
  obtain ⟨hu,hCubic,hLinear,hTail⟩ :=
    scoreCubeRates_of_thirdPowerWidth hδ hL (fun n ↦ k n+1) W hW hWidth hScale
  exact tendsto_pinnedRingGibbsInterpolatedPathLaw_bridge hq hδ hδ' hBulk hL k hk hK W
    (fun n ↦ (W n)^((1:ℝ)/9)) (fun n ↦ zero_lt_one.trans_le (hW n)) hgap hu
    H hH hLip hCubic hLinear hTail

/-- The normalized positive ring reference law in Theorem 1.1. -/
def positiveRingReferenceProbabilityLaw {W : ℕ} (k : ℕ) (a : Fin W) (z : ℂ)
    (hBulk : ‖z‖ ^ 2 < 1) (hW : 31 ≤ W) : ProbabilityMeasure (RingIncrements (k+1)) :=
  let H (y : RingIncrements (k+1)) := Real.log (positiveRingReference a z y)
  let hGap : (15:ℝ) < (W:ℝ)/2 := by
    have : (31:ℝ) ≤ W := by exact_mod_cast hW
    linarith
  let hFin := gibbsWeight_lintegral_ne_top k (sq_nonneg ‖z‖) hBulk.le
    (Nat.cast_nonneg W) hGap
    (continuous_log_positiveRingReference a z).measurable (log_positiveRingReference_sub_le a z)
  pinnedRingGibbsProbabilityLaw k (‖z‖ ^ 2) W H hFin

theorem tendsto_positiveRingReferenceInterpolatedPathLaw_of_thirdPowerWidth
    (z : ℂ) (hBulk : ‖z‖ ^ 2 < 1)
    (k W : ℕ → ℕ) (hk : ∀ n, 2 ≤ k n+1) (hK : Tendsto k atTop atTop)
    (a : ∀ n, Fin (W n)) (hW : ∀ n, 31 ≤ W n)
    (hWidth : Tendsto (fun n ↦ (W n:ℝ)) atTop atTop)
    (hScale : Tendsto (fun n ↦ ((k n+1:ℕ):ℝ)/(W n:ℝ)^((1:ℝ)/3)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ (positiveRingReferenceProbabilityLaw (k n) (a n) z hBulk (hW n)).map
      (ringIncrementPathReadout (k n+1) (Real.sqrt ((W n:ℝ)/((k n+1:ℕ):ℝ)))))
      atTop (𝓝 (quadraticRingBrownianBridgePathLaw (‖z‖ ^ 2) (sq_nonneg ‖z‖) hBulk)) := by
  have hGap (n : ℕ) : (15:ℝ) < (W n:ℝ)/2 := by
    have : (31:ℝ) ≤ W n := by exact_mod_cast hW n
    linarith
  exact tendsto_pinnedRingGibbsInterpolatedPathLaw_of_thirdPowerWidth
    (sq_nonneg ‖z‖) (show 0 < 1-‖z‖ ^ 2 by linarith) (by nlinarith [sq_nonneg ‖z‖])
    (by ring_nf; exact le_rfl) (by norm_num : (0:ℝ) ≤ 15) k hk hK
    (fun n ↦ (W n:ℝ)) (fun n ↦ by exact_mod_cast ((by decide : 1 ≤ 31).trans (hW n))) hWidth hGap
    (fun n y ↦ Real.log (positiveRingReference (a n) z y))
    (fun n ↦ (continuous_log_positiveRingReference (a n) z).measurable)
    (fun n ↦ log_positiveRingReference_sub_le (a n) z) hScale

end NHBandPoisson
