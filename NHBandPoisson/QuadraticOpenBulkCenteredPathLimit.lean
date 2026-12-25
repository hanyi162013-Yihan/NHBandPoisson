module

public import NHBandPoisson.QuadraticOpenBulkCenteredPathCoupling

/-! The coupled open quadratic model has the same centered functional
bridge limit as the cyclic model. -/

@[expose] public noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace NHBandPoisson

theorem tendsto_quadraticOpenBulkCenteredPathLaw_bridge {q : ℝ} (hq : 0 ≤ q) (hq' : q < 1)
    (k : ℕ → ℕ) (hk : Tendsto k atTop atTop) (W : ℕ → ℝ) (hW : ∀ n, 0 < W n) :
    Tendsto (fun n ↦ quadraticOpenBulkCenteredPathLaw q (W n) (k n))
      atTop (𝓝 (quadraticRingBrownianBridgePathLaw q hq hq')) := by
  have hL : Tendsto (fun n ↦ k n + 1) atTop atTop :=
    tendsto_atTop_mono (fun n ↦ Nat.le_succ (k n)) hk
  have hR := tendsto_quadraticRingInterpolatedPathLaw_bridge hq hq' (fun n ↦ k n + 1)
    (fun _ ↦ Nat.zero_lt_succ _) hL W hW
  choose μ F G hP hF hG hFR hGO hNear using
    fun n ↦ exists_quadraticOpenBulk_centeredPathCoupling hq hq' (hW n) (k n)
  let : ∀ n, IsProbabilityMeasure (μ n) := hP
  have hRing : Tendsto (fun n ↦ observationLaw (μ n) (hF n)) atTop
      (𝓝 (quadraticRingBrownianBridgePathLaw q hq hq')) :=
    hR.congr fun n ↦ ProbabilityMeasure.toMeasure_injective (hFR n).symm
  have hClose (ε : ℝ) (hε : 0 < ε) :
      Tendsto (fun n ↦ (μ n).real {p | ε < dist (F n p) (G n p)}) atTop (𝓝 0) := by
    have hLc : Tendsto (fun n ↦ ((k n + 1 : ℕ) : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp hL
    have hInv : Tendsto (fun n ↦ (((k n + 1 : ℕ) : ℝ))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp hLc
    let D := 81 / ((1 - q) ^ 3 * ε ^ 2)
    have hD : Tendsto (fun n ↦ D * (((k n + 1 : ℕ) : ℝ))⁻¹) atTop (𝓝 0) := by
      simpa only [mul_zero] using hInv.const_mul D
    exact squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ hNear n ε hε)
      (hD.congr fun _ ↦ (div_eq_mul_inv _ _).symm)
  refine (tendsto_observationLaw_of_dist_tendsto_zero μ hF hG hRing hClose).congr fun n ↦ ?_
  apply ProbabilityMeasure.toMeasure_injective
  exact hGO n

end NHBandPoisson
