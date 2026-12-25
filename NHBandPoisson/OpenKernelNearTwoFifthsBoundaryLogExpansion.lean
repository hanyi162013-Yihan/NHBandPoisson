module

public import NHBandPoisson.OpenKernelNearTwoFifthsBoundaryCutoff
public import NHBandPoisson.OpenKernelNearTwoFifthsCovariantExpansion

/-! The pointwise covariance translation error is bounded by an
arbitrarily small constant and the averaged boundary weight. -/

@[expose] public noncomputable section

open Filter Set
open scoped BigOperators Topology

namespace NHBandPoisson

theorem exists_openKernelNearTwoFifths_boundaryLogExpansion
    (m w : ℕ → ℕ) (hm : Tendsto m atTop atTop) (hw : Tendsto w atTop atTop)
    (z : ℕ → ℂ)
    (hScale : Tendsto (fun n ↦ ((m n + 1 : ℕ) : ℝ) / (((w n + 2 : ℕ) : ℝ) ^ (3 / 5 : ℝ)))
      atTop (𝓝 0))
    {B : ℝ} (_hB : 0 ≤ B)
    (hRadius : ∀ᶠ n in atTop, Real.sqrt ((w n + 2 : ℕ) : ℝ) * |‖z n‖ ^ 2 - 2 / 5| ≤ B)
    (t : ℝ) :
    let W (n : ℕ) : ℝ := (w n + 2 : ℕ)
    let p (n : ℕ) : ℝ := ((m n + 1 : ℕ) : ℝ) / W n
    let T (n : ℕ) := openPathTenthRootCutoff (W n)
    let f (n : ℕ) := scaledOpenKernelHomogeneousDensity (n := m n) (w n) (z n)
    let u (n : ℕ) := openKernelVaryingCovariantEndpointStep (m n) (W n) (‖z n‖ ^ 2) t
    let e (n : ℕ) (x : Fin (m n + 1) → ℝ) :=
      Real.log (f n (x + u n)) - (Real.log (f n x) - t * scaledOpenPathEndpoint (W n) x) -
        (5 / 4) * (t - t ^ 2) * p n
    ∃ K ≥ (0 : ℝ), ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, (∀ i, |u n i| ≤ T n) ∧
      ∀ x ∈ openPathIncrementCube (m n) (2 * T n),
        |e n x| ≤ (ε + K * openPathBoundaryWeight (2 * T n) x) * p n ∧ |e n x| ≤ 1 := by
  intro W' p T' f u e
  let W (n : ℕ) : ℝ := (w n + 2 : ℕ)
  let T (n : ℕ) := openPathTenthRootCutoff (W n)
  have hW (n : ℕ) : 1 ≤ W n := by unfold W; push_cast; linarith only [Nat.cast_nonneg (α := ℝ) (w n)]
  have hT (n : ℕ) : 1 ≤ T n := one_le_openPathTenthRootCutoff (hW n)
  have hWidth : Tendsto W atTop atTop := tendsto_natCast_atTop_atTop.comp
    (tendsto_atTop_mono (fun n ↦ Nat.le_add_right (w n) 2) hw)
  have hTL : Tendsto T atTop atTop := tendsto_openPathTenthRootCutoff hWidth
  have hPow (n : ℕ) : T n ^ 5 = Real.sqrt (W n) :=
    openPathTenthRootCutoff_pow_five (zero_le_one.trans (hW n))
  have hr : Tendsto (fun n ↦ T n / Real.sqrt (W n)) atTop (𝓝 0) := by
    simpa only [pow_one] using tendsto_cutoff_pow_div_of_pow hT hTL hPow (by norm_num : 1 < 5)
  have hC := tendsto_cutoff_pow_div_of_pow hT hTL hPow (by norm_num : 3 < 5)
  have hS := tendsto_cutoff_pow_div_of_pow hT hTL hPow (by norm_num : 2 < 5)
  have hp := tendsto_length_div_width_of_threeFifthsWidth m W hW hScale
  exact exists_openKernelNearTwoFifths_boundaryLogExpansion_of_cutoff m w hm hw z T hT hr hC hS hp _hB hRadius t

end NHBandPoisson
