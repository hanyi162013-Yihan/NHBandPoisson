module

public import NHBandPoisson.OpenKernelNearTwoFifthsCovariantCutoff
public import NHBandPoisson.OpenPathPowerCutoff

/-! Translating along the inverse precision response at the current
radius gives the local signed endpoint expansion. -/

@[expose] public noncomputable section

open Filter Set
open scoped BigOperators Matrix Topology

namespace NHBandPoisson

theorem exists_openKernelNearTwoFifths_covariantLogExpansion_bound
    (m w : ℕ → ℕ) (hm : Tendsto m atTop atTop) (hw : Tendsto w atTop atTop)
    (z : ℕ → ℂ) (hz : Tendsto (fun n ↦ ‖z n‖ ^ 2) atTop (𝓝 (2 / 5))) (t : ℝ) :
    let W (n : ℕ) : ℝ := (w n + 2 : ℕ)
    let q (n : ℕ) := ‖z n‖ ^ 2
    let p (n : ℕ) := ((m n + 1 : ℕ) : ℝ) / W n
    let T (n : ℕ) := openPathTenthRootCutoff (W n)
    let f (n : ℕ) := scaledOpenKernelHomogeneousDensity (n := m n) (w n) (z n)
    let u (n : ℕ) := openKernelVaryingCovariantEndpointStep (m n) (W n) (q n) t
    ∃ A > (0 : ℝ), ∃ K > (0 : ℝ), ∀ ε > (0 : ℝ), ∀ᶠ n in atTop,
      |t / W n| * A ≤ T n / Real.sqrt (W n) ∧ (∀ i, |u n i| ≤ T n) ∧
      ∀ x ∈ openPathIncrementCube (m n) (2 * T n), ∀ D : ℝ,
        0 ≤ D → D ≤ 4 * (T n / Real.sqrt (W n)) →
        (∀ i, |(Real.sqrt (W n))⁻¹ * x i| + |t / W n| * A ≤ D) →
        |Real.log (f n (x + u n)) - (Real.log (f n x) - t * scaledOpenPathEndpoint (W n) x) -
          (5 / 4) * (t - t ^ 2) * p n| ≤
          ε * p n + K * |t| * (D ^ 2 + ((m n + 1 : ℕ) : ℝ) * D ^ 3 +
            |q n - 2 / 5| * ((m n + 1 : ℕ) : ℝ) * D ^ 2) := by
  intro W' q p T' f u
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
  exact exists_openKernelNearTwoFifths_covariantLogExpansion_bound_of_cutoff m w hm hw T hT hr z hz t

end NHBandPoisson
