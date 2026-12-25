module

public import NHBandPoisson.SmallEnergyRingTilt
public import NHBandPoisson.OriginEigenlineBridge

/-! True conditional ring laws for spectral points in the width-inverse-square-root window. -/

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped Topology ENNReal

namespace NHBandPoisson

theorem tendsto_pointwisePinnedIncrement_tvDist_quadratic_zero_of_smallEnergy
    {N : ℕ} (hN : 0 < N)
    (m k : ℕ → ℕ) (z : ℕ → ℂ) (hk : ∀ n, 4 ≤ k n + 1)
    (hz : ∀ n, ‖z n‖ ≤ 1)
    (hSmall : ∀ n, 3 * ((m n + 2 : ℕ) : ℝ) * ‖z n‖ ^ 2 ≤ N)
    (hGap : ∀ n, 32 + 16 * (N : ℝ) < ((m n + 2 : ℕ) : ℝ) / 2)
    (hWidth : Tendsto (fun n ↦ ((m n + 2 : ℕ) : ℝ)) atTop atTop)
    (hScale : Tendsto (fun n ↦ ((k n + 1 : ℕ) : ℝ) *
      (Real.log ((m n + 2 : ℕ) : ℝ)) ^ 2 / ((m n + 2 : ℕ) : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ tvDist
      (pointwisePinnedIncrementProbabilityLaw (m n) (k n) (hk n) (z n) : Measure (RingIncrements (k n + 1)))
      (quadraticRingGaussianIncrementLaw 0 (m n + 2 : ℕ) (k n) : Measure (RingIncrements (k n + 1)))) atTop (𝓝 0) := by
  let W (n : ℕ) : ℝ := (m n + 2 : ℕ)
  let H (n : ℕ) := smallEnergyRingLogPrefactor (m n) (k n) (z n)
  let L := 32 + 16 * (N : ℝ)
  have hL : 0 ≤ L := by unfold L; positivity
  have hW (n : ℕ) : Real.exp 1 ≤ W n := by
    have hh : L < W n / 2 := hGap n
    have hl : 32 ≤ L := le_add_of_nonneg_right (by positivity)
    exact Real.exp_one_lt_three.le.trans (by linarith only [hh, hl])
  have hH (n : ℕ) : Measurable (H n) := measurable_smallEnergyRingLogPrefactor _ _ _
  have hLip (n : ℕ) := smallEnergyRingLogPrefactor_sub_le (m n) (k n) (by have := hk n; omega)
    (z n) (hz n) hN (hSmall n)
  let hFin (n : ℕ) := gibbsWeight_lintegral_ne_top (k n) (le_refl (0 : ℝ)) (by norm_num)
    ((Real.exp_pos _).le.trans (hW n)) (hGap n) (hH n) (hLip n)
  refine (tendsto_tvDist_pinnedRingGibbsProbabilityLaw_zero_of_logSquaredWidth
    (le_refl (0 : ℝ)) (by norm_num : (0 : ℝ) < 1) le_rfl (by norm_num)
    hL k (fun n ↦ by have := hk n; omega) W hW hWidth hGap H hH hLip hFin hScale).congr ?_
  intro n
  rw [pointwisePinnedIncrementProbabilityLaw_eq_gibbs_of_weight _ _ (hk n) _ (hz n) (hH n)
    (ringProfileWeight_eq_smallEnergyGibbsWeight _ _ (by have := hk n; omega) (z n) (hz n)) (hFin n)]

theorem tendsto_rightEigenlineInterpolatedLogMassPathLaw_of_smallEnergy
    {N : ℕ} (hN : 0 < N)
    (m k : ℕ → ℕ) (z : ℕ → ℂ) (hk : ∀ n, 4 ≤ k n + 1) (hK : Tendsto k atTop atTop)
    (hz : ∀ n, ‖z n‖ ≤ 1)
    (hSmall : ∀ n, 3 * ((m n + 2 : ℕ) : ℝ) * ‖z n‖ ^ 2 ≤ N)
    (hGap : ∀ n, 32 + 16 * (N : ℝ) < ((m n + 2 : ℕ) : ℝ) / 2)
    (hWidth : Tendsto (fun n ↦ ((m n + 2 : ℕ) : ℝ)) atTop atTop)
    (hScale : Tendsto (fun n ↦ ((k n + 1 : ℕ) : ℝ) *
      (Real.log ((m n + 2 : ℕ) : ℝ)) ^ 2 / ((m n + 2 : ℕ) : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ (rightEigenlineIncrementLaw (m n) (k n) (hk n) (z n)).map
      (ringIncrementPathReadout (k n + 1) (Real.sqrt (((m n + 2 : ℕ) : ℝ) / ((k n + 1 : ℕ) : ℝ)))))
      atTop (𝓝 (quadraticRingBrownianBridgePathLaw 0 le_rfl zero_lt_one)) := by
  apply tendsto_ringIncrementPathReadout_of_totalVariation le_rfl zero_lt_one k hK
    (fun n ↦ ((m n + 2 : ℕ) : ℝ)) (fun n ↦ by positivity)
  simpa only [rightEigenlineIncrementLaw_eq_profile _ _ (hk _) _ (hz _)] using
    tendsto_pointwisePinnedIncrement_tvDist_quadratic_zero_of_smallEnergy hN m k z hk hz hSmall hGap hWidth hScale

theorem tendsto_leftEigenlineInterpolatedLogMassPathLaw_of_smallEnergy
    {N : ℕ} (hN : 0 < N)
    (m k : ℕ → ℕ) (z : ℕ → ℂ) (hk : ∀ n, 4 ≤ k n + 1) (hK : Tendsto k atTop atTop)
    (hz : ∀ n, ‖z n‖ ≤ 1)
    (hSmall : ∀ n, 3 * ((m n + 2 : ℕ) : ℝ) * ‖z n‖ ^ 2 ≤ N)
    (hGap : ∀ n, 32 + 16 * (N : ℝ) < ((m n + 2 : ℕ) : ℝ) / 2)
    (hWidth : Tendsto (fun n ↦ ((m n + 2 : ℕ) : ℝ)) atTop atTop)
    (hScale : Tendsto (fun n ↦ ((k n + 1 : ℕ) : ℝ) *
      (Real.log ((m n + 2 : ℕ) : ℝ)) ^ 2 / ((m n + 2 : ℕ) : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ (leftEigenlineIncrementLaw (m n) (k n) (hk n) (z n)).map
      (ringIncrementPathReadout (k n + 1) (Real.sqrt (((m n + 2 : ℕ) : ℝ) / ((k n + 1 : ℕ) : ℝ)))))
      atTop (𝓝 (quadraticRingBrownianBridgePathLaw 0 le_rfl zero_lt_one)) := by
  have hnorm (n : ℕ) : ‖Complex.conjCLE (z n)‖ = ‖z n‖ := Complex.norm_conj _
  simpa only [leftEigenlineIncrementLaw_eq_right_conj] using
    tendsto_rightEigenlineInterpolatedLogMassPathLaw_of_smallEnergy hN m k (fun n ↦ Complex.conjCLE (z n))
      hk hK (fun n ↦ by rw [hnorm]; exact hz n)
      (fun n ↦ by rw [hnorm]; exact hSmall n) hGap hWidth hScale

end NHBandPoisson
