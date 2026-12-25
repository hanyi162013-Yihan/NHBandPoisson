module

public import NHBandPoisson.SmallEnergyEigenlineBridge
public import NHBandPoisson.PinnedRingGibbsVaryingSlopeLimit

/-! A growing amplitude cutoff gives the conditional eigenline bridge
on the spectral scale governed by ring length times width times
squared energy. -/

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped Topology ENNReal

namespace NHBandPoisson

theorem ringProfileWeight_lintegral_ne_top (m n : ℕ) (hn : 4 ≤ n + 1) (z : ℂ) :
    (∫⁻ y, ringProfileWeight m n z y ∂pinnedIncrementMeasure n) ≠ ∞ := by
  let c := profileSpectralWeight m n z
  have hc : c ≠ 0 := by
    unfold c profileSpectralWeight
    exact (ENNReal.ofReal_pos.mpr (by positivity [Real.pi_pos])).ne'
  have he (x : Fin n → ℝ) : logProfileWeightWidth (m + 1) n (z, x) =
      c * ringProfileWeight m n z (pinnedIncrementEquiv n x) :=
    logProfileWeight_eq_ringProfileWeight m n z x
  have h := pinnedProfilePartition_ne_top (m + 1) n hn z
  unfold pinnedProfilePartition at h
  simp_rw [he] at h
  change (∫⁻ x : Fin n → ℝ, c * (ringProfileWeight m n z ∘ pinnedIncrementEquiv n) x) ≠ ∞ at h
  rw [lintegral_const_mul _ ((measurable_ringProfileWeight m n z).comp (pinnedIncrementEquiv n).continuous.measurable)] at h
  change c * (∫⁻ x : Fin n → ℝ, ringProfileWeight m n z (pinnedIncrementEquiv n x)) ≠ ∞ at h
  rw [← lintegral_pinnedIncrementMeasure (measurable_ringProfileWeight m n z)] at h
  intro hTop
  rw [hTop, ENNReal.mul_top hc] at h
  exact h rfl

theorem tendsto_pointwisePinnedIncrement_tvDist_quadratic_zero_of_shrinkingEnergy
    (m k : ℕ → ℕ) (z : ℕ → ℂ) (hk : ∀ n, 4 ≤ k n + 1) (hz : ∀ n, ‖z n‖ ≤ 1)
    (hWidth : Tendsto (fun n ↦ ((m n + 2 : ℕ) : ℝ)) atTop atTop)
    (hScale : Tendsto (fun n ↦ ((k n + 1 : ℕ) : ℝ) *
      (((m n + 2 : ℕ) : ℝ) * ‖z n‖ ^ 2 + Real.log ((m n + 2 : ℕ) : ℝ)) ^ 2 /
        ((m n + 2 : ℕ) : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ tvDist
      (pointwisePinnedIncrementProbabilityLaw (m n) (k n) (hk n) (z n) : Measure (RingIncrements (k n + 1)))
      (quadraticRingGaussianIncrementLaw 0 (m n + 2 : ℕ) (k n) : Measure (RingIncrements (k n + 1)))) atTop (𝓝 0) := by
  let W (n : ℕ) : ℝ := (m n + 2 : ℕ)
  let E (n : ℕ) := W n * ‖z n‖ ^ 2
  let N (n : ℕ) := ⌈3 * E n⌉₊ + 1
  let L (n : ℕ) := 32 + 16 * (N n : ℝ)
  let H (n : ℕ) := smallEnergyRingLogPrefactor (m n) (k n) (z n)
  have hW (n : ℕ) : 0 < W n := by unfold W; positivity
  have hE (n : ℕ) : 0 ≤ E n := mul_nonneg (hW n).le (sq_nonneg _)
  have hN (n : ℕ) : 0 < N n := Nat.succ_pos _
  have hL (n : ℕ) : 0 ≤ L n := by unfold L; positivity
  have hSmall (n : ℕ) : 3 * W n * ‖z n‖ ^ 2 ≤ (N n : ℝ) := by
    rw [mul_assoc]
    exact (Nat.le_ceil (3 * E n)).trans (by
      exact_mod_cast (Nat.le_succ ⌈3 * E n⌉₊))
  have hL' (n : ℕ) : L n ≤ 64 + 48 * E n := by
    have h := (Nat.ceil_lt_add_one (by positivity [hE n] : 0 ≤ 3 * E n)).le
    unfold L N
    push_cast
    linarith only [h]
  have hS : Tendsto (fun n ↦ ((k n + 1 : ℕ) : ℝ) * (L n + Real.log (W n)) ^ 2 / W n) atTop (𝓝 0) := by
    have hBound : Tendsto (fun n ↦ (65 : ℝ) ^ 2 *
        (((k n + 1 : ℕ) : ℝ) * (E n + Real.log (W n)) ^ 2 / W n)) atTop (𝓝 0) := by
      simpa only [mul_zero] using hScale.const_mul ((65 : ℝ) ^ 2)
    refine squeeze_zero' (Eventually.of_forall fun n ↦ by positivity [hW n]) ?_ hBound
    filter_upwards [hWidth.eventually_ge_atTop (Real.exp 1)] with n hn
    have hLog : 1 ≤ Real.log (W n) := by
      rw [← Real.log_exp 1]
      exact Real.log_le_log (Real.exp_pos _) hn
    have hB : L n + Real.log (W n) ≤ 65 * (E n + Real.log (W n)) := by
      linarith only [hL' n, hLog, hE n]
    have hZ : 0 ≤ L n + Real.log (W n) := add_nonneg (hL n) (zero_le_one.trans hLog)
    have hP := pow_le_pow_left₀ hZ hB 2
    have hb := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hP (Nat.cast_nonneg (k n + 1))) (hW n).le
    exact hb.trans_eq (by rw [mul_pow]; ring)
  have hH (n : ℕ) : Measurable (H n) := measurable_smallEnergyRingLogPrefactor _ _ _
  have hLip (n : ℕ) := smallEnergyRingLogPrefactor_sub_le (m n) (k n) (by have := hk n; omega)
    (z n) (hz n) (hN n) (hSmall n)
  have hGibbs (n : ℕ) := ringProfileWeight_eq_smallEnergyGibbsWeight (m n) (k n)
    (by have := hk n; omega) (z n) (hz n)
  have hFin (n : ℕ) : (∫⁻ y, gibbsWeight 0 (W n) (H n) y ∂pinnedIncrementMeasure (k n)) ≠ ∞ := by
    unfold W H
    simpa only [← hGibbs n] using ringProfileWeight_lintegral_ne_top (m n) (k n) (hk n) (z n)
  refine (tendsto_tvDist_pinnedRingGibbsProbabilityLaw_zero_of_varyingLogSlope
    (le_refl (0 : ℝ)) (by norm_num : (0 : ℝ) < 1) le_rfl (by norm_num) k
    (fun n ↦ by have := hk n; omega) W L hW hL hWidth H hH hLip hFin hS).congr fun n ↦ ?_
  rw [pointwisePinnedIncrementProbabilityLaw_eq_gibbs_of_weight _ _ (hk n) _ (hz n) (hH n)
    (hGibbs n) (hFin n)]

theorem tendsto_rightEigenlineInterpolatedLogMassPathLaw_of_shrinkingEnergy
    (m k : ℕ → ℕ) (z : ℕ → ℂ) (hk : ∀ n, 4 ≤ k n + 1) (hK : Tendsto k atTop atTop)
    (hz : ∀ n, ‖z n‖ ≤ 1) (hWidth : Tendsto (fun n ↦ ((m n + 2 : ℕ) : ℝ)) atTop atTop)
    (hScale : Tendsto (fun n ↦ ((k n + 1 : ℕ) : ℝ) *
      (((m n + 2 : ℕ) : ℝ) * ‖z n‖ ^ 2 + Real.log ((m n + 2 : ℕ) : ℝ)) ^ 2 /
        ((m n + 2 : ℕ) : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ (rightEigenlineIncrementLaw (m n) (k n) (hk n) (z n)).map
      (ringIncrementPathReadout (k n + 1) (Real.sqrt (((m n + 2 : ℕ) : ℝ) / ((k n + 1 : ℕ) : ℝ)))))
      atTop (𝓝 (quadraticRingBrownianBridgePathLaw 0 le_rfl zero_lt_one)) := by
  apply tendsto_ringIncrementPathReadout_of_totalVariation le_rfl zero_lt_one k hK
    (fun n ↦ ((m n + 2 : ℕ) : ℝ)) (fun n ↦ by positivity)
  simpa only [rightEigenlineIncrementLaw_eq_profile _ _ (hk _) _ (hz _)] using
    tendsto_pointwisePinnedIncrement_tvDist_quadratic_zero_of_shrinkingEnergy m k z hk hz hWidth hScale

theorem tendsto_leftEigenlineInterpolatedLogMassPathLaw_of_shrinkingEnergy
    (m k : ℕ → ℕ) (z : ℕ → ℂ) (hk : ∀ n, 4 ≤ k n + 1) (hK : Tendsto k atTop atTop)
    (hz : ∀ n, ‖z n‖ ≤ 1) (hWidth : Tendsto (fun n ↦ ((m n + 2 : ℕ) : ℝ)) atTop atTop)
    (hScale : Tendsto (fun n ↦ ((k n + 1 : ℕ) : ℝ) *
      (((m n + 2 : ℕ) : ℝ) * ‖z n‖ ^ 2 + Real.log ((m n + 2 : ℕ) : ℝ)) ^ 2 /
        ((m n + 2 : ℕ) : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ (leftEigenlineIncrementLaw (m n) (k n) (hk n) (z n)).map
      (ringIncrementPathReadout (k n + 1) (Real.sqrt (((m n + 2 : ℕ) : ℝ) / ((k n + 1 : ℕ) : ℝ)))))
      atTop (𝓝 (quadraticRingBrownianBridgePathLaw 0 le_rfl zero_lt_one)) := by
  have hnorm (n : ℕ) : ‖Complex.conjCLE (z n)‖ = ‖z n‖ := Complex.norm_conj _
  simpa only [leftEigenlineIncrementLaw_eq_right_conj] using
    tendsto_rightEigenlineInterpolatedLogMassPathLaw_of_shrinkingEnergy m k (fun n ↦ Complex.conjCLE (z n))
      hk hK (fun n ↦ by rw [hnorm]; exact hz n) hWidth (by simpa only [hnorm] using hScale)

end NHBandPoisson
