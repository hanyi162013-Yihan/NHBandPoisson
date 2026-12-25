module

public import NHBandPoisson.RingAmplitudeSquareRootSlope
public import NHBandPoisson.QuadraticRingEnergyVariation
public import NHBandPoisson.ShrinkingEnergyEigenlineBridge

/-! The true eigenline bridge when length times squared spectral radius
vanishes. -/

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology ENNReal

namespace NHBandPoisson

theorem tendsto_tvDist_quadraticRingGaussianIncrementLaw_zero_of_length_mul_energy
    (k : ℕ → ℕ) (q W : ℕ → ℝ) (hq : ∀ n, 0 ≤ q n) (hW : ∀ n, 0 < W n)
    (hEnergy : Tendsto (fun n ↦ ((k n + 1 : ℕ) : ℝ) * q n) atTop (𝓝 0)) :
    Tendsto (fun n ↦ tvDist
      (quadraticRingGaussianIncrementLaw (q n) (W n) (k n) : Measure (RingIncrements (k n + 1)))
      (quadraticRingGaussianIncrementLaw 0 (W n) (k n) : Measure (RingIncrements (k n + 1)))) atTop (𝓝 0) := by
  have hQlim : Tendsto q atTop (𝓝 0) :=
    squeeze_zero hq (fun n ↦ le_mul_of_one_le_left (hq n) (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le (k n)))) hEnergy
  have hE : Tendsto (fun n ↦ 3 * q n * (k n : ℝ)) atTop (𝓝 0) := by
    have h := hEnergy.const_mul (3 : ℝ)
    rw [mul_zero] at h
    refine squeeze_zero (fun n ↦ by positivity [hq n]) (fun n ↦ ?_) h
    calc
      _ = 3 * ((k n : ℝ) * q n) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (by exact_mod_cast Nat.le_succ (k n)) (hq n)) (by norm_num)
  have hBound : Tendsto (fun n ↦ 2 * (Real.exp (3 * q n * (k n : ℝ)) - 1)) atTop (𝓝 0) := by
    have h := ((Real.continuous_exp.tendsto 0).comp hE).sub_const 1
    simpa only [Function.comp_apply, Real.exp_zero, sub_self, mul_zero] using h.const_mul (2 : ℝ)
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ tvDist_nonneg) ?_ hBound
  filter_upwards [hQlim.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 6))] with n hn
  exact tvDist_quadraticRingGaussianIncrementLaw_zero_le (hq n) hn.le (hW n) (k n)

theorem ringProfileWeight_eq_gibbsWeight_jacobian (m n : ℕ) (hn : 3 ≤ n + 1)
    (z : ℂ) (hz : ‖z‖ ≤ 1) (y : RingIncrements (n + 1)) :
    ringProfileWeight m n z y =
      gibbsWeight (‖z‖ ^ 2) (m + 2 : ℕ) (fun x ↦ Real.log (ringJacobianPrefactor m n z x).toReal) y := by
  obtain ⟨hp, hf⟩ := ringJacobianPrefactor_pos_ne_top m n hn z hz y
  have hlog : ENNReal.ofReal (Real.exp (Real.log (ringJacobianPrefactor m n z y).toReal)) =
      ringJacobianPrefactor m n z y := by
    rw [Real.exp_log (ENNReal.toReal_pos hp.ne' hf), ENNReal.ofReal_toReal hf]
  rw [ringProfileWeight, gibbsWeight, Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le, hlog]

theorem tendsto_pointwisePinnedIncrement_tvDist_quadratic_zero_of_length_mul_energy
    (m k : ℕ → ℕ) (z : ℕ → ℂ) (hk : ∀ n, 4 ≤ k n + 1) (hz : ∀ n, ‖z n‖ ≤ 1)
    (hWidth : Tendsto (fun n ↦ ((m n + 2 : ℕ) : ℝ)) atTop atTop)
    (hLog : Tendsto (fun n ↦ ((k n + 1 : ℕ) : ℝ) *
      (Real.log ((m n + 2 : ℕ) : ℝ)) ^ 2 / ((m n + 2 : ℕ) : ℝ)) atTop (𝓝 0))
    (hEnergy : Tendsto (fun n ↦ ((k n + 1 : ℕ) : ℝ) * ‖z n‖ ^ 2) atTop (𝓝 0)) :
    Tendsto (fun n ↦ tvDist
      (pointwisePinnedIncrementProbabilityLaw (m n) (k n) (hk n) (z n) : Measure (RingIncrements (k n + 1)))
      (quadraticRingGaussianIncrementLaw 0 (m n + 2 : ℕ) (k n) : Measure (RingIncrements (k n + 1)))) atTop (𝓝 0) := by
  let W (n : ℕ) : ℝ := (m n + 2 : ℕ)
  let q (n : ℕ) := ‖z n‖ ^ 2
  let L (n : ℕ) := 44 + 24 * Real.sqrt (3 * W n) * ‖z n‖
  let H (n : ℕ) (y : RingIncrements (k n + 1)) := Real.log (ringJacobianPrefactor (m n) (k n) (z n) y).toReal
  have hW (n : ℕ) : 0 < W n := by unfold W; positivity
  have hq (n : ℕ) : 0 ≤ q n := sq_nonneg _
  have hL (n : ℕ) : 0 ≤ L n := by unfold L; positivity
  have hqLim : Tendsto q atTop (𝓝 0) :=
    squeeze_zero hq (fun n ↦ le_mul_of_one_le_left (hq n) (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le (k n)))) hEnergy
  have hqBulk : ∀ᶠ n in atTop, q n ≤ 1 - (1 / 2 : ℝ) :=
    (hqLim.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 - 1 / 2))).mono (fun _ hn ↦ hn.le)
  have hScale : Tendsto (fun n ↦ ((k n + 1 : ℕ) : ℝ) * (L n + Real.log (W n)) ^ 2 / W n) atTop (𝓝 0) := by
    have hA := hLog.const_mul (2 * (45 : ℝ) ^ 2)
    have hB := hEnergy.const_mul (6 * (24 : ℝ) ^ 2)
    rw [mul_zero] at hA hB
    refine squeeze_zero' (Eventually.of_forall fun n ↦ by positivity [hW n]) ?_
      (by simpa only [add_zero] using hA.add hB)
    filter_upwards [hWidth.eventually_ge_atTop (Real.exp 1)] with n hn
    let a := 45 * Real.log (W n)
    let b := 24 * Real.sqrt (3 * W n) * ‖z n‖
    have hLog₁ : 1 ≤ Real.log (W n) := by
      rw [← Real.log_exp 1]
      exact Real.log_le_log (Real.exp_pos _) hn
    have hX : L n + Real.log (W n) ≤ a + b := by unfold a b L; linarith only [hLog₁]
    have hX₀ : 0 ≤ L n + Real.log (W n) := add_nonneg (hL n) (zero_le_one.trans hLog₁)
    have hP := (pow_le_pow_left₀ hX₀ hX 2).trans (show (a + b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) by
      nlinarith only [sq_nonneg (a - b)])
    have h := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hP (Nat.cast_nonneg (k n + 1))) (hW n).le
    refine h.trans_eq ?_
    unfold a b
    rw [mul_pow ((24 : ℝ) * _) _ 2, mul_pow (24 : ℝ) _ 2,
      Real.sq_sqrt (by positivity : 0 ≤ 3 * W n)]
    change _ = 2 * (45 : ℝ) ^ 2 * (((k n + 1 : ℕ) : ℝ) * (Real.log (W n)) ^ 2 / W n) +
      6 * (24 : ℝ) ^ 2 * (((k n + 1 : ℕ) : ℝ) * ‖z n‖ ^ 2)
    field_simp [(hW n).ne']; ring
  have hH (n : ℕ) : Measurable (H n) :=
    Real.measurable_log.comp (ENNReal.measurable_toReal.comp (measurable_ringJacobianPrefactor _ _ _))
  have hLip (n : ℕ) := log_ringJacobianPrefactor_sub_le_of_sqrtEnergy (m n) (k n)
    (by have := hk n; omega) (z n) (hz n)
  have hGibbs (n : ℕ) := ringProfileWeight_eq_gibbsWeight_jacobian (m n) (k n)
    (by have := hk n; omega) (z n) (hz n)
  have hFin (n : ℕ) : (∫⁻ y, gibbsWeight (q n) (W n) (H n) y ∂pinnedIncrementMeasure (k n)) ≠ ∞ := by
    unfold W H q
    simpa only [← hGibbs n] using ringProfileWeight_lintegral_ne_top (m n) (k n) (hk n) (z n)
  have hTV := tendsto_tvDist_pinnedRingGibbsProbabilityLaw_of_varyingEnergyAndSlope
    q hq (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num) hqBulk k
    (fun n ↦ by have := hk n; omega) W L hW hL hWidth H hH hLip hFin hScale
  have hP : Tendsto (fun n ↦ tvDist
      (pointwisePinnedIncrementProbabilityLaw (m n) (k n) (hk n) (z n) : Measure (RingIncrements (k n + 1)))
      (quadraticRingGaussianIncrementLaw (q n) (W n) (k n) : Measure (RingIncrements (k n + 1)))) atTop (𝓝 0) := by
    refine hTV.congr fun n ↦ ?_
    rw [pointwisePinnedIncrementProbabilityLaw_eq_gibbs_of_weight_at_energy _ _ (hk n) _ (hz n) (q n)
      (hH n) (hGibbs n) (hFin n)]
  have hQ := tendsto_tvDist_quadraticRingGaussianIncrementLaw_zero_of_length_mul_energy k q W hq hW hEnergy
  exact squeeze_zero (fun _ ↦ tvDist_nonneg) (fun _ ↦ tvDist_triangle _ _ _)
    (by simpa only [add_zero] using hP.add hQ)

theorem tendsto_rightEigenlineInterpolatedLogMassPathLaw_of_length_mul_energy
    (m k : ℕ → ℕ) (z : ℕ → ℂ) (hk : ∀ n, 4 ≤ k n + 1) (hK : Tendsto k atTop atTop)
    (hz : ∀ n, ‖z n‖ ≤ 1) (hWidth : Tendsto (fun n ↦ ((m n + 2 : ℕ) : ℝ)) atTop atTop)
    (hLog : Tendsto (fun n ↦ ((k n + 1 : ℕ) : ℝ) *
      (Real.log ((m n + 2 : ℕ) : ℝ)) ^ 2 / ((m n + 2 : ℕ) : ℝ)) atTop (𝓝 0))
    (hEnergy : Tendsto (fun n ↦ ((k n + 1 : ℕ) : ℝ) * ‖z n‖ ^ 2) atTop (𝓝 0)) :
    Tendsto (fun n ↦ (rightEigenlineIncrementLaw (m n) (k n) (hk n) (z n)).map
      (ringIncrementPathReadout (k n + 1) (Real.sqrt (((m n + 2 : ℕ) : ℝ) / ((k n + 1 : ℕ) : ℝ)))))
      atTop (𝓝 (quadraticRingBrownianBridgePathLaw 0 le_rfl zero_lt_one)) := by
  apply tendsto_ringIncrementPathReadout_of_totalVariation le_rfl zero_lt_one k hK
    (fun n ↦ ((m n + 2 : ℕ) : ℝ)) (fun n ↦ by positivity)
  simpa only [rightEigenlineIncrementLaw_eq_profile _ _ (hk _) _ (hz _)] using
    tendsto_pointwisePinnedIncrement_tvDist_quadratic_zero_of_length_mul_energy m k z hk hz hWidth hLog hEnergy

theorem tendsto_leftEigenlineInterpolatedLogMassPathLaw_of_length_mul_energy
    (m k : ℕ → ℕ) (z : ℕ → ℂ) (hk : ∀ n, 4 ≤ k n + 1) (hK : Tendsto k atTop atTop)
    (hz : ∀ n, ‖z n‖ ≤ 1) (hWidth : Tendsto (fun n ↦ ((m n + 2 : ℕ) : ℝ)) atTop atTop)
    (hLog : Tendsto (fun n ↦ ((k n + 1 : ℕ) : ℝ) *
      (Real.log ((m n + 2 : ℕ) : ℝ)) ^ 2 / ((m n + 2 : ℕ) : ℝ)) atTop (𝓝 0))
    (hEnergy : Tendsto (fun n ↦ ((k n + 1 : ℕ) : ℝ) * ‖z n‖ ^ 2) atTop (𝓝 0)) :
    Tendsto (fun n ↦ (leftEigenlineIncrementLaw (m n) (k n) (hk n) (z n)).map
      (ringIncrementPathReadout (k n + 1) (Real.sqrt (((m n + 2 : ℕ) : ℝ) / ((k n + 1 : ℕ) : ℝ)))))
      atTop (𝓝 (quadraticRingBrownianBridgePathLaw 0 le_rfl zero_lt_one)) := by
  have hnorm (n : ℕ) : ‖Complex.conjCLE (z n)‖ = ‖z n‖ := Complex.norm_conj _
  simpa only [leftEigenlineIncrementLaw_eq_right_conj] using
    tendsto_rightEigenlineInterpolatedLogMassPathLaw_of_length_mul_energy m k (fun n ↦ Complex.conjCLE (z n))
      hk hK (fun n ↦ by rw [hnorm]; exact hz n) hWidth hLog (by simpa only [hnorm] using hEnergy)

end NHBandPoisson
