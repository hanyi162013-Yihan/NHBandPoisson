module

public import NHBandPoisson.NonnegativeTailMomentConvergence

/-! A Gaussian upper bound in the logarithmic threshold gives every
positive integer moment of a nonnegative random variable. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set

namespace NHBandPoisson

theorem integrable_pow_of_logGaussian_tail {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {Y : Ω → ℝ} (hY : AEMeasurable Y μ)
    (hY₀ : ∀ ω, 0 ≤ Y ω) {K d : ℝ} (hK : 0 ≤ K) (hd : 0 < d)
    (hTail : ∀ᶠ x : ℝ in atTop, μ.real {ω | Real.exp x < Y ω} ≤ K * Real.exp (-d * x ^ 2))
    (p : ℕ) : Integrable (fun ω ↦ Y ω ^ p) μ := by
  by_cases hp : p = 0
  · simp only [hp, pow_zero]
    exact integrable_const _
  have hp' : 0 < (p : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hp)
  let X (t : ℝ) := Real.log t / (p : ℝ)
  have hX : Tendsto X atTop atTop := by
    simpa only [X, div_eq_mul_inv, mul_comm] using
      Real.tendsto_log_atTop.const_mul_atTop (inv_pos.mpr hp')
  have hEventually : ∀ᶠ t : ℝ in atTop, μ.real {ω | t < Y ω ^ p} ≤ K / t ^ 2 := by
    filter_upwards [eventually_gt_atTop (0 : ℝ), hX.eventually hTail,
      hX.eventually (eventually_ge_atTop (2 * (p : ℝ) / d))] with t ht hn hRate
    have hLog : (p : ℝ) * X t = Real.log t := by
      dsimp only [X]
      rw [mul_div_cancel₀ _ hp'.ne']
    have hExp : Real.exp (X t) ^ p = t := by
      rw [← Real.exp_nat_mul, hLog, Real.exp_log ht]
    have hSub : {ω | t < Y ω ^ p} ⊆ {ω | Real.exp (X t) < Y ω} := by
      intro ω h
      change Real.exp (X t) < Y ω
      apply lt_of_not_ge
      intro hLe
      have hPow := pow_le_pow_left₀ (hY₀ ω) hLe p
      rw [hExp] at hPow
      exact not_le_of_gt h hPow
    have hNonneg : 0 ≤ X t := (div_nonneg (by positivity) hd.le).trans hRate
    have hD : 2 * (p : ℝ) ≤ d * X t :=
      mul_comm d (X t) ▸ (div_le_iff₀ hd).mp hRate
    have hRate' : -d * (X t) ^ 2 ≤ -(2 * Real.log t) := by
      nlinarith only [mul_le_mul_of_nonneg_right hD hNonneg, hLog]
    have hs : Real.exp (-d * (X t) ^ 2) ≤ 1 / t ^ 2 := by
      refine (Real.exp_le_exp.mpr hRate').trans_eq ?_
      rw [Real.exp_neg, ← one_div]
      congr 1
      rw [show (2 : ℝ) * Real.log t = (2 : ℕ) * Real.log t by norm_cast,
        Real.exp_nat_mul, Real.exp_log ht]
    calc
      _ ≤ μ.real {ω | Real.exp (X t) < Y ω} := measureReal_mono hSub
      _ ≤ K * Real.exp (-d * (X t) ^ 2) := hn
      _ ≤ K * (1 / t ^ 2) := mul_le_mul_of_nonneg_left hs hK
      _ = _ := by ring
  obtain ⟨T, hT⟩ := eventually_atTop.mp hEventually
  let B := max 1 T
  let A := max K (B ^ 2)
  apply integrable_of_nonnegative_tail_le μ (hY.pow_const p)
    (Eventually.of_forall (fun ω ↦ pow_nonneg (hY₀ ω) p)) (integrableOn_inverseSquareTailMajorant A)
  intro t ht
  by_cases h₁ : t ≤ 1
  · rw [inverseSquareTailMajorant, ite_eq_left h₁]
    exact measureReal_le_one
  · rw [inverseSquareTailMajorant, ite_eq_right h₁]
    by_cases h₂ : t ≤ B
    · refine measureReal_le_one.trans ((le_div_iff₀ (sq_pos_of_pos ht)).mpr ?_)
      rw [one_mul]
      exact (pow_le_pow_left₀ ht.le h₂ 2).trans (le_max_right _ _)
    · exact (hT t ((le_max_right 1 T).trans (le_of_not_ge h₂))).trans
        (div_le_div_of_nonneg_right (le_max_left _ _) (sq_nonneg t))

end NHBandPoisson

