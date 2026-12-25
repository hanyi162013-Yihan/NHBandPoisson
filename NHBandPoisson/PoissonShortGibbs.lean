module

public import NHBandPoisson.PoissonShortGibbsPotential

/-! A large tilt estimate for short open paths. Global dilation supplies a
relative bound even when there are no bonds far from both endpoints.
The change of variables contributes exactly the Jacobian 8ⁿ. -/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace NHBandPoisson

variable {n : ℕ} {Q : Fin (n+1) → ℝ} {W p : ℝ} {H : (Fin n → ℝ) → ℝ}

theorem poisson_short_gibbs_pointwise (hQ : ∀ i, Q i ∈ Icc (0:ℝ) 1) (hW : 0 ≤ W)
    (hDiff : ∀ x, H x - H ((1/8:ℝ) • x) ≤ W/16 * ∑ i, |x i|)
    (r j : Fin (n+1)) (hp : |p| ≤ W/16) (x : Fin n → ℝ) :
    openPathGibbsWeight Q W H x * probeTiltTest r j p x ≤
      ENNReal.ofReal (Real.exp (5*W*(n+1:ℝ))) * openPathGibbsWeight Q W H ((1/8:ℝ) • x) := by
  have ht : -p * probeLogRatio r j x ≤ W/16 * ∑ i, |x i| := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul,abs_neg]
    exact mul_le_mul hp (poisson_short_log_ratio r j x) (abs_nonneg _) (by positivity)
  have he := mul_le_mul_of_nonneg_left (poisson_short_dilation hQ x) hW
  have h₀ : 0 ≤ W * ∑ i, |x i| :=
    mul_nonneg hW (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
  unfold openPathGibbsWeight probeTiltTest
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
    ← Real.exp_add, ← Real.exp_add]
  exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by linarith only [ht,he,h₀,hDiff x]))

private theorem poisson_short_eighth_dilation {G : (Fin n → ℝ) → ℝ≥0∞} (hG : Measurable G) :
    (∫⁻ x, G ((1/8:ℝ) • x)) = ENNReal.ofReal ((8:ℝ)^n) * ∫⁻ x, G x := by
  have hDim : Module.finrank ℝ (Fin n → ℝ) = n := by rw [Module.finrank_pi,Fintype.card_fin]
  rw [← lintegral_map hG (measurable_const_smul _),
    Measure.map_addHaar_smul volume (by norm_num : (1/8:ℝ) ≠ 0), lintegral_smul_measure,
    smul_eq_mul,hDim,← inv_pow,abs_of_nonneg (by positivity)]
  norm_num

/-- The full unnormalized Gibbs integral controls the moment tilted by
any exponent of absolute value at most W/16. No lower bound on the
number of blocks or on the partition function is needed. -/
theorem poisson_short_gibbs (hQ : ∀ i, Q i ∈ Icc (0:ℝ) 1) (hW : 1 ≤ W) (hH : Measurable H)
    (hDiff : ∀ x, H x - H ((1/8:ℝ) • x) ≤ W/16 * ∑ i, |x i|)
    (r j : Fin (n+1)) (hp : |p| ≤ W/16) :
    (∫⁻ x, openPathGibbsWeight Q W H x * probeTiltTest r j p x) ≤
      ENNReal.ofReal (Real.exp (20*W*((n+1:ℕ):ℝ))) * ∫⁻ x, openPathGibbsWeight Q W H x := by
  have hG := measurable_openPathGibbsWeight Q W hH
  refine (lintegral_mono (poisson_short_gibbs_pointwise hQ (zero_le_one.trans hW)
    hDiff r j hp)).trans ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,poisson_short_eighth_dilation hG,
    ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ zero_le
  have hpow : (8:ℝ)^n = Real.exp ((n:ℝ)*Real.log 8) := by
    rw [Real.exp_nat_mul,Real.exp_log (by norm_num : (0:ℝ)<8)]
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le,hpow,← Real.exp_add]
  apply ENNReal.ofReal_le_ofReal
  rw [Real.exp_le_exp,Nat.cast_add,Nat.cast_one]
  have hn : (0:ℝ) ≤ n := Nat.cast_nonneg _
  have hlog := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<8)) hn
  linarith only [hlog,hn,hW,mul_le_mul_of_nonneg_right hW hn]

end NHBandPoisson
