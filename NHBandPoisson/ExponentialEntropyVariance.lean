module

public import NHBandPoisson.SphericalEntropySecondMoment
public import NHBandPoisson.UnitExponentialSecondLogRecurrence
public import Mathlib.Analysis.Real.Pi.Bounds

/-! Evaluating the logarithmic moments identifies the entropy Gaussian
variance as pi squared divided by three minus three. -/

@[expose] public section

noncomputable section

open Function MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory

namespace NHBandPoisson

set_option maxHeartbeats 1600000 in
theorem exponentialEntropyScoreVariance_eq :
    exponentialEntropyScoreVariance = Real.pi ^ 2 / 3 - 3 := by
  let μ := expMeasure 1
  let γ := Real.eulerMascheroniConstant
  let X (x : ℝ) := x
  let Y (x : ℝ) := x * Real.log x
  let a : ℝ := 2 - γ
  let Z (x : ℝ) := a * X x
  have hX : MemLp X 2 μ := memLp_unitExp_two
  have hY : MemLp Y 2 μ := memLp_unitExp_mul_log_two
  have hZ : MemLp Z 2 μ := hX.const_mul _
  have hMeanX : (∫ x, X x ∂μ) = 1 := by
    simpa only [X, μ, pow_one, Nat.factorial_one, Nat.cast_one] using integral_unitExp_pow 1
  have hMeanY : (∫ x, Y x ∂μ) = 1 - γ := integral_unitExp_mul_log
  have hVarX : variance X μ = 1 := by
    have hSq : (∫ x, X x ^ 2 ∂μ) = 2 := by
      simpa only [X, μ, show (2 : ℕ).factorial = 2 by decide, Nat.cast_ofNat] using integral_unitExp_pow 2
    rw [variance_eq_sub hX]
    change (∫ x, X x ^ 2 ∂μ) - (∫ x, X x ∂μ) ^ 2 = 1
    rw [hMeanX, hSq]
    norm_num
  have hHarm : (harmonic 2 : ℝ) = 3 / 2 := by norm_num [harmonic_succ, harmonic_zero]
  have hCross : (∫ x, Y x * X x ∂μ) = 3 - 2 * γ := by
    have he : (fun x ↦ Y x * X x) = (fun x : ℝ ↦ x ^ 2 * Real.log x) := by
      funext x
      dsimp [Y, X]
      ring
    rw [he]
    change (∫ x : ℝ, x ^ 2 * Real.log x ∂expMeasure 1) = _
    rw [integral_unitExp_pow_mul_log, hHarm]
    norm_num [γ]
    ring
  have hCov : cov[Y, X; μ] = a := by
    rw [covariance_eq_sub hY hX]
    change (∫ x, Y x * X x ∂μ) - (∫ x, Y x ∂μ) * (∫ x, X x ∂μ) = a
    rw [hCross, hMeanY, hMeanX]
    dsimp [a]
    ring
  have hCovZ : cov[Y, Z; μ] = a ^ 2 := by
    unfold Z
    rw [covariance_const_mul_right, hCov, pow_two]
  have hVarZ : variance Z μ = a ^ 2 := by
    unfold Z
    rw [variance_const_mul, hVarX, mul_one]
  have hS₀ := integral_unitExp_pow_mul_log_sq_succ 0
  simp only [zero_add, pow_zero, pow_one, one_mul, Nat.cast_one, integral_unitExp_log_sq, integral_unitExp_log] at hS₀
  have hS₁ := integral_unitExp_pow_mul_log_sq_succ 1
  simp only [Nat.reduceAdd, pow_one, Nat.cast_ofNat, integral_unitExp_mul_log] at hS₁
  have hYsq : (∫ x, Y x ^ 2 ∂μ) =
      2 * (Real.pi ^ 2 / 6 + γ ^ 2 + 2 * (-γ)) + 2 * (1 - γ) := by
    simp only [Y, μ, mul_pow]
    rw [hS₁, hS₀]
    rfl
  have hVarY : variance Y μ =
      2 * (Real.pi ^ 2 / 6 + γ ^ 2 + 2 * (-γ)) + 2 * (1 - γ) - (1 - γ) ^ 2 := by
    rw [variance_eq_sub hY]
    change (∫ x, Y x ^ 2 ∂μ) - (∫ x, Y x ∂μ) ^ 2 = _
    rw [hYsq, hMeanY]
  have hScore : exponentialEntropyScore = (fun x ↦ (Y - Z) x + 1) := by
    funext x
    simp only [exponentialEntropyScore, sphericalEntropyDeficitLimit, Y, Z, X, a, γ, Pi.sub_apply]
    ring
  unfold exponentialEntropyScoreVariance
  change variance exponentialEntropyScore μ = _
  rw [hScore, variance_add_const (hY.sub hZ).aestronglyMeasurable,
    variance_sub hY hZ, hVarY, hCovZ, hVarZ]
  dsimp [a]
  ring

theorem exponentialEntropyScoreVariance_pos : 0 < exponentialEntropyScoreVariance := by
  rw [exponentialEntropyScoreVariance_eq]
  nlinarith [Real.pi_gt_three, sq_nonneg (Real.pi - 3)]

theorem sphericalEntropyGaussianLaw_eq :
    sphericalEntropyGaussianLaw = zeroMeanGaussianLaw (Real.pi ^ 2 / 3 - 3).toNNReal := by
  apply ProbabilityMeasure.toMeasure_injective
  change gaussianReal 0 exponentialEntropyScoreVariance.toNNReal = gaussianReal 0 (Real.pi ^ 2 / 3 - 3).toNNReal
  rw [exponentialEntropyScoreVariance_eq]

end NHBandPoisson
