module

public import NHBandPoisson.ExponentialEntropyScore
public import NHBandPoisson.UnitExponentialLogMoments

/-! The mixed entropy and power covariance is a harmonic-number
expression. The Euler–Mascheroni terms cancel. -/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory

namespace NHBandPoisson

def centeredExponentialEntropy (x : ℝ) : ℝ := x * Real.log x - sphericalEntropyDeficitLimit

theorem memLp_centeredExponentialEntropy_two : MemLp centeredExponentialEntropy 2 (expMeasure 1) :=
  memLp_unitExp_mul_log_two.sub (memLp_const _)

theorem integral_centeredExponentialEntropy_mul_power (k : ℕ) :
    (∫ x, centeredExponentialEntropy x * centeredExponentialPower k x ∂expMeasure 1) =
      (∫ x : ℝ, x ^ (k + 1) * Real.log x ∂expMeasure 1) -
        sphericalEntropyDeficitLimit * (k.factorial : ℝ) := by
  let c := sphericalEntropyDeficitLimit
  let K := (k.factorial : ℝ)
  have hEq (x : ℝ) : centeredExponentialEntropy x * centeredExponentialPower k x =
      (x ^ (k + 1) * Real.log x - K * (x * Real.log x) - c * x ^ k) + c * K := by
    unfold centeredExponentialEntropy centeredExponentialPower
    dsimp [c, K]
    rw [pow_succ]
    ring
  simp_rw [hEq]
  have hA := integrable_unitExp_pow_mul_log (k + 1)
  have hB := (memLp_unitExp_mul_log_two.integrable one_le_two).const_mul K
  have hC := (integrable_unitExp_pow k).const_mul c
  have hS₁ := integral_sub hA hB
  have hS₂ := integral_sub (hA.sub hB) hC
  have hS₃ := integral_add ((hA.sub hB).sub hC) (integrable_const (μ := expMeasure 1) (c * K))
  simp only [Pi.sub_apply] at hS₂ hS₃
  rw [hS₃, hS₂, hS₁, integral_const_mul, integral_const_mul, integral_unitExp_mul_log,
    integral_unitExp_pow, integral_const, probReal_univ, one_smul]
  dsimp [c, K]
  ring

theorem integral_centeredExponentialEntropy_mul_one :
    (∫ x, centeredExponentialEntropy x * centeredExponentialPower 1 x ∂expMeasure 1) =
      sphericalEntropyDeficitLimit + 1 := by
  have hH : (harmonic 2 : ℝ) = 3 / 2 := by norm_num [harmonic_succ, harmonic_zero]
  rw [integral_centeredExponentialEntropy_mul_power, integral_unitExp_pow_mul_log]
  norm_num [hH, sphericalEntropyDeficitLimit, Nat.factorial_succ]
  ring

def entropyPowerScoreCovariance (k : ℕ) : ℝ :=
  (k.factorial : ℝ) * (((k : ℝ) + 1) * (harmonic k : ℝ) - 2 * (k : ℝ))

theorem integral_exponentialEntropyScore_mul_powerScore (k : ℕ) :
    (∫ x, exponentialEntropyScore x * exponentialPowerScore k x ∂expMeasure 1) =
      entropyPowerScoreCovariance k := by
  let A := centeredExponentialEntropy
  let B := centeredExponentialPower 1
  let C := centeredExponentialPower k
  let a := sphericalEntropyDeficitLimit + 1
  let K := (k : ℝ) * (k.factorial : ℝ)
  have hEq (x : ℝ) : exponentialEntropyScore x * exponentialPowerScore k x =
      (A x * C x - K * (A x * B x) - a * (C x * B x)) + (a * K) * (B x * B x) := by
    simp only [A, B, C, a, K, exponentialEntropyScore, exponentialPowerScore, centeredExponentialEntropy,
      centeredExponentialPower_one]
    ring
  have hA : Integrable (fun x ↦ A x * C x) (expMeasure 1) :=
    memLp_centeredExponentialEntropy_two.integrable_mul (memLp_centeredExponentialPower_two k)
  have hB : Integrable (fun x ↦ A x * B x) (expMeasure 1) :=
    memLp_centeredExponentialEntropy_two.integrable_mul (memLp_centeredExponentialPower_two 1)
  have hC : Integrable (fun x ↦ C x * B x) (expMeasure 1) :=
    (memLp_centeredExponentialPower_two k).integrable_mul (memLp_centeredExponentialPower_two 1)
  have hD : Integrable (fun x ↦ B x * B x) (expMeasure 1) :=
    (memLp_centeredExponentialPower_two 1).integrable_mul (memLp_centeredExponentialPower_two 1)
  have h₁ := integral_sub hA (hB.const_mul K)
  have h₂ := integral_sub (hA.sub (hB.const_mul K)) (hC.const_mul a)
  have h₃ := integral_add ((hA.sub (hB.const_mul K)).sub (hC.const_mul a)) (hD.const_mul (a * K))
  simp only [Pi.sub_apply] at h₂ h₃
  simp_rw [hEq]
  rw [h₃, h₂, h₁, integral_const_mul, integral_const_mul, integral_const_mul]
  have e₁ : (∫ x, A x * C x ∂expMeasure 1) =
      (∫ x : ℝ, x ^ (k + 1) * Real.log x ∂expMeasure 1) - sphericalEntropyDeficitLimit * (k.factorial : ℝ) :=
    integral_centeredExponentialEntropy_mul_power k
  have e₂ : (∫ x, A x * B x ∂expMeasure 1) = a := integral_centeredExponentialEntropy_mul_one
  have e₃ : (∫ x, C x * B x ∂expMeasure 1) = K := integral_centeredExponentialPower_mul_one k
  have e₄ : (∫ x, B x * B x ∂expMeasure 1) = 1 := by
    simpa [B] using integral_centeredExponentialPower_mul_one 1
  rw [e₁, e₂, e₃, e₄, integral_unitExp_pow_mul_log]
  have hH : (harmonic (k + 1) : ℝ) = (harmonic k : ℝ) + ((k : ℝ) + 1)⁻¹ := by
    simp [harmonic_succ, Nat.cast_add, Nat.cast_one]
  rw [hH, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  dsimp [a, K, entropyPowerScoreCovariance, sphericalEntropyDeficitLimit]
  have hk : (k : ℝ) + 1 ≠ 0 := by positivity
  field_simp
  ring

theorem entropyPowerScoreCovariance_two : entropyPowerScoreCovariance 2 = 1 := by
  norm_num [entropyPowerScoreCovariance, harmonic_succ, harmonic_zero, Nat.factorial_succ]

end NHBandPoisson
