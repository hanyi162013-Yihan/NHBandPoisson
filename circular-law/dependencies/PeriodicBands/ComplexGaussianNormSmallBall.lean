module

public import PeriodicBands.GaussianNormExponential
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! # Dimension-scaled Gaussian norm small balls from the proved exact exponential moment -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000

theorem standard_complex_gaussian_norm_chernoff (d : ℕ) {t R : ℝ} (ht : 0 < t) (hR : 0 ≤ R) :
    (standardComplexGaussian d).real {x | ‖x‖ ≤ R} ≤
      Real.exp (t * R ^ 2) * ((1 + 2 * t) ^ d)⁻¹ := by
  let f := fun x : EuclideanSpace ℂ (Fin d) => Real.exp (-t * ‖x‖ ^ 2)
  let b := Real.exp (-t * R ^ 2)
  have hInt : Integrable f (standardComplexGaussian d) :=
    standard_complex_gaussian_norm_exponential_integrable d (by linarith : -t < 1 / 2)
  have hMark := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ (fun x => (Real.exp_pos _).le)) hInt b
  have hSub : {x : EuclideanSpace ℂ (Fin d) | ‖x‖ ≤ R} ⊆ {x | b ≤ f x} := by
    intro x hx
    apply Real.exp_le_exp.mpr
    have hSq := pow_le_pow_left₀ (norm_nonneg x) hx 2
    nlinarith
  have hMono := measureReal_mono (μ := standardComplexGaussian d) (h₂ := measure_ne_top _ _) hSub
  have hb : 0 < b := Real.exp_pos _
  have hBound : (standardComplexGaussian d).real {x | ‖x‖ ≤ R} ≤ (∫ x, f x ∂standardComplexGaussian d) / b := by
    apply (le_div_iff₀ hb).mpr
    exact (mul_le_mul_of_nonneg_right hMono hb.le).trans (by simpa only [mul_comm] using hMark)
  have hFormula := standard_complex_gaussian_norm_exponential_integral d (by linarith : -t < 1 / 2)
  have hInner : 1 - 2 * (-t) = 1 + 2 * t := by ring
  rw [hInner] at hFormula
  have hInv : b⁻¹ = Real.exp (t * R ^ 2) := by
    dsimp only [b]
    rw [← Real.exp_neg]
    congr 1
    ring
  calc
    _ ≤ (∫ x, f x ∂standardComplexGaussian d) / b := hBound
    _ = _ := by rw [hFormula, div_eq_mul_inv, hInv, mul_comm]

theorem standard_complex_gaussian_norm_scaled_smallBall (d : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    (standardComplexGaussian d).real {x | ‖x‖ ≤ δ * Real.sqrt (d : ℝ)} ≤
      (Real.exp 1 * δ ^ 2) ^ d := by
  let t := (δ ^ 2)⁻¹
  have ht : 0 < t := by dsimp only [t]; positivity
  have hBound := standard_complex_gaussian_norm_chernoff d ht (by positivity : 0 ≤ δ * Real.sqrt (d : ℝ))
  have hExponent : t * (δ * Real.sqrt (d : ℝ)) ^ 2 = d := by
    dsimp only [t]
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
    field_simp
  have hInv : (1 + 2 * t)⁻¹ ≤ δ ^ 2 := by
    have hDen : 0 < 1 + 2 * t := by positivity
    apply (inv_le_iff_one_le_mul₀ hDen).mpr
    have hδsq : δ ^ 2 ≠ 0 := (sq_pos_of_pos hδ).ne'
    have hEq : δ ^ 2 * (1 + 2 * t) = δ ^ 2 + 2 := by
      dsimp only [t]
      field_simp
    rw [hEq]
    nlinarith [sq_nonneg δ]
  rw [hExponent, ← inv_pow] at hBound
  calc
    _ ≤ Real.exp (d : ℝ) * ((1 + 2 * t)⁻¹) ^ d := hBound
    _ ≤ Real.exp (d : ℝ) * (δ ^ 2) ^ d :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hInv d) (Real.exp_pos _).le
    _ = _ := by
      rw [mul_pow, ← Real.exp_nat_mul]
      simp

theorem standard_complex_gaussian_norm_uniform_smallBall {d : ℕ} (hd : 0 < d) {δ : ℝ} (hδ : 0 < δ) :
    (standardComplexGaussian d).real {x | ‖x‖ ≤ δ * Real.sqrt (d : ℝ)} ≤ Real.exp 1 * δ ^ 2 := by
  let B := Real.exp 1 * δ ^ 2
  have hB0 : 0 ≤ B := by dsimp only [B]; positivity
  by_cases hB : B ≤ 1
  · have hPow : B ^ d ≤ B := by
      obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
      rw [hn, pow_succ]
      exact mul_le_of_le_one_left hB0 (pow_le_one₀ hB0 hB)
    exact (standard_complex_gaussian_norm_scaled_smallBall d hδ).trans hPow
  · exact (measureReal_le_one (μ := standardComplexGaussian d)).trans (le_of_not_ge hB)

end PeriodicBands
