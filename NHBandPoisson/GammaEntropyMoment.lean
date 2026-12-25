module

public import NHBandPoisson.ExponentialEntropyScore
public import NHBandPoisson.SphericalCoordinateMixedMoments

/-! The logarithmic first moment of the Gaussian block mass gives
the finite-width centering for the spherical entropy deficit. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace NHBandPoisson

theorem ae_gammaNatShape_nonneg (n : ℕ) : ∀ᵐ x ∂gammaMeasure (n + 1) 1, 0 ≤ x := by
  rw [← standardGaussianBlockMass_map n]
  exact (ae_map_iff continuous_directionLengthSq.measurable.aemeasurable measurableSet_Ici).mpr
    (ae_of_all _ fun x ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg ‖x j‖)

theorem integrable_gammaNatShape_pow (n k : ℕ) :
    Integrable (fun x : ℝ ↦ x ^ k) (gammaMeasure (n + 1) 1) := by
  have h := (ae_gammaNatShape_nonneg n).mono fun x hx ↦ pow_nonneg hx k
  refine ⟨(measurable_id.pow_const k).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal h, lintegral_gammaNatShape_pow]
  exact ENNReal.div_lt_top (by simp) (by exact_mod_cast Nat.factorial_ne_zero n)

theorem integral_gammaNatShape_pow (n k : ℕ) :
    (∫ x : ℝ, x ^ k ∂gammaMeasure (n + 1) 1) = ((n + k).factorial : ℝ) / (n.factorial : ℝ) := by
  rw [integral_eq_lintegral_of_nonneg_ae
    ((ae_gammaNatShape_nonneg n).mono fun x hx ↦ pow_nonneg hx k)
    (integrable_gammaNatShape_pow n k).aestronglyMeasurable, lintegral_gammaNatShape_pow,
    ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast]

theorem integral_gammaNatShape_id (n : ℕ) :
    (∫ x : ℝ, x ∂gammaMeasure (n + 1) 1) = ((n + 1 : ℕ) : ℝ) := by
  simpa only [pow_one, Nat.factorial_succ, Nat.cast_mul,
    mul_div_cancel_right₀ _ (show (n.factorial : ℝ) ≠ 0 by exact_mod_cast Nat.factorial_ne_zero n)]
    using integral_gammaNatShape_pow n 1

theorem integrable_gammaNatShape_mul_log (n : ℕ) :
    Integrable (fun x : ℝ ↦ x * Real.log x) (gammaMeasure (n + 1) 1) := by
  let : IsProbabilityMeasure (gammaMeasure (n + 1) 1) := isProbabilityMeasure_gammaMeasure (by positivity) one_pos
  have h : Integrable (fun x : ℝ ↦ 1 + x ^ 2) (gammaMeasure (n + 1) 1) :=
    (integrable_const 1).add (integrable_gammaNatShape_pow n 2)
  exact h.mono' Real.continuous_mul_log.aestronglyMeasurable
    ((ae_gammaNatShape_nonneg n).mono fun x hx ↦ by rw [Real.norm_eq_abs]; exact abs_mul_log_le_one_add_sq hx)

theorem integral_gammaNatShape_mul_log_eq_deriv (n : ℕ) :
    (∫ x : ℝ, x * Real.log x ∂gammaMeasure (n + 1) 1) =
      (n.factorial : ℝ)⁻¹ * deriv Real.Gamma (((n + 1 : ℕ) : ℝ) + 1) := by
  let s : ℝ := ((n + 1 : ℕ) : ℝ) + 1
  have hs : 0 < s := by dsimp [s]; positivity
  have hD := (Real.hasDerivAt_Gamma_of_pos hs).deriv
  have hn : s - 1 = ((n + 1 : ℕ) : ℝ) := by simp [s]
  rw [hn] at hD
  simp_rw [Real.rpow_natCast] at hD
  rw [show ((n + 1 : ℕ) : ℝ) + 1 = s by rfl, hD, ← integral_const_mul]
  have hPDF : Measurable (gammaPDF (n + 1) 1) := ENNReal.measurable_ofReal.comp (measurable_gammaPDFReal _ _)
  have hTop : ∀ᵐ x : ℝ ∂volume, gammaPDF (n + 1) 1 x < ⊤ := ae_of_all _ fun x ↦ ENNReal.ofReal_lt_top
  rw [gammaMeasure, integral_withDensity_eq_integral_toReal_smul hPDF hTop,
    ← integral_indicator measurableSet_Ioi]
  apply integral_congr_ae
  filter_upwards with x
  rcases lt_trichotomy x 0 with hx | hx | hx
  · have hNo : x ∉ Ioi (0 : ℝ) := not_lt_of_ge hx.le
    simp [gammaPDF_of_neg hx, indicator_of_notMem hNo]
  · subst x
    simp
  · have hIn : x ∈ Ioi (0 : ℝ) := hx
    rw [indicator_of_mem hIn, gammaPDF_natShape_one hx.le, ENNReal.toReal_mul, ENNReal.toReal_inv,
      ENNReal.toReal_natCast, ENNReal.toReal_ofReal (mul_nonneg (pow_nonneg hx.le _) (Real.exp_nonneg _)),
      smul_eq_mul, pow_succ]
    ring

theorem integral_gammaNatShape_mul_log (n : ℕ) :
    (∫ x : ℝ, x * Real.log x ∂gammaMeasure (n + 1) 1) =
      ((n + 1 : ℕ) : ℝ) * ((harmonic (n + 1) : ℝ) - Real.eulerMascheroniConstant) := by
  rw [integral_gammaNatShape_mul_log_eq_deriv, Real.deriv_Gamma_nat, Nat.factorial_succ, Nat.cast_mul]
  have hn : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  field_simp
  ring

theorem integral_gammaNatShape_scaled_mul_log (n : ℕ) :
    let W := ((n + 1 : ℕ) : ℝ)
    (∫ x : ℝ, (x / W) * Real.log (x / W) ∂gammaMeasure (n + 1) 1) =
      (harmonic (n + 1) : ℝ) - Real.eulerMascheroniConstant - Real.log W := by
  intro W
  have hW : 0 < W := by dsimp [W]; positivity
  have hEq (x : ℝ) : (x / W) * Real.log (x / W) = (x * Real.log x - x * Real.log W) / W := by
    by_cases hx : x = 0
    · simp [hx]
    · rw [Real.log_div hx hW.ne']
      ring
  simp_rw [hEq, integral_div]
  have hI : Integrable (fun x : ℝ ↦ x * Real.log W) (gammaMeasure (n + 1) 1) := by
    simpa only [pow_one] using (integrable_gammaNatShape_pow n 1).mul_const (Real.log W)
  rw [integral_sub (integrable_gammaNatShape_mul_log n) hI, integral_mul_const,
    integral_gammaNatShape_mul_log, integral_gammaNatShape_id]
  change (W * _ - W * _) / W = _
  field_simp

theorem integrable_gammaNatShape_scaled_mul_log (n : ℕ) :
    let W := ((n + 1 : ℕ) : ℝ)
    Integrable (fun x : ℝ ↦ (x / W) * Real.log (x / W)) (gammaMeasure (n + 1) 1) := by
  intro W
  have hW : W ≠ 0 := by dsimp [W]; positivity
  have hEq (x : ℝ) : (x / W) * Real.log (x / W) = (x * Real.log x - x * Real.log W) / W := by
    by_cases hx : x = 0
    · simp [hx]
    · rw [Real.log_div hx hW]
      ring
  simp_rw [hEq]
  exact ((integrable_gammaNatShape_mul_log n).sub
    (by simpa only [pow_one] using (integrable_gammaNatShape_pow n 1).mul_const (Real.log W))).div_const W

end NHBandPoisson
