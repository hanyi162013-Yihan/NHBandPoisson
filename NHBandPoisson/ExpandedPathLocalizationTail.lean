module

public import NHBandPoisson.ExpandedPathLocalizationShell

/-! Dyadic threshold summation for Theorem 1.4. -/

@[expose] public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace NHBandPoisson

private theorem threshold_sqrt_half_le (a : ℝ) (ha : 0 ≤ a) :
    Real.sqrt (a / 2) ≤ 3 / 4 * Real.sqrt a := by
  apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
  rw [Real.sq_sqrt (by positivity), mul_pow, Real.sq_sqrt ha]
  linarith

/-- Charging half the threshold to this scale leaves the other half for
the doubled scale. The induction stops when the distant set is empty. -/
theorem lintegral_openPinnedLogProfile_threshold_le (m n : ℕ)
    (z : ℂ) (hz : ‖z‖ ≤ 1) (r : ℕ) (hr : 1 ≤ r) {u : ℝ} (hu : 0 < u) (hu' : u ≤ 1) :
    (∫⁻ x, ENNReal.ofReal (profileThresholdMass x (openProfileDistant r) u) ∂openPinnedLogProfileLaw m n z) ≤
      ENNReal.ofReal (20000 * Real.sqrt (((m + 1 : ℕ) : ℝ) / (r : ℝ)) *
        (Real.log (1 / u) + 4 * Real.log 2)) := by
  by_cases h : n + 1 ≤ r
  · have he (i : Fin (n + 1)) : openProfileDistant r i = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro j hj
      have hd := (Finset.mem_filter.mp hj).2
      unfold openBlockDistance at hd
      omega
    simp [profileThresholdMass_empty _ _ hu he]
  · let ν := openPinnedLogProfileLaw m n z
    let a : ℝ := ((m + 1 : ℕ) : ℝ) / (r : ℝ)
    have ha : 0 ≤ a := by dsimp [a]; positivity
    have hl : 0 ≤ Real.log (1 / u) := Real.log_nonneg ((one_le_div hu).mpr hu')
    have hl2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have he : Real.log (1 / (u / 2)) = Real.log (1 / u) + Real.log 2 := by
      rw [show 1 / (u / 2) = 1 / u * 2 by ring, Real.log_mul (by positivity) (by norm_num)]
    have hu2 : 0 < u / 2 := by positivity
    have hu2' : u / 2 ≤ 1 := by linarith
    have hRec := lintegral_openPinnedLogProfile_threshold_le m n z hz (2 * r) (by omega) hu2 hu2'
    have hSqrt : Real.sqrt (((m + 1 : ℕ) : ℝ) / ((2 * r : ℕ) : ℝ)) ≤ 3 / 4 * Real.sqrt a := by
      rw [Nat.cast_mul, Nat.cast_ofNat, mul_comm (2 : ℝ), ← div_div]
      exact threshold_sqrt_half_le a ha
    calc
      _ ≤ (∫⁻ x, ENNReal.ofReal (profileThresholdMass x (openProfileShell r) (u / 2)) ∂ν) +
          ∫⁻ x, ENNReal.ofReal (profileThresholdMass x (openProfileDistant (2 * r)) (u / 2)) ∂ν := by
        have hm : Measurable (fun x : Fin n → ℝ ↦ ENNReal.ofReal (profileThresholdMass x (openProfileShell r) (u / 2))) :=
          ENNReal.measurable_ofReal.comp (measurable_profileThresholdMass (openProfileShell r) (u / 2))
        rw [← lintegral_add_left hm]
        apply lintegral_mono
        intro x
        simp only [← ENNReal.ofReal_add (profileThresholdMass_nonneg _ _ _) (profileThresholdMass_nonneg _ _ _)]
        exact ENNReal.ofReal_le_ofReal (openProfileThresholdMass_split x r u)
      _ ≤ ENNReal.ofReal (2500 * Real.sqrt a * Real.log (1 / (u / 2))) +
          ENNReal.ofReal (20000 * Real.sqrt (((m + 1 : ℕ) : ℝ) / ((2 * r : ℕ) : ℝ)) *
            (Real.log (1 / (u / 2)) + 4 * Real.log 2)) :=
        add_le_add (lintegral_openPinnedLogProfile_shell_le m n z hz hr hu2 hu2') hRec
      _ ≤ ENNReal.ofReal (20000 * Real.sqrt a * (Real.log (1 / u) + 4 * Real.log 2)) := by
        rw [he, ← ENNReal.ofReal_add (by positivity) (by positivity)]
        apply ENNReal.ofReal_le_ofReal
        have hmul := mul_le_mul_of_nonneg_right hSqrt
          (show 0 ≤ Real.log (1 / u) + Real.log 2 + 4 * Real.log 2 by positivity)
        linarith only [hmul, mul_nonneg (Real.sqrt_nonneg a) hl, mul_nonneg (Real.sqrt_nonneg a) hl2]
termination_by n + 1 - r
decreasing_by omega

end NHBandPoisson
