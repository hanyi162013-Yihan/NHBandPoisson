module

public import NHBandPoisson.UnitIntervalNormalizedMassGaps

/-! Jensen's exponential bound controls the largest normalized mass
using the centered log path. -/

@[expose] public noncomputable section

open MeasureTheory Set

namespace NHBandPoisson

theorem unitIntervalPathMean_mono {f g : C(unitInterval, ℝ)} (h : ∀ t, f t ≤ g t) :
    unitIntervalPathMean f ≤ unitIntervalPathMean g := by
  let P := projIcc 0 1 (show (0 : ℝ) ≤ 1 from zero_le_one)
  have hI (w : C(unitInterval, ℝ)) : Integrable (fun x ↦ w (P x)) unitIntervalUniformReal := by
    simpa only [P, ContinuousMap.one_apply, mul_one] using
      integrable_unitIntervalPathProduct w (1 : C(unitInterval, ℝ))
  rw [unitIntervalPathMean_eq_integral, unitIntervalPathMean_eq_integral]
  exact integral_mono (hI f) (hI g) (fun x ↦ h (P x))

theorem unitIntervalPathMean_centeredPath_eq_zero (f : C(unitInterval, ℝ)) :
    unitIntervalPathMean (unitIntervalCenteredPath f) = 0 := by
  have h : unitIntervalCenteredPath f = f - unitIntervalPathMean f • (1 : C(unitInterval, ℝ)) := rfl
  rw [h, map_sub, map_smul, unitIntervalPathMean_one, smul_eq_mul, mul_one, sub_self]

theorem unitIntervalNormalizedExponentialPath_centered_eq (a : ℝ) (f : C(unitInterval, ℝ)) :
    unitIntervalNormalizedExponentialPath a (unitIntervalCenteredPath f) =
      unitIntervalNormalizedExponentialPath a f := by
  let c := Real.exp (-a * unitIntervalPathMean f)
  have hc : 0 < c := Real.exp_pos _
  have hE : exponentialPath a (unitIntervalCenteredPath f) = c • exponentialPath a f := by
    ext t
    simp only [exponentialPath_apply, unitIntervalCenteredPath_apply, ContinuousMap.smul_apply, smul_eq_mul]
    dsimp only [c]
    rw [← Real.exp_add]
    congr 1
    ring
  simp only [unitIntervalNormalizedExponentialPath, hE, map_smul, smul_eq_mul, smul_smul]
  rw [mul_inv_rev, mul_assoc, inv_mul_cancel₀ hc.ne', mul_one]

theorem one_le_unitIntervalPathMean_exponentialPath_of_mean_zero
    (a : ℝ) (f : C(unitInterval, ℝ)) (hMean : unitIntervalPathMean f = 0) :
    1 ≤ unitIntervalPathMean (exponentialPath a f) := by
  have h := unitIntervalPathMean_mono (f := (1 : C(unitInterval, ℝ)) + a • f)
    (g := exponentialPath a f) (fun t ↦ by
      simp only [exponentialPath_apply, ContinuousMap.add_apply, ContinuousMap.one_apply,
        ContinuousMap.smul_apply, smul_eq_mul, add_comm (1 : ℝ)]
      exact Real.add_one_le_exp (a * f t))
  rwa [map_add, unitIntervalPathMean_one, map_smul, hMean, smul_zero, add_zero] at h

theorem norm_unitIntervalNormalizedExponentialPath_le_exp_centered
    {a : ℝ} (ha : 0 ≤ a) (f : C(unitInterval, ℝ)) :
    ‖unitIntervalNormalizedExponentialPath a f‖ ≤ Real.exp (a * ‖unitIntervalCenteredPath f‖) := by
  rw [← unitIntervalNormalizedExponentialPath_centered_eq a f]
  let g := unitIntervalCenteredPath f
  let C := unitIntervalPathMean (exponentialPath a g)
  have hC : 1 ≤ C := one_le_unitIntervalPathMean_exponentialPath_of_mean_zero a g
    (unitIntervalPathMean_centeredPath_eq_zero f)
  apply (ContinuousMap.norm_le _ (Real.exp_nonneg _)).mpr
  intro t
  rw [Real.norm_eq_abs, abs_of_pos (unitIntervalNormalizedExponentialPath_pos a g t)]
  change C⁻¹ * Real.exp (a * g t) ≤ Real.exp (a * ‖g‖)
  have ht : g t ≤ ‖g‖ := (le_abs_self _).trans (by
    simpa only [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm g t)
  exact (mul_le_of_le_one_left (Real.exp_nonneg _) (inv_le_one_of_one_le₀ hC)).trans
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht ha))

theorem unitIntervalMassStatistics_le_of_mean_one (f : C(unitInterval, ℝ))
    (hf : ∀ t, 0 < f t) (hMean : unitIntervalPathMean f = 1) :
    (unitIntervalMassStatistics f).1 ≤ ‖f‖ ∧ (unitIntervalMassStatistics f).2 ≤ Real.log ‖f‖ := by
  have hNorm (t : unitInterval) : f t ≤ ‖f‖ := (le_abs_self _).trans (by
    simpa only [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm f t)
  have hP := unitIntervalPathMean_mono (f := f ^ 2) (g := ‖f‖ • f) (fun t ↦ by
    simp only [ContinuousMap.smul_apply, smul_eq_mul, pow_two]
    exact mul_le_mul_of_nonneg_right (hNorm t) (hf t).le)
  have hH := unitIntervalPathMean_mono (f := massEntropyDensityPath f) (g := Real.log ‖f‖ • f)
    (fun t ↦ by
      change f t * Real.log (f t) ≤ Real.log ‖f‖ * f t
      rw [mul_comm (Real.log ‖f‖)]
      exact mul_le_mul_of_nonneg_left (Real.log_le_log (hf t) (hNorm t)) (hf t).le)
  rw [map_smul, hMean, smul_eq_mul, mul_one] at hP hH
  exact ⟨hP, hH⟩

end NHBandPoisson

