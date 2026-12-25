module

public import PeriodicBands.GaussianMatchingCycleEstimate
public import PeriodicBands.ComplexGaussianAffineCycleBudget

/-! # The optimized Gaussian cycle estimate for arbitrary complex affine coefficients realizing the given noise and shift variances -/

@[expose] public section
noncomputable section
open MeasureTheory Matrix EllipticLaw EllipticLaw.Section4
open scoped BigOperators
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3500000

theorem complex_gaussian_affine_cycle_estimate {ι : Type*} [Fintype ι] [DecidableEq ι]
    (laws : ι → ι → CenteredUnitLaw) [∀ i j, ProbabilityTheory.IsGaussian (laws i j).law]
    (w : PermutationPhases ι) (exception : ι → ι) (b c : Matrix ι ι ℂ)
    (hOff : ∀ i j, j ≠ exception i → b i j = 0)
    (V D : Matrix ι ι ℝ) (hV : ∀ i j, 0 ≤ V i j) (hD : ∀ i j, 0 ≤ D i j)
    (hVRow : ∀ i, (∑ j, V i j) ≤ 1) (hVCol : ∀ j, (∑ i, V i j) ≤ 1)
    (hDRow : ∀ i, (∑ j, D i j) ≤ 1) (hDCol : ∀ j, (∑ i, D i j) ≤ 1)
    (hOrth : ∀ i j, i ≠ j → (∑ a, D i a * D j a) = 0)
    {width d : ℕ} (hWidth : 36 ≤ width) {τ C₀ C₁ C₂ : ℝ}
    (hτ : 0 ≤ τ) (hC₀ : 0 ≤ C₀) (hC₂ : 0 ≤ C₂) (hEntry : ∀ i j, V i j ≤ C₀ / width)
    (hNoise : ∀ i j, ‖c i j‖ ^ 2 = V i j) (hShift : ∀ i j, ‖b i j‖ ^ 2 = τ * D i j)
    (hN : 0 < Fintype.card ι) (hPositive : 0 < Matrix.permanent (normalizedAddedProfile V D τ))
    (hPerCost : -Real.log (Matrix.permanent (normalizedAddedProfile V D τ)) ≤
      C₁ * Fintype.card ι + C₂ * d * Real.log (width : ℝ)) :
    let μ := Measure.pi (fun i : ι => Measure.pi (fun j : ι => (laws i j).law))
    let P := independentPhaseValue w (singleShiftAffineFamily b c)
    Integrable (fun x => ‖P x‖ ^ 2) μ ∧ Integrable (fun x => ‖P x‖ ^ 4) μ ∧
      (∫ x, ‖P x‖ ^ 2 ∂μ) = Matrix.permanent (V + τ • D) ∧
      1 ≤ (∫ x, ‖P x‖ ^ 4 ∂μ) / (∫ x, ‖P x‖ ^ 2 ∂μ) ^ 2 ∧
      (∫ x, ‖P x‖ ^ 4 ∂μ) / (∫ x, ‖P x‖ ^ 2 ∂μ) ^ 2 ≤
        Real.exp ((4 * C₂ * Real.log 36) * d + Fintype.card ι * gaussianCycleError C₀ C₁ width) := by
  dsimp only
  have hAdded : 0 < Matrix.permanent (V + τ • D) := by
    have h := hPositive
    rw [normalizedAddedProfile, Matrix.permanent_smul] at h
    exact (mul_pos_iff_of_pos_left (pow_pos (inv_pos.mpr (by linarith : 0 < 1 + τ)) _)).1 h
  rcases complex_gaussian_affine_cycle_budget laws w exception b c hOff V D hV hD hVRow hVCol hDRow hDCol hOrth
    (show 0 ≤ C₀ / (width : ℝ) by positivity) hτ hEntry hNoise hShift hN hAdded
    (gaussian_cycle_cutoff_pos hWidth) (gaussian_cycle_cutoff_pos hWidth) with
    ⟨hi2, hi4, hSecond, hLower, hLog⟩
  have hOpt := gaussian_cycle_budget_optimized hWidth hC₀ hC₂ (Nat.cast_pos.mpr hN) (Nat.cast_nonneg d) hPerCost
    (by simpa only [neg_mul, mul_neg] using hLog)
  refine ⟨hi2, hi4, hSecond, hLower, ?_⟩
  calc
    _ = Real.exp (Real.log _) := (Real.exp_log (lt_of_lt_of_le zero_lt_one hLower)).symm
    _ ≤ _ := Real.exp_le_exp.mpr hOpt

end PeriodicBands
