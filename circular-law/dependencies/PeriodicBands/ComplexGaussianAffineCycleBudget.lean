module

public import PeriodicBands.ComplexGaussianRelativeFourth
public import PeriodicBands.GaussianNormalizedCycleBound
public import PeriodicBands.NormalizedAddedCycleScaling

/-! # A complete finite-parameter fourth-moment comparison for Gaussian affine matrices with a partial matching shift -/

@[expose] public section
noncomputable section
open MeasureTheory Matrix EllipticLaw EllipticLaw.Section4
open scoped BigOperators
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3500000

theorem complex_gaussian_affine_cycle_budget {ι : Type*} [Fintype ι] [DecidableEq ι]
    (laws : ι → ι → CenteredUnitLaw) [∀ i j, ProbabilityTheory.IsGaussian (laws i j).law]
    (w : PermutationPhases ι) (d : ι → ι) (b c : Matrix ι ι ℂ)
    (hOff : ∀ i j, j ≠ d i → b i j = 0)
    (V D : Matrix ι ι ℝ) (hV : ∀ i j, 0 ≤ V i j) (hD : ∀ i j, 0 ≤ D i j)
    (hVRow : ∀ i, (∑ j, V i j) ≤ 1) (hVCol : ∀ j, (∑ i, V i j) ≤ 1)
    (hDRow : ∀ i, (∑ j, D i j) ≤ 1) (hDCol : ∀ j, (∑ i, D i j) ≤ 1)
    (hOrth : ∀ i j, i ≠ j → (∑ a, D i a * D j a) = 0)
    {ε τ : ℝ} (hε : 0 ≤ ε) (hτ : 0 ≤ τ) (hEntry : ∀ i j, V i j ≤ ε)
    (hNoise : ∀ i j, ‖c i j‖ ^ 2 = V i j) (hShift : ∀ i j, ‖b i j‖ ^ 2 = τ * D i j)
    (hN : 0 < Fintype.card ι) (hPositive : 0 < Matrix.permanent (V + τ • D))
    {L m : ℕ} (hL : 0 < L) (hm : 0 < m) :
    let μ := Measure.pi (fun i : ι => Measure.pi (fun j : ι => (laws i j).law))
    let P := independentPhaseValue w (singleShiftAffineFamily b c)
    Integrable (fun x => ‖P x‖ ^ 2) μ ∧ Integrable (fun x => ‖P x‖ ^ 4) μ ∧
      (∫ x, ‖P x‖ ^ 2 ∂μ) = Matrix.permanent (V + τ • D) ∧
      1 ≤ (∫ x, ‖P x‖ ^ 4 ∂μ) / (∫ x, ‖P x‖ ^ 2 ∂μ) ^ 2 ∧
      Real.log ((∫ x, ‖P x‖ ^ 4 ∂μ) / (∫ x, ‖P x‖ ^ 2 ∂μ) ^ 2) / Fintype.card ι ≤
        Real.log 3 / (L : ℝ) +
          (-2 * Real.log (Matrix.permanent (normalizedAddedProfile V D τ)) / Fintype.card ι) / m +
          (3 : ℝ) ^ m * (2 + 2 ^ L) * ε / m := by
  dsimp only
  have hVar : singleShiftVariance b c = V + τ • D := by
    ext i j
    change ‖b i j‖ ^ 2 + ‖c i j‖ ^ 2 = V i j + τ * D i j
    rw [hNoise, hShift]
    ring
  have hk : (fun i j => gaussianShiftFourthRatio (‖c i j‖ ^ 2) (‖b i j‖ ^ 2)) =
      gaussianShiftFourthProfile V D τ := by
    funext i j
    simp only [hNoise, hShift, gaussianShiftFourthProfile]
  have hAdded := hPositive
  have hNorm : 0 < Matrix.permanent (normalizedAddedProfile V D τ) := by
    rw [normalizedAddedProfile, Matrix.permanent_smul]
    exact mul_pos (pow_pos (inv_pos.mpr (by linarith : 0 < 1 + τ)) _) hAdded
  have hActual : 0 < Matrix.permanent (singleShiftVariance b c) := by rwa [hVar]
  rcases complex_gaussian_affine_relative_fourth_cycle laws w d b c hOff hActual with
    ⟨hi2, hi4, hSecond, hLower, _, hLog⟩
  rw [hVar] at hSecond
  rw [pair_cycle_expectation_profile_congr _ _ _ _ _
    (fun i j => add_nonneg (hV i j) (mul_nonneg hτ (hD i j))) hActual hAdded hVar hk] at hLog
  have hPair := normalized_added_pair_cycle_eq V D (gaussianShiftFourthProfile V D τ)
    hV hD hτ hAdded hNorm
  have hLogNormalized := hLog.trans_eq (congrArg Real.log hPair.symm)
  have hBudget := (gaussian_normalized_shift_cycle_bound V D hV hD hVRow hVCol hDRow hDCol
    hOrth hε hτ hEntry hN hNorm hL hm).2
  exact ⟨hi2, hi4, hSecond, hLower,
    (div_le_div_of_nonneg_right hLogNormalized (Nat.cast_nonneg (Fintype.card ι))).trans hBudget⟩

end PeriodicBands
