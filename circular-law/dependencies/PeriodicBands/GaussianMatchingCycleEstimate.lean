module

public import PeriodicBands.GaussianAffineCycleBudget
public import PeriodicBands.GaussianCycleOptimization
public import PeriodicBands.MatchingGaussianCoefficients

/-! # Lemma C.4: the actual Gaussian determinant fourth-moment ratio has an order-d boundary cost and an explicit vanishing bulk error -/

@[expose] public section
noncomputable section
open MeasureTheory Matrix EllipticLaw EllipticLaw.Section4
open scoped BigOperators
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4000000

def matchingGaussianDeterminant {ι α : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq α]
    (V : Matrix ι ι ℝ) (rows cols : ι → α) (z : ℂ) (x : ι → ι → ℂ) : ℂ :=
  Matrix.det (fun i j => matchingGaussianShift rows cols z i j + gaussianVarianceCoefficient V i j * x i j)

theorem matching_gaussian_determinant_eq_phase {ι α : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq α]
    (V : Matrix ι ι ℝ) (rows cols : ι → α) (z : ℂ) :
    independentPhaseValue (determinantPhases ι)
        (singleShiftAffineFamily (matchingGaussianShift rows cols z) (gaussianVarianceCoefficient V)) =
      matchingGaussianDeterminant V rows cols z := by
  funext x
  exact determinantPhases_sum _

theorem gaussian_matching_cycle_estimate_C411 {ι α : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq α]
    (V : Matrix ι ι ℝ) (rows cols : ι → α) (hRows : Function.Injective rows) (hCols : Function.Injective cols)
    (hV : ∀ i j, 0 ≤ V i j) (hVRow : ∀ i, (∑ j, V i j) ≤ 1) (hVCol : ∀ j, (∑ i, V i j) ≤ 1)
    (z : ℂ) {b d : ℕ} (hb : 36 ≤ b) {C₀ C₁ C₂ : ℝ}
    (hC₀ : 0 ≤ C₀) (hC₂ : 0 ≤ C₂) (hEntry : ∀ i j, V i j ≤ C₀ / b)
    (hN : 0 < Fintype.card ι)
    (hPositive : 0 < Matrix.permanent (normalizedAddedProfile V (matchingVarianceMask rows cols) (‖z‖ ^ 2)))
    (hPerCost : -Real.log (Matrix.permanent (normalizedAddedProfile V (matchingVarianceMask rows cols) (‖z‖ ^ 2))) ≤
      C₁ * Fintype.card ι + C₂ * d * Real.log (b : ℝ)) :
    let μ := Measure.pi (fun _ : ι => Measure.pi (fun _ : ι => standardGaussianRealEntryLaw.complexLaw))
    let p := matchingGaussianDeterminant V rows cols z
    Integrable (fun x => ‖p x‖ ^ 2) μ ∧ Integrable (fun x => ‖p x‖ ^ 4) μ ∧
      (∫ x, ‖p x‖ ^ 2 ∂μ) = Matrix.permanent (V + ‖z‖ ^ 2 • matchingVarianceMask rows cols) ∧
      1 ≤ (∫ x, ‖p x‖ ^ 4 ∂μ) / (∫ x, ‖p x‖ ^ 2 ∂μ) ^ 2 ∧
      (∫ x, ‖p x‖ ^ 4 ∂μ) / (∫ x, ‖p x‖ ^ 2 ∂μ) ^ 2 ≤
        Real.exp ((4 * C₂ * Real.log 36) * d + Fintype.card ι * gaussianCycleError C₀ C₁ b) := by
  dsimp only
  letI : Nonempty ι := Fintype.card_pos_iff.mp hN
  obtain ⟨exception, hOff⟩ := matching_gaussian_shift_exception rows cols hCols z
  have hτ : 0 ≤ ‖z‖ ^ 2 := sq_nonneg _
  have hAdded : 0 < Matrix.permanent (V + ‖z‖ ^ 2 • matchingVarianceMask rows cols) := by
    have h := hPositive
    rw [normalizedAddedProfile, Matrix.permanent_smul] at h
    exact (mul_pos_iff_of_pos_left (pow_pos (inv_pos.mpr (by positivity : 0 < 1 + ‖z‖ ^ 2)) _)).1 h
  have h := gaussian_affine_cycle_budget (determinantPhases ι) exception
    (matchingGaussianShift rows cols z) (gaussianVarianceCoefficient V) hOff
    V (matchingVarianceMask rows cols) hV (matching_variance_mask_nonneg rows cols) hVRow hVCol
    (matching_variance_mask_row_sum rows cols hCols) (matching_variance_mask_column_sum rows cols hRows)
    (fun i j hij => matching_variance_mask_distinct_row_gram rows cols hRows hij)
    (show 0 ≤ C₀ / (b : ℝ) by positivity) hτ hEntry
    (gaussian_variance_coefficient_norm V hV) (matching_gaussian_shift_norm rows cols z) hN hAdded
    (gaussian_cycle_cutoff_pos hb) (gaussian_cycle_cutoff_pos hb)
  dsimp only at h
  rw [matching_gaussian_determinant_eq_phase] at h
  rcases h with ⟨hi2, hi4, hSecond, hLower, hLog⟩
  have hOpt := gaussian_cycle_budget_optimized hb hC₀ hC₂ (Nat.cast_pos.mpr hN) (Nat.cast_nonneg d) hPerCost
    (by simpa only [neg_mul, mul_neg] using hLog)
  refine ⟨hi2, hi4, hSecond, hLower, ?_⟩
  calc
    _ = Real.exp (Real.log _) := (Real.exp_log (lt_of_lt_of_le zero_lt_one hLower)).symm
    _ ≤ _ := Real.exp_le_exp.mpr hOpt

end PeriodicBands
