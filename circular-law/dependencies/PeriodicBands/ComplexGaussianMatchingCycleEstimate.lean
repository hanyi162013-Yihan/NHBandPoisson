module

public import PeriodicBands.ComplexGaussianAffineCycleEstimate

/-! # A partial matching shift has the same cycle estimate for every independent complex Gaussian entry pattern -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Matrix EllipticLaw EllipticLaw.Section4
open scoped BigOperators
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3500000

theorem complex_gaussian_matching_cycle_estimate {N : ℕ} {α : Type*} [DecidableEq α]
    (laws : Fin N → Fin N → CenteredUnitLaw) [∀ i j, IsGaussian (laws i j).law]
    (V : Matrix (Fin N) (Fin N) ℝ) (a : Matrix (Fin N) (Fin N) ℂ)
    (rows cols : Fin N → α) (hRows : Function.Injective rows) (hCols : Function.Injective cols)
    (hV : ∀ i j, 0 ≤ V i j) (hVRow : ∀ i, (∑ j, V i j) ≤ 1)
    (hVCol : ∀ j, (∑ i, V i j) ≤ 1) (hNoise : ∀ i j, ‖a i j‖ ^ 2 = V i j)
    (z : ℂ) {width d : ℕ} (hWidth : 36 ≤ width) {C₀ C₁ C₂ : ℝ}
    (hC₀ : 0 ≤ C₀) (hC₂ : 0 ≤ C₂) (hEntry : ∀ i j, V i j ≤ C₀ / width)
    (hN : 0 < N)
    (hPositive : 0 < Matrix.permanent (normalizedAddedProfile V (matchingVarianceMask rows cols) (‖z‖ ^ 2)))
    (hPerCost : -Real.log (Matrix.permanent (normalizedAddedProfile V (matchingVarianceMask rows cols) (‖z‖ ^ 2))) ≤
      C₁ * N + C₂ * d * Real.log (width : ℝ)) :
    let μ := Measure.pi (fun i => Measure.pi (fun j => (laws i j).law))
    let p := fun x : Fin N → Fin N → ℂ =>
      Matrix.det (fun i j => matchingGaussianShift rows cols z i j + a i j * x i j)
    Integrable (fun x => ‖p x‖ ^ 2) μ ∧ Integrable (fun x => ‖p x‖ ^ 4) μ ∧
      (∫ x, ‖p x‖ ^ 2 ∂μ) = Matrix.permanent (V + ‖z‖ ^ 2 • matchingVarianceMask rows cols) ∧
      1 ≤ (∫ x, ‖p x‖ ^ 4 ∂μ) / (∫ x, ‖p x‖ ^ 2 ∂μ) ^ 2 ∧
      (∫ x, ‖p x‖ ^ 4 ∂μ) / (∫ x, ‖p x‖ ^ 2 ∂μ) ^ 2 ≤
        Real.exp ((4 * C₂ * Real.log 36) * d + N * gaussianCycleError C₀ C₁ width) := by
  dsimp only
  letI : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp hN
  obtain ⟨exception, hOff⟩ := matching_gaussian_shift_exception rows cols hCols z
  have h := complex_gaussian_affine_cycle_estimate laws (determinantPhases (Fin N))
    exception (matchingGaussianShift rows cols z) a hOff V (matchingVarianceMask rows cols)
    hV (matching_variance_mask_nonneg rows cols) hVRow hVCol
    (matching_variance_mask_row_sum rows cols hCols) (matching_variance_mask_column_sum rows cols hRows)
    (fun i j hij => matching_variance_mask_distinct_row_gram rows cols hRows hij)
    hWidth (sq_nonneg ‖z‖) hC₀ hC₂ hEntry hNoise (matching_gaussian_shift_norm rows cols z)
    (by simpa only [Fintype.card_fin] using hN) hPositive
    (by simpa only [Fintype.card_fin] using hPerCost)
  have hPhase : independentPhaseValue (determinantPhases (Fin N))
      (singleShiftAffineFamily (matchingGaussianShift rows cols z) a) =
      (fun x : Fin N → Fin N → ℂ =>
        Matrix.det (fun i j => matchingGaussianShift rows cols z i j + a i j * x i j)) := by
    funext x
    exact determinantPhases_sum _
  simpa only [hPhase, Fintype.card_fin] using h

end PeriodicBands
