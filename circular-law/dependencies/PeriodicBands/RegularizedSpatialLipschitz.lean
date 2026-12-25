module

public import PeriodicBands.OriginalFixedRegularizationLimit
public import EllipticLaw.Appendix.RegularizedLogDetTransport

/-! # Uniform spatial Lipschitz bounds at fixed regularization -/

@[expose] public section
noncomputable section
open Matrix MeasureTheory Filter
open scoped Matrix.Norms.Elementwise
namespace PeriodicBands
open EllipticLaw
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

theorem regularizedLogDet_scalar_add_lipschitz (A : Matrix ι ι ℂ) (z w : ℂ)
    {η : ℝ} (hη : 0 < η) :
    |regularizedLogDet (A + Matrix.scalar ι z) η - regularizedLogDet (A + Matrix.scalar ι w) η| ≤
      ‖z - w‖ / (2 * η) := by
  have h := regularizedLogDet_sub_square_le (A + Matrix.scalar ι w) (A + Matrix.scalar ι z) hη
  have he : (A + Matrix.scalar ι z) - (A + Matrix.scalar ι w) = Matrix.scalar ι (z - w) := by
    rw [map_sub]
    abel
  rw [he, matrixFrobeniusSq_scalar] at h
  have hN : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hCoeff : (Fintype.card ι : ℝ) * ‖z - w‖ ^ 2 / (4 * η ^ 2 * Fintype.card ι) =
      (‖z - w‖ / (2 * η)) ^ 2 := by field_simp; ring
  rw [hCoeff] at h
  apply (sq_le_sq₀ (abs_nonneg _) (by positivity : 0 ≤ ‖z - w‖ / (2 * η))).mp
  simpa only [sq_abs] using h

theorem regularizedLogDet_scalar_sub_lipschitz (A : Matrix ι ι ℂ) (z w : ℂ)
    {η : ℝ} (hη : 0 < η) :
    |regularizedLogDet (A - Matrix.scalar ι z) η - regularizedLogDet (A - Matrix.scalar ι w) η| ≤
      ‖z - w‖ / (2 * η) := by
  have he (u : ℂ) : A + Matrix.scalar ι (-u) = A - Matrix.scalar ι u := by rw [map_neg, sub_eq_add_neg]
  simpa only [he, neg_sub_neg, norm_sub_rev] using! regularizedLogDet_scalar_add_lipschitz A (-z) (-w) hη

theorem original_expected_scalar_add_lipschitz (laws : ι × ι → RealEntryLaw)
    (S : Matrix ι ι ℝ) (z w : ℂ) {η : ℝ} (hη : 0 < η) :
    |(∫ x, regularizedLogDet (varianceProfileMatrix S (Matrix.scalar ι z) x) η ∂originalFlatEntryMeasure laws) -
      (∫ x, regularizedLogDet (varianceProfileMatrix S (Matrix.scalar ι w) x) η ∂originalFlatEntryMeasure laws)| ≤
      ‖z - w‖ / (2 * η) := by
  have hz := integrable_regularizedLogDet (originalFlatEntryMeasure laws)
    (varianceProfileMatrix S (Matrix.scalar ι z)) (varianceProfileMatrix_measurable _ _)
    (original_profile_energy_integrable _ _ _) hη
  have hw := integrable_regularizedLogDet (originalFlatEntryMeasure laws)
    (varianceProfileMatrix S (Matrix.scalar ι w)) (varianceProfileMatrix_measurable _ _)
    (original_profile_energy_integrable _ _ _) hη
  have hPoint : ∀ᵐ x ∂originalFlatEntryMeasure laws,
      ‖regularizedLogDet (varianceProfileMatrix S (Matrix.scalar ι z) x) η -
        regularizedLogDet (varianceProfileMatrix S (Matrix.scalar ι w) x) η‖ ≤ ‖z - w‖ / (2 * η) := by
    apply ae_of_all
    intro x
    rw [varianceProfileMatrix_add_mean S (Matrix.scalar ι z) x,
      varianceProfileMatrix_add_mean S (Matrix.scalar ι w) x, Real.norm_eq_abs]
    exact regularizedLogDet_scalar_add_lipschitz (varianceProfileMatrix S 0 x) z w hη
  have h := norm_integral_le_of_norm_le_const hPoint
  rw [integral_sub hz hw] at h
  simpa only [Real.norm_eq_abs, probReal_univ, mul_one] using! h

theorem circularRegularizedPotential_spatial_lipschitz (P : IndependentProfileSequence) (z w : ℂ)
    {η : ℝ} (hη : 0 < η) :
    |circularRegularizedPotential z η - circularRegularizedPotential w η| ≤ ‖z - w‖ / (2 * η) := by
  have h := ((uniform_reference_expected_potential_tendsto P z hη).sub
    (uniform_reference_expected_potential_tendsto P w hη)).abs
  apply le_of_tendsto h
  apply Eventually.of_forall
  intro n
  haveI := P.nonempty n
  exact original_expected_scalar_add_lipschitz (fun _ => uniformRealEntryLaw) (P.S n) z w hη

theorem regularized_spatial_error_lipschitz (P : IndependentProfileSequence)
    (A : Matrix ι ι ℂ) (z w : ℂ) {η : ℝ} (hη : 0 < η) :
    abs (abs (regularizedLogDet (A - Matrix.scalar ι z) η - circularRegularizedPotential z η) -
      abs (regularizedLogDet (A - Matrix.scalar ι w) η - circularRegularizedPotential w η)) ≤ ‖z - w‖ / η := by
  have hA := regularizedLogDet_scalar_sub_lipschitz A z w hη
  have hF := circularRegularizedPotential_spatial_lipschitz P z w hη
  calc
    _ ≤ |(regularizedLogDet (A - Matrix.scalar ι z) η - circularRegularizedPotential z η) -
      (regularizedLogDet (A - Matrix.scalar ι w) η - circularRegularizedPotential w η)| := abs_abs_sub_abs_le_abs_sub _ _
    _ = |(regularizedLogDet (A - Matrix.scalar ι z) η - regularizedLogDet (A - Matrix.scalar ι w) η) -
      (circularRegularizedPotential z η - circularRegularizedPotential w η)| := by congr 1; ring
    _ ≤ |regularizedLogDet (A - Matrix.scalar ι z) η - regularizedLogDet (A - Matrix.scalar ι w) η| +
      |circularRegularizedPotential z η - circularRegularizedPotential w η| := abs_sub _ _
    _ ≤ ‖z - w‖ / (2 * η) + ‖z - w‖ / (2 * η) := add_le_add hA hF
    _ = _ := by ring

end PeriodicBands
