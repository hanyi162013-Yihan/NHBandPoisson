module

public import PeriodicBands.DeterminantMinorSecondMoment
public import PeriodicBands.ComplementaryMinorEnergy
public import PeriodicBands.DenseMinorPermanentBounds

/-! # Lemma C.9: the original second-moment scale is graph volume up to O(w)

Both bounds use the exact complementary-minor formula. The constants are
explicit functions only of the positive lower and upper weight bounds;
neither the entry-law pattern nor the deformation enters them.
-/

@[expose] public section
noncomputable section
open MeasureTheory
open scoped BigOperators
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4000000

theorem dense_second_moment_gram_bounds {ell L : ℝ} (hell : 0 < ell) (hL : 0 < L)
    {w : ℕ} (hw : 0 < w) (θ : Fin w → Fin w → ℝ)
    (hθ : ∀ i j, θ i j ∈ Set.Icc ell L) (D : Matrix (Fin w) (Fin w) ℂ) :
    Real.exp (-denseMomentWeightCost ell L * w) * BernoulliLinearAlgebra.gramEnergy D ≤
        deformedDeterminantSecondMoment (fun i j => θ i j ^ 2 / w) D ∧
      deformedDeterminantSecondMoment (fun i j => θ i j ^ 2 / w) D ≤
        Real.exp (denseMomentWeightCost ell L * w) * BernoulliLinearAlgebra.gramEnergy D := by
  classical
  rw [← complementary_minor_energy_eq_gramEnergy]
  unfold deformedDeterminantSecondMoment
  constructor
  · simp_rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro I _
    apply Finset.sum_le_sum
    intro J _
    exact mul_le_mul_of_nonneg_right
      (selected_noise_permanent_exponential_bounds hell hL hw θ hθ I J).1 (sq_nonneg _)
  · simp_rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro I _
    apply Finset.sum_le_sum
    intro J _
    exact mul_le_mul_of_nonneg_right
      (selected_noise_permanent_exponential_bounds hell hL hw θ hθ I J).2 (sq_nonneg _)

theorem dense_second_moment_pos {ell L : ℝ} (hell : 0 < ell) (hL : 0 < L)
    {w : ℕ} (hw : 0 < w) (θ : Fin w → Fin w → ℝ)
    (hθ : ∀ i j, θ i j ∈ Set.Icc ell L) (D : Matrix (Fin w) (Fin w) ℂ) :
    0 < deformedDeterminantSecondMoment (fun i j => θ i j ^ 2 / w) D :=
  lt_of_lt_of_le (mul_pos (Real.exp_pos _) (BernoulliLinearAlgebra.gramEnergy_pos D))
    (dense_second_moment_gram_bounds hell hL hw θ hθ D).1

theorem dense_second_moment_log_scale {ell L : ℝ} (hell : 0 < ell) (hL : 0 < L)
    {w : ℕ} (hw : 0 < w) (θ : Fin w → Fin w → ℝ)
    (hθ : ∀ i j, θ i j ∈ Set.Icc ell L) (D : Matrix (Fin w) (Fin w) ℂ) :
    |Real.log (deformedDeterminantSecondMoment (fun i j => θ i j ^ 2 / w) D) / 2 - graphLogVolume D| ≤
      denseMomentWeightCost ell L / 2 * w := by
  have hM := dense_second_moment_pos hell hL hw θ hθ D
  have hG := BernoulliLinearAlgebra.gramEnergy_pos D
  have hBounds := dense_second_moment_gram_bounds hell hL hw θ hθ D
  have hLower := Real.log_le_log (mul_pos (Real.exp_pos _) hG) hBounds.1
  have hUpper := Real.log_le_log hM hBounds.2
  rw [Real.log_mul (Real.exp_ne_zero _) hG.ne', Real.log_exp] at hLower hUpper
  rw [graphLogVolume_eq_half_log_gramEnergy, abs_le]
  constructor <;> linarith

theorem original_noise_second_moment_graph_scale {ell L : ℝ} (hell : 0 < ell) (hL : 0 < L)
    {w : ℕ} (hw : 0 < w) (laws : Fin w → Fin w → RealEntryLaw) (θ : Fin w → Fin w → ℝ)
    (hθ : ∀ i j, θ i j ∈ Set.Icc ell L) (D : Matrix (Fin w) (Fin w) ℂ) :
    |Real.log (∫ x, ‖(originalRectangularNoise θ x + D).det‖ ^ 2
      ∂Measure.pi (fun i => Measure.pi (fun j => (laws i j).law))) / 2 - graphLogVolume D| ≤
      denseMomentWeightCost ell L / 2 * w := by
  rw [original_noise_determinant_second_moment_minors]
  exact dense_second_moment_log_scale hell hL hw θ hθ D

end PeriodicBands
