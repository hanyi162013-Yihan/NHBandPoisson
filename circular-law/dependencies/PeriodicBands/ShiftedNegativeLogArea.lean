module

public import PeriodicBands.MatrixRegularizationGap
public import EllipticLaw.Appendix.NegativeLogDetPotential

/-! # Monicity pays the unnormalized negative determinant logarithm of an exterior shift -/

@[expose] public section
noncomputable section
open Matrix MeasureTheory EllipticLaw
open scoped ENNReal
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 5000000

theorem shifted_matrix_log_norm_eq_normalized {m : ℕ} (hm : 0 < m)
    (E : Matrix (Fin m) (Fin m) ℂ) (z : ℂ) :
    Real.log ‖(E - Matrix.scalar (Fin m) z).det‖ = (m : ℝ) * normalizedLogDet E z := by
  rw [norm_det_matrix_minus_shift]
  unfold normalizedLogDet
  simp only [Fintype.card_fin]
  field_simp

theorem shifted_matrix_negative_log_eq_normalized {m : ℕ} (hm : 0 < m)
    (E : Matrix (Fin m) (Fin m) ℂ) (z : ℂ) :
    max 0 (-Real.log ‖(E - Matrix.scalar (Fin m) z).det‖) =
      (m : ℝ) * max 0 (-normalizedLogDet E z) := by
  rw [shifted_matrix_log_norm_eq_normalized hm]
  have hM : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  by_cases hu : 0 ≤ normalizedLogDet E z
  · rw [max_eq_left (by nlinarith : -((m : ℝ) * normalizedLogDet E z) ≤ 0),
      max_eq_left (by linarith : -normalizedLogDet E z ≤ 0), mul_zero]
  · rw [max_eq_right (by nlinarith : 0 ≤ -((m : ℝ) * normalizedLogDet E z)),
      max_eq_right (by linarith : 0 ≤ -normalizedLogDet E z)]
    ring

theorem shifted_matrix_negative_log_area_bound {m : ℕ} (hm : 0 < m)
    (E : Matrix (Fin m) (Fin m) ℂ) (s : Set ℂ) (hs : volume s ≠ ∞) :
    IntegrableOn (fun z => max 0 (-Real.log ‖(E - Matrix.scalar (Fin m) z).det‖)) s ∧
      (∫ z in s, max 0 (-Real.log ‖(E - Matrix.scalar (Fin m) z).det‖)) ≤
        (m : ℝ) * Real.sqrt (2 * Real.pi * volume.real s) := by
  letI : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm
  have h := negative_normalizedLogDet_local_integral_bound E s hs
  have hRoot : (∫ z in s, max 0 (-normalizedLogDet E z)) ≤ Real.sqrt (2 * Real.pi * volume.real s) := by
    apply (Real.le_sqrt (integral_nonneg (fun _ => le_max_left _ _)) (by positivity)).mpr
    exact h.2
  simp_rw [shifted_matrix_negative_log_eq_normalized hm]
  refine ⟨h.1.const_mul m, ?_⟩
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left hRoot (Nat.cast_nonneg m)

theorem shifted_matrix_isUnit_ae {m : ℕ} (E : Matrix (Fin m) (Fin m) ℂ) (s : Set ℂ) :
    ∀ᵐ z ∂volume.restrict s, IsUnit (E - Matrix.scalar (Fin m) z) := by
  filter_upwards [ae_restrict_of_ae (ae_characteristicDeterminant_ne_zero E)] with z hz
  apply (Matrix.isUnit_iff_isUnit_det _).mpr
  apply isUnit_iff_ne_zero.mpr
  apply norm_ne_zero_iff.mp
  rw [norm_det_matrix_minus_shift]
  exact norm_ne_zero_iff.mpr hz

end PeriodicBands
