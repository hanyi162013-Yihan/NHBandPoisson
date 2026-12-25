module

public import PeriodicBands.GreedyLargeMinor

/-! # Measurable minor events and the physical square-root noise scaling -/

@[expose] public section
noncomputable section
open MeasureTheory Matrix
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4000000

theorem hasLargeRowMinor_measurableSet {n k : ℕ} (τ : ℝ) :
    MeasurableSet {A : Matrix (Fin n) (Fin k) ℂ | HasLargeRowMinor τ A} := by
  classical
  simp only [HasLargeRowMinor, Set.setOf_exists]
  apply MeasurableSet.iUnion
  intro c
  by_cases hc : Function.Injective c
  · simp only [hc, true_and]
    have hDet : Continuous (fun A : Matrix (Fin n) (Fin k) ℂ => ‖(A.submatrix c id).det‖) := by
      fun_prop
    exact measurableSet_le measurable_const hDet.measurable
  · simp only [hc, false_and, Set.setOf_false]
    exact MeasurableSet.empty

theorem HasLargeRowMinor.smul {n k : ℕ} {τ : ℝ} {A : Matrix (Fin n) (Fin k) ℂ}
    (h : HasLargeRowMinor τ A) (s : ℂ) : HasLargeRowMinor (‖s‖ * τ) (s • A) := by
  obtain ⟨c, hc, hDet⟩ := h
  refine ⟨c, hc, ?_⟩
  change (‖s‖ * τ) ^ k ≤ ‖(s • A.submatrix c id).det‖
  rw [Matrix.det_smul, norm_mul, norm_pow, Fintype.card_fin, mul_pow]
  exact mul_le_mul_of_nonneg_left hDet (by positivity)

theorem HasLargeRowMinor.sqrt_scaled {n k : ℕ} {τ : ℝ} {A : Matrix (Fin n) (Fin k) ℂ}
    (h : HasLargeRowMinor τ A) {w : ℝ} (hw : 0 < w) :
    HasLargeRowMinor (τ / Real.sqrt w) (((Real.sqrt w)⁻¹ : ℝ) • A) := by
  have h' := h.smul (((Real.sqrt w)⁻¹ : ℝ) : ℂ)
  have hNorm : ‖(((Real.sqrt w)⁻¹ : ℝ) : ℂ)‖ = (Real.sqrt w)⁻¹ := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg w))]
  rw [hNorm, mul_comm, ← div_eq_mul_inv] at h'
  convert h' using 1

end PeriodicBands
