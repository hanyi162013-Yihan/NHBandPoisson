module

public import PeriodicBands.ComplexLindebergTruncatedMoment

/-! # C.33: summing the truncated remainders over arbitrary law patterns

Total replaced variance at most V*N and maximal variance at most epsilon
give one finite-family remainder budget. Its vanishing uses only the original
second moments, irrespective of the number of entries or their law pattern.
-/

@[expose] public section
noncomputable section
open EllipticLaw.Section4
open MeasureTheory Filter
open scoped BigOperators
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4000000

theorem complex_lindebergSquare_mono_scale {t u : ℝ} (ht : 0 ≤ t) (htu : t ≤ u) (x : ℂ) :
    complexLindebergSquare t x ≤ complexLindebergSquare u x := by
  unfold complexLindebergSquare
  rw [abs_of_nonneg ht, abs_of_nonneg (ht.trans htu)]
  exact mul_le_mul_of_nonneg_left
    (min_le_min le_rfl (mul_le_mul_of_nonneg_right htu (norm_nonneg x))) (sq_nonneg ‖x‖)

theorem complex_lindebergMoment_mono_scale (L : CenteredUnitLaw) {t u : ℝ} (ht : 0 ≤ t) (htu : t ≤ u) :
    complexLindebergMoment L t ≤ complexLindebergMoment L u :=
  integral_mono (complex_lindebergSquare_integrable L t) (complex_lindebergSquare_integrable L u)
    (complex_lindebergSquare_mono_scale ht htu)

theorem complex_finite_pattern_lindeberg_variance_budget
    {F I : Type*} [Fintype F] [Fintype I] (laws : F → CenteredUnitLaw) (tags : I → F)
    (s : I → ℝ) (hs : ∀ i, 0 ≤ s i) {ε η N V : ℝ}
    (hMax : ∀ i, s i ≤ ε) (hη : 0 < η) (hN : 0 < N) (hTotal : (∑ i, s i) ≤ V * N) :
    (∑ i, (s i / (N * η ^ 2)) * complexLindebergMoment (laws (tags i)) (Real.sqrt (s i) / η)) ≤
      (V / η ^ 2) * complexFamilyLindebergBudget laws (Real.sqrt ε / η) := by
  have hPoint (i : I) : complexLindebergMoment (laws (tags i)) (Real.sqrt (s i) / η) ≤
      complexFamilyLindebergBudget laws (Real.sqrt ε / η) :=
    (complex_lindebergMoment_mono_scale _ (div_nonneg (Real.sqrt_nonneg _) hη.le)
      (div_le_div_of_nonneg_right (Real.sqrt_le_sqrt (hMax i)) hη.le)).trans
        (complex_lindebergMoment_le_family laws (tags i) _)
  calc
    _ ≤ ∑ i, (s i / (N * η ^ 2)) * complexFamilyLindebergBudget laws (Real.sqrt ε / η) := by
      exact Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hPoint i)
        (div_nonneg (hs i) (mul_nonneg hN.le (sq_nonneg η))))
    _ = ((∑ i, s i) / (N * η ^ 2)) * complexFamilyLindebergBudget laws (Real.sqrt ε / η) := by
      rw [← Finset.sum_mul, Finset.sum_div]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (complex_familyLindebergBudget_nonneg laws _)
      rw [← div_div]
      exact div_le_div_of_nonneg_right ((div_le_iff₀ hN).mpr hTotal) (sq_nonneg η)

theorem complex_C32_scalar_remainder_integrable (L : CenteredUnitLaw) {s η N : ℝ}
    (hs : 0 ≤ s) (hη : 0 < η) :
    Integrable (fun x => (s * ‖x‖ ^ 2 / (N * η ^ 2)) * min 1 (Real.sqrt s * ‖x‖ / η)) L.law := by
  have hi := (complex_lindebergSquare_integrable L (Real.sqrt s / η)).const_mul (s / (N * η ^ 2))
  apply hi.congr
  apply ae_of_all
  intro x
  simp only [complexLindebergSquare, abs_of_nonneg (div_nonneg (Real.sqrt_nonneg s) hη.le)]
  rw [show Real.sqrt s / η * ‖x‖ = Real.sqrt s * ‖x‖ / η by ring]
  ring

theorem complex_C32_scalar_remainder_expectation (L : CenteredUnitLaw) {s η N : ℝ}
    (hs : 0 ≤ s) (hη : 0 < η) :
    (∫ x, (s * ‖x‖ ^ 2 / (N * η ^ 2)) * min 1 (Real.sqrt s * ‖x‖ / η) ∂L.law) =
      (s / (N * η ^ 2)) * complexLindebergMoment L (Real.sqrt s / η) := by
  unfold complexLindebergMoment
  rw [← integral_const_mul]
  apply integral_congr_ae
  apply ae_of_all
  intro x
  simp only [complexLindebergSquare, complexLindebergMoment,
    abs_of_nonneg (div_nonneg (Real.sqrt_nonneg s) hη.le)]
  rw [show Real.sqrt s / η * ‖x‖ = Real.sqrt s * ‖x‖ / η by ring]
  ring

end PeriodicBands
