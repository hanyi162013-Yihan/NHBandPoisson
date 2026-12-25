module

public import PeriodicBands.StandardGaussianAffineFourth
public import PeriodicBands.GaussianShiftFourthRatio
public import PeriodicBands.ExceptionalRowFourthExpansion

/-! # All moment hypotheses of the determinant cycle expansion hold for the literal Gaussian affine entries with one arbitrary shifted column per row -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory EllipticLaw EllipticLaw.Section4
open scoped ComplexConjugate
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2800000

theorem gaussian_shift_fourth_ratio_numerator {v a : ℝ} (hv : 0 ≤ v) (ha : 0 ≤ a) :
    gaussianShiftFourthRatio v a * (v + a) ^ 2 = a ^ 2 + 6 * a * v + 3 * v ^ 2 := by
  have h := gaussian_shift_fourth_ratio_excess hv ha
  nlinarith

theorem standard_gaussian_exceptional_row_fourth_controls {ι : Type*} [Fintype ι] [DecidableEq ι]
    (diag : ι) (b c : ι → ℂ) (hOff : ∀ j, j ≠ diag → b j = 0) :
    RowFourthControls (fun _ : ι => standardGaussianRealEntryLaw.complexLaw)
      (fun j u => b j + c j * u) diag
      (fun j => ‖b j‖ ^ 2 + ‖c j‖ ^ 2)
      (fun j => gaussianShiftFourthRatio (‖c j‖ ^ 2) (‖b j‖ ^ 2)) := by
  let L := standardGaussianRealEntryLaw.toCenteredUnitLaw
  refine ⟨fun j => add_nonneg (sq_nonneg _) (sq_nonneg _),
    fun j => zero_le_one.trans (gaussian_shift_fourth_ratio_lower (sq_nonneg _) (sq_nonneg _)), ?_, ?_, ?_, ?_⟩
  · intro j a d
    exact standard_gaussian_complex_affine_mixed_integrable (b j) (c j) a d
  · intro j hji a d had
    rw [hOff j hji]
    simp only [zero_add]
    exact centered_third_scaled_mixed_zero L standard_gaussian_complex_third_mixed_zero (c j) a d had
  · intro j a d had
    have h := standard_gaussian_complex_affine_mixed_norm_bound (b j) (c j) a d
    rw [had] at h
    have hMean : (∫ u : ℂ, ‖b j + c j * u‖ ^ 2 ∂standardGaussianRealEntryLaw.complexLaw) =
        ‖b j‖ ^ 2 + ‖c j‖ ^ 2 := L.affine_secondMoment (b j) (c j)
    exact h.trans_eq hMean
  · intro j a d had
    have h := standard_gaussian_complex_affine_mixed_norm_bound (b j) (c j) a d
    rw [had] at h
    apply (h.trans (standard_gaussian_complex_affine_fourth_bound (b j) (c j))).trans_eq
    have hNum := gaussian_shift_fourth_ratio_numerator (sq_nonneg ‖c j‖) (sq_nonneg ‖b j‖)
    rw [add_comm] at hNum
    nlinarith

end PeriodicBands
