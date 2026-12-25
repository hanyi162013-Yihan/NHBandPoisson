module

public import PeriodicBands.ComplexProfileAreaIntegrability
public import PeriodicBands.ComplexFiniteFamilyReplacement
public import PeriodicBands.ComplexProfileShift

/-! # Covariance-matching Gaussian replacement of area-integrated regularized expected logarithms -/

@[expose] public section
noncomputable section
open Matrix MeasureTheory Filter EllipticLaw EllipticLaw.Section4
open scoped BigOperators ENNReal Matrix.Norms.Elementwise
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4000000

theorem complex_matching_gaussian_regularized_area_comparison
    {M : ℕ} (hM : 0 < M) {F : Type*} [Fintype F] (laws : F → CenteredUnitLaw)
    (tags : Fin M × Fin M → F) (S : Matrix (Fin M) (Fin M) ℝ) (hS : ∀ i j, 0 ≤ S i j)
    {ε V : ℝ} (hMax : ∀ i j, S i j ≤ ε) (hTotal : (∑ i, ∑ j, S i j) ≤ V * M)
    (s : Set ℂ) (hs : volume s ≠ ∞) (hz2 : IntegrableOn (fun z : ℂ => ‖z‖ ^ 2) s)
    {η : ℝ} (hη : 0 < η) :
    |(∫ q : (Fin M × Fin M → ℂ) × ℂ,
        regularizedLogDet (complexVarianceProfileMatrix S 0 q.1 - Matrix.scalar (Fin M) q.2) η
        ∂(complexFlatEntryMeasure (fun p => matchingComplexGaussianLaw (laws (tags p)))).prod (volume.restrict s)) -
      (∫ q : (Fin M × Fin M → ℂ) × ℂ,
        regularizedLogDet (complexVarianceProfileMatrix S 0 q.1 - Matrix.scalar (Fin M) q.2) η
        ∂(complexFlatEntryMeasure (fun p => laws (tags p))).prod (volume.restrict s))| ≤
      ((4 * V / η ^ 2) * complexFamilyLindebergBudget (complexMatchingGaussianFamily laws)
        (Real.sqrt ε / η)) * volume.real s := by
  letI : Nonempty (Fin M) := Fin.pos_iff_nonempty.mp hM
  letI : IsFiniteMeasure ((volume : Measure ℂ).restrict s) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact lt_top_iff_ne_top.mpr hs⟩
  let f := fun q : (Fin M × Fin M → ℂ) × ℂ =>
    regularizedLogDet (complexVarianceProfileMatrix S 0 q.1 - Matrix.scalar (Fin M) q.2) η
  have hG := complex_profile_regularized_log_area_integrable hM
    (fun p => matchingComplexGaussianLaw (laws (tags p))) S s hs hz2 hη
  have hL := complex_profile_regularized_log_area_integrable hM (fun p => laws (tags p)) S s hs hz2 hη
  have hIntG := hG.integral_prod_right
  have hIntL := hL.integral_prod_right
  rw [integral_prod_symm f hG, integral_prod_symm f hL, ← integral_sub hIntG hIntL]
  have hBound : ∀ z : ℂ,
      |(∫ x, f (x, z) ∂complexFlatEntryMeasure (fun p => matchingComplexGaussianLaw (laws (tags p)))) -
        (∫ x, f (x, z) ∂complexFlatEntryMeasure (fun p => laws (tags p)))| ≤
      (4 * V / η ^ 2) * complexFamilyLindebergBudget (complexMatchingGaussianFamily laws) (Real.sqrt ε / η) := by
    intro z
    simpa only [f, complexVarianceProfileMatrix_negative_shift, Fintype.card_fin] using
      complex_matching_gaussian_regularized_comparison laws tags S hS (Matrix.scalar (Fin M) (-z)) hη hMax
        (by simpa only [Fintype.card_fin] using hTotal)
  have h := norm_integral_le_of_norm_le_const (μ := volume.restrict s)
    (f := fun z =>
      (∫ x, f (x, z) ∂complexFlatEntryMeasure (fun p => matchingComplexGaussianLaw (laws (tags p)))) -
        (∫ x, f (x, z) ∂complexFlatEntryMeasure (fun p => laws (tags p))))
    (ae_of_all _ (fun z => by simpa only [Real.norm_eq_abs] using hBound z))
  simpa only [Real.norm_eq_abs, Measure.real, Measure.restrict_apply_univ] using h

theorem complex_matching_gaussian_regularized_area_comparison_limit
    (P : IndependentProfileSequence) {F : Type*} [Fintype F] (laws : F → CenteredUnitLaw)
    (tags : (n : ℕ) → Fin (P.size n) × Fin (P.size n) → F)
    (s : Set ℂ) (hs : volume s ≠ ∞) (hz2 : IntegrableOn (fun z : ℂ => ‖z‖ ^ 2) s)
    {η : ℝ} (hη : 0 < η) :
    Tendsto (fun n =>
      |(∫ q : (Fin (P.size n) × Fin (P.size n) → ℂ) × ℂ,
          regularizedLogDet (complexVarianceProfileMatrix (P.S n) 0 q.1 - Matrix.scalar (Fin (P.size n)) q.2) η
          ∂(complexFlatEntryMeasure (fun p => matchingComplexGaussianLaw (laws (tags n p)))).prod (volume.restrict s)) -
        (∫ q : (Fin (P.size n) × Fin (P.size n) → ℂ) × ℂ,
          regularizedLogDet (complexVarianceProfileMatrix (P.S n) 0 q.1 - Matrix.scalar (Fin (P.size n)) q.2) η
          ∂(complexFlatEntryMeasure (fun p => laws (tags n p))).prod (volume.restrict s))|) atTop (nhds 0) := by
  have hRate := (complex_finite_family_C33_remainder_tendsto_zero
    (complexMatchingGaussianFamily laws) hη 4).comp P.vanishing
  have hArea := hRate.mul_const (volume.real s)
  apply squeeze_zero (fun _ => abs_nonneg _) (fun n => ?_)
    (by simpa only [zero_mul] using hArea)
  have hTotal : (∑ i, ∑ j, P.S n i j) ≤ (1 : ℝ) * P.size n := by simp [P.row_sum]
  simpa only [mul_one, Function.comp_def] using complex_matching_gaussian_regularized_area_comparison (P.positive n)
    laws (tags n) (P.S n) (P.nonneg n) (P.entry_le n) hTotal s hs hz2 hη

end PeriodicBands
