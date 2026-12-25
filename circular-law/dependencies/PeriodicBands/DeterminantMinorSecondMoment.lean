module

public import PeriodicBands.WeightedPartialRows
public import PeriodicBands.MinorPermanentWeights

/-! # Lemma C.9: exact permanent-weighted complementary-minor formula

The row-choice coefficient sum is regrouped first by selected rows, then
by image columns, and finally by their bijections. These bijection weights
are the permanent of the actual variance submatrix.
-/

@[expose] public section
noncomputable section
open MeasureTheory
open scoped BigOperators
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4000000

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [LinearOrder ι]

def deformedDeterminantSecondMoment (V : Matrix ι ι ℝ) (D : Matrix ι ι ℂ) : ℝ :=
  ∑ I : Finset ι, ∑ J : Set.powersetCard ι I.card,
    (selectedVarianceMatrix V I J).permanent * ‖complementaryRowMinor D I J‖ ^ 2

theorem row_choice_energy_eq_permanent_minor_sum (K D : Matrix ι ι ℂ) :
    determinantRowChoiceEnergy K D =
      deformedDeterminantSecondMoment (fun i j => ‖K i j‖ ^ 2) D := by
  classical
  rw [row_choice_energy_sum_embeddings]
  unfold deformedDeterminantSecondMoment
  apply Finset.sum_congr rfl
  intro I _
  rw [← Equiv.sum_comp (rowEmbeddingImageEquiv I)]
  have hTerm (z : Σ J : Set.powersetCard ι I.card, (I ≃ J.val)) :
      (∏ i : I, ‖K i (rowEmbeddingImageEquiv I z i)‖ ^ 2) *
        ‖(partialComplementMatrix D I (rowEmbeddingImageEquiv I z)).det‖ ^ 2 =
      (∏ i : I, ‖K i (z.2 i)‖ ^ 2) * ‖complementaryRowMinor D I z.1‖ ^ 2 := by
    rw [partial_complement_determinant_norm]
    change (∏ i : I, ‖K i (rowEmbeddingOfBijection I z.1 z.2 i)‖ ^ 2) *
      ‖complementaryRowMinor D I (rowEmbeddingRangeSet I (rowEmbeddingOfBijection I z.1 z.2))‖ ^ 2 = _
    rw [complementary_row_minor_range_of_bijection]
    rfl
  simp_rw [hTerm]
  rw [Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro J _
  rw [selected_variance_permanent_eq_bijection_sum, Finset.sum_mul]

theorem original_deformed_determinant_second_moment_minors (laws : ι → ι → RealEntryLaw)
    (K D : Matrix ι ι ℂ) :
    (∫ x : ι → ι → ℝ, ‖Matrix.det (fun i j => K i j * (x i j : ℂ) + D i j)‖ ^ 2
      ∂Measure.pi (fun i => Measure.pi (fun j => (laws i j).law))) =
      deformedDeterminantSecondMoment (fun i j => ‖K i j‖ ^ 2) D := by
  rw [original_deformed_determinant_second_moment, row_choice_energy_eq_permanent_minor_sum]

theorem original_noise_determinant_second_moment_minors {w : ℕ}
    (laws : Fin w → Fin w → RealEntryLaw) (θ : Fin w → Fin w → ℝ)
    (D : Matrix (Fin w) (Fin w) ℂ) :
    (∫ x, ‖(originalRectangularNoise θ x + D).det‖ ^ 2
      ∂Measure.pi (fun i => Measure.pi (fun j => (laws i j).law))) =
      deformedDeterminantSecondMoment (fun i j => θ i j ^ 2 / w) D := by
  rw [original_noise_determinant_second_moment, row_choice_energy_eq_permanent_minor_sum]
  congr 1
  ext i j
  simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs, div_pow,
    Real.sq_sqrt (Nat.cast_nonneg w)]

end PeriodicBands
