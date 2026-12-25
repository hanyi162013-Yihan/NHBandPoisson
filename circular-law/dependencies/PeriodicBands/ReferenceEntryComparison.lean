module

public import PeriodicBands.OriginalGaussianMeanConcentration
public import PeriodicBands.UniformRealReference

/-! # Comparison with any one fixed real reference law, uniformly in dimension -/

@[expose] public section
noncomputable section
open Matrix MeasureTheory Filter
open scoped BigOperators Matrix.Norms.Elementwise
namespace PeriodicBands
open EllipticLaw
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

def withReferenceEntryFamily {F : Type*} (laws : F → RealEntryLaw) (L : RealEntryLaw) : F ⊕ Unit → RealEntryLaw :=
  Sum.elim laws (fun _ => L)

theorem withReferenceEntryFamily_original {F : Type*} (laws : F → RealEntryLaw) (L : RealEntryLaw) (f : F) :
    withReferenceEntryFamily laws L (Sum.inl f) = laws f := rfl

theorem withReferenceEntryFamily_reference {F : Type*} (laws : F → RealEntryLaw) (L : RealEntryLaw) :
    withReferenceEntryFamily laws L (Sum.inr ()) = L := rfl

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

theorem finite_family_original_reference_regularized_comparison
    {F : Type*} [Fintype F] (laws : F → RealEntryLaw) (L : RealEntryLaw) (tags : ι × ι → F)
    (S : Matrix ι ι ℝ) (hS : ∀ i j, 0 ≤ S i j) (D : Matrix ι ι ℂ)
    {ε η V : ℝ} (hη : 0 < η) (hMax : ∀ i j, S i j ≤ ε)
    (hTotal : (∑ i, ∑ j, S i j) ≤ V * Fintype.card ι) :
    |(∫ x, regularizedLogDet (varianceProfileMatrix S D x) η ∂originalFlatEntryMeasure (fun _ => L)) -
      (∫ x, regularizedLogDet (varianceProfileMatrix S D x) η ∂originalFlatEntryMeasure (fun p => laws (tags p)))| ≤
        (4 * V / η ^ 2) * familyLindebergBudget (withReferenceEntryFamily laws L) (Real.sqrt ε / η) := by
  simpa only [withReferenceEntryFamily_original, withReferenceEntryFamily_reference] using!
    finite_family_expected_regularized_replacement (withReferenceEntryFamily laws L)
      (fun p => Sum.inl (tags p)) (fun _ => Sum.inr ()) S hS D hη hMax hTotal

def referenceEntryMeanRate {F : Type*} [Fintype F] (laws : F → RealEntryLaw) (L : RealEntryLaw) (η ε : ℝ) : ℝ :=
  Real.sqrt (ε / η ^ 2) + (4 / η ^ 2) * familyLindebergBudget (withReferenceEntryFamily laws L) (Real.sqrt ε / η)

theorem referenceEntryMeanRate_tendsto_zero
    {F : Type*} [Fintype F] (laws : F → RealEntryLaw) (L : RealEntryLaw) {η : ℝ} (hη : 0 < η) :
    Tendsto (referenceEntryMeanRate laws L η) (nhds 0) (nhds 0) := by
  have hFirst : Tendsto (fun ε : ℝ => Real.sqrt (ε / η ^ 2)) (nhds 0) (nhds 0) := by
    simpa using ((tendsto_id : Tendsto (fun ε : ℝ => ε) (nhds 0) (nhds 0)).div_const (η ^ 2)).sqrt
  have hSecond := finite_family_C33_remainder_tendsto_zero (withReferenceEntryFamily laws L) hη 4
  simpa only [referenceEntryMeanRate, zero_add] using! hFirst.add hSecond

theorem finite_family_row_stochastic_reference_mean_deviation
    {F : Type*} [Fintype F] (laws : F → RealEntryLaw) (L : RealEntryLaw) (tags : ι × ι → F)
    (S : Matrix ι ι ℝ) (hS : ∀ i j, 0 ≤ S i j) (hRow : ∀ i, ∑ j, S i j = 1)
    (D : Matrix ι ι ℂ) {ε η : ℝ} (hη : 0 < η) (hMax : ∀ i j, S i j ≤ ε) :
    (∫ x, |regularizedLogDet (varianceProfileMatrix S D x) η -
      ∫ y, regularizedLogDet (varianceProfileMatrix S D y) η ∂originalFlatEntryMeasure (fun _ => L)|
      ∂originalFlatEntryMeasure (fun p => laws (tags p))) ≤ referenceEntryMeanRate laws L η ε := by
  have hTotal : (∑ i, ∑ j, S i j) ≤ 1 * (Fintype.card ι : ℝ) := by simp [hRow]
  have hLp := (memLp_two_iff_integrable_sq
    (((contDiff_regularizedLogDet (ι := ι) 0 hη).continuous.measurable.comp
      (varianceProfileMatrix_measurable S D)).aestronglyMeasurable)).mpr
    (original_regularized_log_square_integrable (fun p => laws (tags p)) S D hη)
  have hTriangle := integral_abs_sub_const_le_centered
    (originalFlatEntryMeasure (fun p => laws (tags p))) (hLp.integrable (by norm_num))
    (∫ y, regularizedLogDet (varianceProfileMatrix S D y) η ∂originalFlatEntryMeasure (fun _ => L))
  have hConcentration := original_regularized_log_mean_deviation (fun p => laws (tags p)) S hS D hη hTotal
  have hCompare := finite_family_original_reference_regularized_comparison laws L tags S hS D hη hMax hTotal
  have hN : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hRoot : Real.sqrt (1 / (η ^ 2 * Fintype.card ι)) ≤ Real.sqrt (ε / η ^ 2) := by
    apply Real.sqrt_le_sqrt
    simpa only [one_div, div_eq_mul_inv, _root_.mul_inv_rev, mul_comm, mul_left_comm, mul_assoc, mul_one] using!
      mul_le_mul_of_nonneg_left (row_stochastic_inverse_dimension_le S hMax hRow) (inv_nonneg.mpr (sq_nonneg η))
  rw [abs_sub_comm] at hCompare
  unfold referenceEntryMeanRate
  simp only [mul_one] at hConcentration hCompare
  exact hTriangle.trans (add_le_add (hConcentration.trans hRoot) hCompare)

theorem integral_abs_sub_const_le_intermediate {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {f : Ω → ℝ} (hf : Integrable f μ) (a b : ℝ) :
    (∫ x, |f x - a| ∂μ) ≤ (∫ x, |f x - b| ∂μ) + |b - a| := by
  have ha : Integrable (fun x => |f x - a|) μ := (hf.sub (integrable_const _)).abs
  have hb : Integrable (fun x => |f x - b|) μ := (hf.sub (integrable_const _)).abs
  calc
    _ ≤ ∫ x, |f x - b| + |b - a| ∂μ :=
      integral_mono ha (hb.add (integrable_const _)) (fun x => abs_sub_le _ _ _)
    _ = _ := by rw [integral_add hb (integrable_const _)]; simp

end PeriodicBands
