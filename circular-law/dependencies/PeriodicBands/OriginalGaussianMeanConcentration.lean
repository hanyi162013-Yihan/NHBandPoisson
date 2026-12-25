module

public import PeriodicBands.FiniteFamilyGaussianReplacement
public import PeriodicBands.OriginalRegularizedConcentration

/-! # Original matrices concentrate around the actual Gaussian expected logarithm

This is a quantitative conclusion about the original independent finite-variance
entries. Identifying the deterministic Gaussian mean is a separate remaining step.
-/

@[expose] public section
noncomputable section
open Matrix MeasureTheory Filter
open scoped BigOperators Matrix.Norms.Elementwise
namespace PeriodicBands
open EllipticLaw
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 6000000

theorem integral_abs_sub_const_le_centered {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {f : Ω → ℝ} (hf : Integrable f μ) (a : ℝ) :
    (∫ x, |f x - a| ∂μ) ≤ (∫ x, |f x - ∫ y, f y ∂μ| ∂μ) + |(∫ y, f y ∂μ) - a| := by
  have hc : Integrable (fun x => |f x - ∫ y, f y ∂μ|) μ :=
    (hf.sub (integrable_const (∫ y, f y ∂μ))).abs
  have ha := (hf.sub (integrable_const a)).abs
  calc
    _ ≤ ∫ x, |f x - ∫ y, f y ∂μ| + |(∫ y, f y ∂μ) - a| ∂μ :=
      integral_mono ha (hc.add (integrable_const _)) (fun x => abs_sub_le _ _ _)
    _ = _ := by rw [integral_add hc (integrable_const _)]; simp

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

theorem finite_family_original_gaussian_mean_deviation
    {F : Type*} [Fintype F] (laws : F → RealEntryLaw) (tags : ι × ι → F)
    (S : Matrix ι ι ℝ) (hS : ∀ i j, 0 ≤ S i j) (D : Matrix ι ι ℂ)
    {ε η V : ℝ} (hη : 0 < η) (hMax : ∀ i j, S i j ≤ ε)
    (hTotal : (∑ i, ∑ j, S i j) ≤ V * Fintype.card ι) :
    (∫ x, |regularizedLogDet (varianceProfileMatrix S D x) η -
      ∫ y, regularizedLogDet (varianceProfileMatrix S D y) η
        ∂originalFlatEntryMeasure (fun _ => standardGaussianRealEntryLaw)|
      ∂originalFlatEntryMeasure (fun p => laws (tags p))) ≤
      Real.sqrt (V / (η ^ 2 * Fintype.card ι)) +
        (4 * V / η ^ 2) * familyLindebergBudget (withGaussianEntryFamily laws) (Real.sqrt ε / η) := by
  have hLp := (memLp_two_iff_integrable_sq
    (((contDiff_regularizedLogDet (ι := ι) 0 hη).continuous.measurable.comp
      (varianceProfileMatrix_measurable S D)).aestronglyMeasurable)).mpr
    (original_regularized_log_square_integrable (fun p => laws (tags p)) S D hη)
  have hTriangle := integral_abs_sub_const_le_centered
    (originalFlatEntryMeasure (fun p => laws (tags p))) (hLp.integrable (by norm_num))
    (∫ y, regularizedLogDet (varianceProfileMatrix S D y) η
      ∂originalFlatEntryMeasure (fun _ => standardGaussianRealEntryLaw))
  apply hTriangle.trans
  apply add_le_add (original_regularized_log_mean_deviation (fun p => laws (tags p)) S hS D hη hTotal)
  rw [abs_sub_comm]
  exact finite_family_original_gaussian_regularized_comparison laws tags S hS D hη hMax hTotal

theorem row_stochastic_dimension_lower_bound
    (S : Matrix ι ι ℝ) {ε : ℝ} (hMax : ∀ i j, S i j ≤ ε)
    (hRow : ∀ i, ∑ j, S i j = 1) : 1 ≤ (Fintype.card ι : ℝ) * ε := by
  let i : ι := Classical.arbitrary ι
  calc
    1 = ∑ j, S i j := (hRow i).symm
    _ ≤ ∑ _j : ι, ε := Finset.sum_le_sum (fun j _ => hMax i j)
    _ = _ := by simp

theorem row_stochastic_inverse_dimension_le
    (S : Matrix ι ι ℝ) {ε : ℝ} (hMax : ∀ i j, S i j ≤ ε)
    (hRow : ∀ i, ∑ j, S i j = 1) : 1 / (Fintype.card ι : ℝ) ≤ ε := by
  have hN : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  exact (div_le_iff₀ hN).mpr (by simpa only [mul_comm] using row_stochastic_dimension_lower_bound S hMax hRow)

theorem finite_family_row_stochastic_gaussian_mean_deviation
    {F : Type*} [Fintype F] (laws : F → RealEntryLaw) (tags : ι × ι → F)
    (S : Matrix ι ι ℝ) (hS : ∀ i j, 0 ≤ S i j) (hRow : ∀ i, ∑ j, S i j = 1)
    (D : Matrix ι ι ℂ) {ε η : ℝ} (hη : 0 < η) (hMax : ∀ i j, S i j ≤ ε) :
    (∫ x, |regularizedLogDet (varianceProfileMatrix S D x) η -
      ∫ y, regularizedLogDet (varianceProfileMatrix S D y) η
        ∂originalFlatEntryMeasure (fun _ => standardGaussianRealEntryLaw)|
      ∂originalFlatEntryMeasure (fun p => laws (tags p))) ≤
      Real.sqrt (ε / η ^ 2) +
        (4 / η ^ 2) * familyLindebergBudget (withGaussianEntryFamily laws) (Real.sqrt ε / η) := by
  have hTotal : (∑ i, ∑ j, S i j) ≤ 1 * (Fintype.card ι : ℝ) := by simp [hRow]
  have h := finite_family_original_gaussian_mean_deviation laws tags S hS D hη hMax hTotal
  apply h.trans
  apply add_le_add
  · apply Real.sqrt_le_sqrt
    simpa only [one_div, div_eq_mul_inv, _root_.mul_inv_rev, mul_comm, mul_left_comm, mul_assoc, mul_one] using!
      mul_le_mul_of_nonneg_left (row_stochastic_inverse_dimension_le S hMax hRow)
        (inv_nonneg.mpr (sq_nonneg η))
  · simp

theorem original_gaussian_uniform_mean_rate_tendsto_zero
    {F : Type*} [Fintype F] (laws : F → RealEntryLaw) {η : ℝ} (hη : 0 < η) :
    Tendsto (fun ε : ℝ => Real.sqrt (ε / η ^ 2) +
      (4 / η ^ 2) * familyLindebergBudget (withGaussianEntryFamily laws) (Real.sqrt ε / η))
      (nhds 0) (nhds 0) := by
  have hFirst : Tendsto (fun ε : ℝ => Real.sqrt (ε / η ^ 2)) (nhds 0) (nhds 0) := by
    simpa using ((tendsto_id : Tendsto (fun ε : ℝ => ε) (nhds 0) (nhds 0)).div_const (η ^ 2)).sqrt
  have hSecond := finite_family_C33_remainder_tendsto_zero (withGaussianEntryFamily laws) hη 4
  simpa only [zero_add] using hFirst.add hSecond

end PeriodicBands
