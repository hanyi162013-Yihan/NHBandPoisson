module

public import PeriodicBands.OriginalRegularizedVariance

/-! # Mean and probability concentration at fixed regularization, C.12

The deterministic mean is arbitrary. All original entries may have different
centered unit-variance laws, with no family, density, or higher-moment bound.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Matrix.Norms.Elementwise
namespace PeriodicBands
open EllipticLaw
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 6000000

theorem integral_abs_centered_le_sqrt_variance {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {F : Ω → ℝ} (hF : MemLp F 2 μ) :
    (∫ x, |F x - ∫ y, F y ∂μ| ∂μ) ≤ Real.sqrt (variance F μ) := by
  have hLp := hF.sub (memLp_const (∫ y, F y ∂μ))
  have hInt := hLp.integrable (by norm_num)
  have hSq := (memLp_two_iff_integrable_sq hLp.aestronglyMeasurable).mp hLp
  change Integrable (fun x => (F x - ∫ y, F y ∂μ) ^ 2) μ at hSq
  have hAbsSq : Integrable (fun x => |F x - ∫ y, F y ∂μ| ^ 2) μ := by simpa only [sq_abs] using hSq
  have h := integral_sq_le_integral_square hInt.abs hAbsSq
  change (∫ x, |F x - ∫ y, F y ∂μ| ∂μ) ^ 2 ≤ ∫ x, |F x - ∫ y, F y ∂μ| ^ 2 ∂μ at h
  simp only [sq_abs] at h
  rw [← variance_eq_integral hF.aemeasurable] at h
  exact (Real.le_sqrt (integral_nonneg (fun x => abs_nonneg _)) (variance_nonneg _ _)).mpr h

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

theorem original_regularized_log_mean_deviation
    (laws : ι × ι → RealEntryLaw) (S : Matrix ι ι ℝ) (hS : ∀ i j, 0 ≤ S i j)
    (D : Matrix ι ι ℂ) {η V : ℝ} (hη : 0 < η)
    (hTotal : (∑ i, ∑ j, S i j) ≤ V * Fintype.card ι) :
    (∫ x, |regularizedLogDet (varianceProfileMatrix S D x) η -
      ∫ y, regularizedLogDet (varianceProfileMatrix S D y) η ∂originalFlatEntryMeasure laws|
      ∂originalFlatEntryMeasure laws) ≤ Real.sqrt (V / (η ^ 2 * Fintype.card ι)) := by
  have hMeas := (contDiff_regularizedLogDet (ι := ι) 0 hη).continuous.measurable.comp
    (varianceProfileMatrix_measurable S D)
  have hLp := (memLp_two_iff_integrable_sq hMeas.aestronglyMeasurable).mpr
    (original_regularized_log_square_integrable laws S D hη)
  exact (integral_abs_centered_le_sqrt_variance _ hLp).trans
    (Real.sqrt_le_sqrt (original_regularized_log_variance_total_variance laws S hS D hη hTotal))

theorem original_regularized_log_deviation_probability
    (laws : ι × ι → RealEntryLaw) (S : Matrix ι ι ℝ) (hS : ∀ i j, 0 ≤ S i j)
    (D : Matrix ι ι ℂ) {η V t : ℝ} (hη : 0 < η) (hV : 0 ≤ V) (ht : 0 < t)
    (hTotal : (∑ i, ∑ j, S i j) ≤ V * Fintype.card ι) :
    (originalFlatEntryMeasure laws).real {x | t ≤ |regularizedLogDet (varianceProfileMatrix S D x) η -
      ∫ y, regularizedLogDet (varianceProfileMatrix S D y) η ∂originalFlatEntryMeasure laws|} ≤
        min 1 (V / (η ^ 2 * Fintype.card ι * t ^ 2)) := by
  have hMeas := (contDiff_regularizedLogDet (ι := ι) 0 hη).continuous.measurable.comp
    (varianceProfileMatrix_measurable S D)
  have hLp := (memLp_two_iff_integrable_sq hMeas.aestronglyMeasurable).mpr
    (original_regularized_log_square_integrable laws S D hη)
  have hCheb := meas_ge_le_variance_div_sq hLp ht
  have hVar := original_regularized_log_variance_total_variance laws S hS D hη hTotal
  have hBound := hCheb.trans (ENNReal.ofReal_le_ofReal
    (div_le_div_of_nonneg_right hVar (sq_nonneg t)))
  have hReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hBound
  rw [ENNReal.toReal_ofReal (div_nonneg (div_nonneg hV (by positivity)) (sq_nonneg t))] at hReal
  apply le_min (measureReal_le_one (μ := originalFlatEntryMeasure laws))
  simpa only [div_div, Function.comp_def, Measure.real] using hReal

theorem fixed_height_centered_rate_tendsto_zero (V : ℝ) (η : ℝ) :
    Tendsto (fun n : ℕ => Real.sqrt (V / (η ^ 2 * ((n + 1 : ℕ) : ℝ)) )) atTop (nhds 0) := by
  have hN : Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
  have h : Tendsto (fun n : ℕ => (V / η ^ 2) / ((n + 1 : ℕ) : ℝ)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop hN
  simpa only [Real.sqrt_zero, div_div] using h.sqrt

theorem original_regularized_log_centered_mean_tendsto_zero
    (laws : (n : ℕ) → Fin (n + 1) × Fin (n + 1) → RealEntryLaw)
    (S : (n : ℕ) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (hS : ∀ n i j, 0 ≤ S n i j)
    (D : (n : ℕ) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
    {η V : ℝ} (hη : 0 < η)
    (hTotal : ∀ n, (∑ i, ∑ j, S n i j) ≤ V * (n + 1 : ℕ)) :
    Tendsto (fun n => ∫ x, |regularizedLogDet (varianceProfileMatrix (S n) (D n) x) η -
      ∫ y, regularizedLogDet (varianceProfileMatrix (S n) (D n) y) η ∂originalFlatEntryMeasure (laws n)|
      ∂originalFlatEntryMeasure (laws n)) atTop (nhds 0) := by
  apply squeeze_zero (fun n => integral_nonneg (fun x => abs_nonneg _))
    (fun n => ?_) (fixed_height_centered_rate_tendsto_zero V η)
  simpa only [Fintype.card_fin] using original_regularized_log_mean_deviation
    (laws n) (S n) (hS n) (D n) hη (by simpa only [Fintype.card_fin] using hTotal n)

end PeriodicBands
