module

public import PeriodicBands.MatrixRegularizationGap
public import PeriodicBands.ComplexPlanarLogBudget
public import PeriodicBands.ExtendedAreaLogReturn

/-! # Original-law area regularization removal, with all integrability discharged -/

@[expose] public section
noncomputable section
open Matrix MeasureTheory EllipticLaw.Section4
open scoped BigOperators ENNReal Matrix.Norms.Elementwise
namespace PeriodicBands
open EllipticLaw
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

theorem complex_shift_singular_measurable {M : ℕ} (hM : 0 < M)
    (S : Matrix (Fin M) (Fin M) ℝ) (j : ℕ) :
    Measurable (fun p : (Fin M × Fin M → ℂ) × ℂ =>
      matrixSingularValues (complexVarianceProfileMatrix S 0 p.1 - Matrix.scalar (Fin M) p.2) (M - j - 1)) := by
  haveI : Nonempty (Fin M) := Fin.pos_iff_nonempty.mp hM
  have hShift : Measurable (fun p : (Fin M × Fin M → ℂ) × ℂ =>
      complexVarianceProfileMatrix S 0 p.1 - Matrix.scalar (Fin M) p.2) :=
    ((complexVarianceProfileMatrix_measurable S 0).comp measurable_fst).sub
      ((matrix_scalar_measurable (ι := Fin M)).comp measurable_snd)
  exact (matrix_singular_measurable _).comp hShift

theorem complex_negative_log_tail_integrable {M : ℕ} (hM : 0 < M)
    (laws : Fin M × Fin M → CenteredUnitLaw) (S : Matrix (Fin M) (Fin M) ℝ) (hS : ∀ i j, 0 ≤ S i j)
    {V : ℝ} (hTotal : (∑ i, ∑ j, S i j) ≤ V * M)
    (s : Set ℂ) (hs : volume s ≠ ⊤) (hz2 : IntegrableOn (fun z : ℂ => ‖z‖ ^ 2) s) (δ : ℝ) :
    Integrable (fun p : (Fin M × Fin M → ℂ) × ℂ => empiricalNegativeLogTail M δ
      (fun j => matrixSingularValues (complexVarianceProfileMatrix S 0 p.1 - Matrix.scalar (Fin M) p.2) (M - j - 1)))
      ((complexFlatEntryMeasure laws).prod (volume.restrict s)) := by
  letI : IsFiniteMeasure ((volume : Measure ℂ).restrict s) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact lt_top_iff_ne_top.mpr hs⟩
  let μ := (complexFlatEntryMeasure laws).prod (volume.restrict s)
  let sv := fun (p : (Fin M × Fin M → ℂ) × ℂ) j =>
    matrixSingularValues (complexVarianceProfileMatrix S 0 p.1 - Matrix.scalar (Fin M) p.2) (M - j - 1)
  have hMeas (j : ℕ) (_ : j < M) : Measurable (fun p => sv p j) := complex_shift_singular_measurable hM S j
  have hSquare := (finite_extended_square_log_integrable μ hM sv hMeas
    (fun p j _ => (complexVarianceProfileMatrix S 0 p.1 - Matrix.scalar (Fin M) p.2).toEuclideanLin.singularValues_nonneg _)
    (complex_extended_square_log_finite hM laws S hS hTotal s hs hz2)).1
  have hInt := integrable_nonneg_of_integrable_square μ
    (empiricalNegativeLog_measurable M sv hMeas).aestronglyMeasurable
    (fun p => empiricalNegativeLog_nonneg M (sv p)) hSquare
  exact hInt.mono_nonneg (empiricalNegativeLogTail_measurable M δ sv hMeas).aestronglyMeasurable
    (ae_of_all _ (fun p => empiricalNegativeLogTail_nonneg M δ (sv p)))
    (ae_of_all _ (fun p => empiricalNegativeLogTail_le M δ (sv p)))

theorem complex_negative_log_tail_integral_bridge {M : ℕ} (hM : 0 < M)
    (laws : Fin M × Fin M → CenteredUnitLaw) (S : Matrix (Fin M) (Fin M) ℝ) (hS : ∀ i j, 0 ≤ S i j)
    {V : ℝ} (hTotal : (∑ i, ∑ j, S i j) ≤ V * M)
    (s : Set ℂ) (hs : volume s ≠ ⊤) (hz2 : IntegrableOn (fun z : ℂ => ‖z‖ ^ 2) s) (δ : ℝ) :
    (∫⁻ p : (Fin M × Fin M → ℂ) × ℂ, extendedEmpiricalNegativeLogTail M δ
      (fun j => matrixSingularValues (complexVarianceProfileMatrix S 0 p.1 - Matrix.scalar (Fin M) p.2) (M - j - 1))
      ∂(complexFlatEntryMeasure laws).prod (volume.restrict s)) =
      ENNReal.ofReal (∫ p : (Fin M × Fin M → ℂ) × ℂ, empiricalNegativeLogTail M δ
        (fun j => matrixSingularValues (complexVarianceProfileMatrix S 0 p.1 - Matrix.scalar (Fin M) p.2) (M - j - 1))
        ∂(complexFlatEntryMeasure laws).prod (volume.restrict s)) := by
  letI : IsFiniteMeasure ((volume : Measure ℂ).restrict s) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact lt_top_iff_ne_top.mpr hs⟩
  exact extended_empirical_log_tail_integral_eq _ hM _
    (fun j _ => complex_shift_singular_measurable hM S j)
    (fun p j _ => (complexVarianceProfileMatrix S 0 p.1 - Matrix.scalar (Fin M) p.2).toEuclideanLin.singularValues_nonneg _)
    (complex_extended_square_log_finite hM laws S hS hTotal s hs hz2) δ

theorem complex_regularization_gap_area_bound {M : ℕ} (hM : 0 < M)
    (laws : Fin M × Fin M → CenteredUnitLaw) (S : Matrix (Fin M) (Fin M) ℝ) (hS : ∀ i j, 0 ≤ S i j)
    {V : ℝ} (hTotal : (∑ i, ∑ j, S i j) ≤ V * M)
    (s : Set ℂ) (hs : volume s ≠ ⊤) (hz2 : IntegrableOn (fun z : ℂ => ‖z‖ ^ 2) s)
    {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η) (hη1 : η ≤ 1) (hCut : δ ≤ Real.exp (-1)) :
    let μ := (complexFlatEntryMeasure laws).prod (volume.restrict s)
    let gap := fun p : (Fin M × Fin M → ℂ) × ℂ =>
      regularizedLogDet (complexVarianceProfileMatrix S 0 p.1 - Matrix.scalar (Fin M) p.2) η -
        normalizedLogDet (complexVarianceProfileMatrix S 0 p.1) p.2
    Integrable gap μ ∧ 0 ≤ (∫ p, gap p ∂μ) ∧
      (∫ p, gap p ∂μ) ≤ 2 * (∫ p, empiricalNegativeLogTail M δ
        (fun j => matrixSingularValues (complexVarianceProfileMatrix S 0 p.1 - Matrix.scalar (Fin M) p.2) (M - j - 1)) ∂μ) +
        volume.real s * (η ^ 2 / (2 * δ ^ 2)) := by
  intro μ gap
  haveI : Nonempty (Fin M) := Fin.pos_iff_nonempty.mp hM
  letI : IsFiniteMeasure ((volume : Measure ℂ).restrict s) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact lt_top_iff_ne_top.mpr hs⟩
  let tail := fun p : (Fin M × Fin M → ℂ) × ℂ => empiricalNegativeLogTail M δ
    (fun j => matrixSingularValues (complexVarianceProfileMatrix S 0 p.1 - Matrix.scalar (Fin M) p.2) (M - j - 1))
  have hTailInt : Integrable tail μ := complex_negative_log_tail_integrable hM laws S hS hTotal s hs hz2 δ
  have hMajor : Integrable (fun p => 2 * tail p + η ^ 2 / (2 * δ ^ 2)) μ :=
    (hTailInt.const_mul 2).add (integrable_const _)
  have hX := complexVarianceProfileMatrix_measurable S (0 : Matrix (Fin M) (Fin M) ℂ)
  have hShift : Measurable (fun p : (Fin M × Fin M → ℂ) × ℂ =>
      complexVarianceProfileMatrix S 0 p.1 - Matrix.scalar (Fin M) p.2) :=
    (hX.comp measurable_fst).sub ((matrix_scalar_measurable (ι := Fin M)).comp measurable_snd)
  have hMeas : Measurable gap := by
    simpa only [gap, Function.comp_def] using!
      (((contDiff_regularizedLogDet (ι := Fin M) 0 hη).continuous.measurable.comp hShift).sub
        (normalizedLogDet_random_joint_measurable hX))
  have hAe := random_planar_characteristic_ne_zero (complexFlatEntryMeasure laws) hM (complexVarianceProfileMatrix S 0) hX s
  have hLow : ∀ᵐ p ∂μ, 0 ≤ gap p := hAe.mono (fun p hp =>
    (characteristic_regularization_gap_tail_bound hM _ p.2 hp hδ hη hη1 hCut).1)
  have hHigh : ∀ᵐ p ∂μ, gap p ≤ 2 * tail p + η ^ 2 / (2 * δ ^ 2) := hAe.mono (fun p hp =>
    (characteristic_regularization_gap_tail_bound hM _ p.2 hp hδ hη hη1 hCut).2)
  have hInt := hMajor.mono_nonneg hMeas.aestronglyMeasurable hLow hHigh
  refine ⟨hInt, integral_nonneg_of_ae hLow, ?_⟩
  have hBound := integral_mono_ae hInt hMajor hHigh
  have hTwice : Integrable (fun p => 2 * tail p) μ := hTailInt.const_mul 2
  rw [integral_add hTwice (integrable_const _), integral_const_mul, integral_const, smul_eq_mul] at hBound
  have hMass : μ.real Set.univ = volume.real s := by
    have h := measureReal_prod_prod (μ := complexFlatEntryMeasure laws) (ν := volume.restrict s)
      (Set.univ : Set (Fin M × Fin M → ℂ)) (Set.univ : Set ℂ)
    simpa only [μ, Set.univ_prod_univ, measure_univ, ENNReal.toReal_one, one_mul,
      Measure.real, Measure.restrict_apply_univ] using! h
  rw [hMass] at hBound
  exact hBound

end PeriodicBands
