module

public import PeriodicBands.OriginalIntrinsicScaleArea
public import PeriodicBands.ComplexRegularizationGapArea
public import PeriodicBands.FiniteScaleIntegrability

/-! # The C.10 scale ignores scalar shifts and has a concrete original-law area budget -/

@[expose] public section
noncomputable section
open Matrix MeasureTheory EllipticLaw.Section4
open scoped BigOperators ENNReal Matrix.Norms.L2Operator
namespace PeriodicBands
open EllipticLaw
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000

theorem complex_profile_finiteScale_square_integrable {M : ℕ}
    (laws : Fin M × Fin M → CenteredUnitLaw) (S : Matrix (Fin M) (Fin M) ℝ)
    (v : ℕ → ℕ) (r : ℕ) (e : VariableBlockIndex v r ≃ Fin M) :
    Integrable (fun x => finiteMatrixScale v r e (complexVarianceProfileMatrix S 0 x) ^ 2)
      (complexFlatEntryMeasure laws) := by
  let E := fun x : Fin M × Fin M → ℂ =>
    variableCrossEnergy v r (variableOutsideDataOfMatrix v r ((complexVarianceProfileMatrix S 0 x).submatrix e e))
  have hE : Measurable E := (variableCrossEnergy_measurable v r).comp
    ((variableOutsideDataOfMatrix_measurable v r).comp
      ((matrix_submatrix_measurable e e).comp (complexVarianceProfileMatrix_measurable S 0)))
  have hInt : Integrable E (complexFlatEntryMeasure laws) :=
    (complex_profile_energy_integrable laws S 0).mono_nonneg hE.aestronglyMeasurable
      (ae_of_all _ (fun x => variableCrossEnergy_nonneg v r _))
      (ae_of_all _ (fun x => finite_cross_energy_le_frobenius v r e _))
  exact coarse_scale_square_integrable (complexFlatEntryMeasure laws) M E hE hInt
    (fun x => variableCrossEnergy_nonneg v r _)

theorem complex_profile_finiteScale_second_moment {M : ℕ} (hM : 0 < M)
    (laws : Fin M × Fin M → CenteredUnitLaw) (S : Matrix (Fin M) (Fin M) ℝ) (hS : ∀ i j, 0 ≤ S i j)
    (v : ℕ → ℕ) (r : ℕ) (e : VariableBlockIndex v r ≃ Fin M)
    {V : ℝ} (hTotal : (∑ i, ∑ j, S i j) ≤ V * M) :
    (∫ x, finiteMatrixScale v r e (complexVarianceProfileMatrix S 0 x) ^ 2 ∂complexFlatEntryMeasure laws) ≤ 2 + 2 * V := by
  let E := fun x : Fin M × Fin M → ℂ =>
    variableCrossEnergy v r (variableOutsideDataOfMatrix v r ((complexVarianceProfileMatrix S 0 x).submatrix e e))
  have hE : Measurable E := (variableCrossEnergy_measurable v r).comp
    ((variableOutsideDataOfMatrix_measurable v r).comp
      ((matrix_submatrix_measurable e e).comp (complexVarianceProfileMatrix_measurable S 0)))
  have hInt : Integrable E (complexFlatEntryMeasure laws) :=
    (complex_profile_energy_integrable laws S 0).mono_nonneg hE.aestronglyMeasurable
      (ae_of_all _ (fun x => variableCrossEnergy_nonneg v r _))
      (ae_of_all _ (fun x => finite_cross_energy_le_frobenius v r e _))
  have hMean : (∫ x, E x ∂complexFlatEntryMeasure laws) ≤ V * M := by
    apply (integral_mono hInt (complex_profile_energy_integrable laws S 0)
      (fun x => finite_cross_energy_le_frobenius v r e _)).trans
    rw [complex_profile_noise_energy_mean laws S hS]
    exact hTotal
  exact coarse_scale_square_expectation (complexFlatEntryMeasure laws) hM E hE hInt
    (fun x => variableCrossEnergy_nonneg v r _) hMean

theorem complex_profile_finiteScale_area_budget {M : ℕ} (hM : 0 < M)
    (laws : Fin M × Fin M → CenteredUnitLaw) (S : Matrix (Fin M) (Fin M) ℝ) (hS : ∀ i j, 0 ≤ S i j)
    (v : ℕ → ℕ) (r : ℕ) (e : VariableBlockIndex v r ≃ Fin M)
    {V : ℝ} (hTotal : (∑ i, ∑ j, S i j) ≤ V * M)
    (s : Set ℂ) (hs : volume s ≠ ⊤) :
    let f := fun p : (Fin M × Fin M → ℂ) × ℂ =>
      finiteMatrixScale v r e (complexVarianceProfileMatrix S 0 p.1 - Matrix.scalar (Fin M) p.2) ^ 2
    Integrable f ((complexFlatEntryMeasure laws).prod (volume.restrict s)) ∧
      (∫ p, f p ∂(complexFlatEntryMeasure laws).prod (volume.restrict s)) ≤ volume.real s * (2 + 2 * V) := by
  intro f
  letI : IsFiniteMeasure ((volume : Measure ℂ).restrict s) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact lt_top_iff_ne_top.mpr hs⟩
  have hEq : f = (fun p : (Fin M × Fin M → ℂ) × ℂ => finiteMatrixScale v r e (complexVarianceProfileMatrix S 0 p.1) ^ 2) := by
    funext p
    dsimp only [f]
    rw [finiteMatrixScale_scalar_sub]
  rw [hEq]
  refine ⟨(complex_profile_finiteScale_square_integrable laws S v r e).comp_fst _, ?_⟩
  change (∫ p : (Fin M × Fin M → ℂ) × ℂ, finiteMatrixScale v r e (complexVarianceProfileMatrix S 0 p.1) ^ 2
    ∂(complexFlatEntryMeasure laws).prod (volume.restrict s)) ≤ _
  rw [integral_fun_fst (fun x => finiteMatrixScale v r e (complexVarianceProfileMatrix S 0 x) ^ 2), smul_eq_mul]
  have hArea : (volume.restrict s).real Set.univ = volume.real s := by
    simp only [Measure.real, Measure.restrict_apply_univ]
  rw [hArea]
  exact mul_le_mul_of_nonneg_left (complex_profile_finiteScale_second_moment hM laws S hS v r e hTotal) measureReal_nonneg

end PeriodicBands
