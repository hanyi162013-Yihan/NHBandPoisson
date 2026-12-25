module

public import PeriodicBands.OriginalNegativeTailLimit
public import PeriodicBands.FiniteScaleIntegrability

/-! # The C.10 scale ignores scalar shifts and has a concrete original-law area budget -/

@[expose] public section
noncomputable section
open Matrix MeasureTheory
open scoped BigOperators ENNReal Matrix.Norms.L2Operator
namespace PeriodicBands
open EllipticLaw
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000

theorem variableCrossEnergy_eq_of_offDiagonal (v : ℕ → ℕ) (r : ℕ)
    (A B : Matrix (VariableBlockIndex v r) (VariableBlockIndex v r) ℂ)
    (hAB : ∀ i j, i ≠ j → A i j = B i j) :
    variableCrossEnergy v r (variableOutsideDataOfMatrix v r A) =
      variableCrossEnergy v r (variableOutsideDataOfMatrix v r B) := by
  induction r with
  | zero => rfl
  | succ r ih =>
      have hPrev := ih (A.submatrix Sum.inl Sum.inl) (B.submatrix Sum.inl Sum.inl)
        (fun i j hij => hAB _ _ (fun he => hij (Sum.inl.inj he)))
      have hUpper : (∑ i : VariableBlockIndex v r, ∑ j : Fin (v r), ‖A (Sum.inl i) (Sum.inr j)‖ ^ 2) =
          (∑ i : VariableBlockIndex v r, ∑ j : Fin (v r), ‖B (Sum.inl i) (Sum.inr j)‖ ^ 2) := by
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        rw [hAB _ _ (by simp)]
      have hLower : (∑ i : Fin (v r), ∑ j : VariableBlockIndex v r, ‖A (Sum.inr i) (Sum.inl j)‖ ^ 2) =
          (∑ i : Fin (v r), ∑ j : VariableBlockIndex v r, ‖B (Sum.inr i) (Sum.inl j)‖ ^ 2) := by
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        rw [hAB _ _ (by simp)]
      change variableCrossEnergy v r (variableOutsideDataOfMatrix v r (A.submatrix Sum.inl Sum.inl)) +
        (∑ i, ∑ j, ‖A (Sum.inl i) (Sum.inr j)‖ ^ 2) + (∑ i, ∑ j, ‖A (Sum.inr i) (Sum.inl j)‖ ^ 2) = _
      rw [hPrev, hUpper, hLower]
      rfl

theorem finiteMatrixScale_eq_of_offDiagonal {M : ℕ} (v : ℕ → ℕ) (r : ℕ)
    (e : VariableBlockIndex v r ≃ Fin M) (A B : Matrix (Fin M) (Fin M) ℂ)
    (hAB : ∀ i j, i ≠ j → A i j = B i j) :
    finiteMatrixScale v r e A = finiteMatrixScale v r e B := by
  exact congrArg (coarseHilbertSchmidtScale M)
    (variableCrossEnergy_eq_of_offDiagonal v r (A.submatrix e e) (B.submatrix e e)
      (fun i j hij => hAB _ _ (fun he => hij (e.injective he))))

theorem finiteMatrixScale_scalar_sub {M : ℕ} (v : ℕ → ℕ) (r : ℕ)
    (e : VariableBlockIndex v r ≃ Fin M) (A : Matrix (Fin M) (Fin M) ℂ) (z : ℂ) :
    finiteMatrixScale v r e (A - Matrix.scalar (Fin M) z) = finiteMatrixScale v r e A := by
  apply finiteMatrixScale_eq_of_offDiagonal
  intro i j hij
  simp only [Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply_ne _ hij, sub_zero]

theorem finite_cross_energy_le_frobenius {M : ℕ} (v : ℕ → ℕ) (r : ℕ)
    (e : VariableBlockIndex v r ≃ Fin M) (A : Matrix (Fin M) (Fin M) ℂ) :
    variableCrossEnergy v r (variableOutsideDataOfMatrix v r (A.submatrix e e)) ≤ matrixFrobeniusSq A := by
  apply (variableCrossEnergy_le_full v r _).trans_eq
  rw [variableOutsideDataOfMatrix_energy]
  exact matrix_entry_energy_equiv e A

theorem original_profile_finiteScale_square_integrable {M : ℕ}
    (laws : Fin M × Fin M → RealEntryLaw) (S : Matrix (Fin M) (Fin M) ℝ)
    (v : ℕ → ℕ) (r : ℕ) (e : VariableBlockIndex v r ≃ Fin M) :
    Integrable (fun x => finiteMatrixScale v r e (varianceProfileMatrix S 0 x) ^ 2)
      (originalFlatEntryMeasure laws) := by
  let E := fun x : Fin M × Fin M → ℝ =>
    variableCrossEnergy v r (variableOutsideDataOfMatrix v r ((varianceProfileMatrix S 0 x).submatrix e e))
  have hE : Measurable E := (variableCrossEnergy_measurable v r).comp
    ((variableOutsideDataOfMatrix_measurable v r).comp
      ((matrix_submatrix_measurable e e).comp (varianceProfileMatrix_measurable S 0)))
  have hInt : Integrable E (originalFlatEntryMeasure laws) :=
    (original_profile_energy_integrable laws S 0).mono_nonneg hE.aestronglyMeasurable
      (ae_of_all _ (fun x => variableCrossEnergy_nonneg v r _))
      (ae_of_all _ (fun x => finite_cross_energy_le_frobenius v r e _))
  exact coarse_scale_square_integrable (originalFlatEntryMeasure laws) M E hE hInt
    (fun x => variableCrossEnergy_nonneg v r _)

theorem original_profile_finiteScale_second_moment {M : ℕ} (hM : 0 < M)
    (laws : Fin M × Fin M → RealEntryLaw) (S : Matrix (Fin M) (Fin M) ℝ) (hS : ∀ i j, 0 ≤ S i j)
    (v : ℕ → ℕ) (r : ℕ) (e : VariableBlockIndex v r ≃ Fin M)
    {V : ℝ} (hTotal : (∑ i, ∑ j, S i j) ≤ V * M) :
    (∫ x, finiteMatrixScale v r e (varianceProfileMatrix S 0 x) ^ 2 ∂originalFlatEntryMeasure laws) ≤ 2 + 2 * V := by
  let E := fun x : Fin M × Fin M → ℝ =>
    variableCrossEnergy v r (variableOutsideDataOfMatrix v r ((varianceProfileMatrix S 0 x).submatrix e e))
  have hE : Measurable E := (variableCrossEnergy_measurable v r).comp
    ((variableOutsideDataOfMatrix_measurable v r).comp
      ((matrix_submatrix_measurable e e).comp (varianceProfileMatrix_measurable S 0)))
  have hInt : Integrable E (originalFlatEntryMeasure laws) :=
    (original_profile_energy_integrable laws S 0).mono_nonneg hE.aestronglyMeasurable
      (ae_of_all _ (fun x => variableCrossEnergy_nonneg v r _))
      (ae_of_all _ (fun x => finite_cross_energy_le_frobenius v r e _))
  have hMean : (∫ x, E x ∂originalFlatEntryMeasure laws) ≤ V * M := by
    apply (integral_mono hInt (original_profile_energy_integrable laws S 0)
      (fun x => finite_cross_energy_le_frobenius v r e _)).trans
    rw [original_profile_noise_energy_mean laws S hS]
    exact hTotal
  exact coarse_scale_square_expectation (originalFlatEntryMeasure laws) hM E hE hInt
    (fun x => variableCrossEnergy_nonneg v r _) hMean

theorem original_profile_finiteScale_area_budget {M : ℕ} (hM : 0 < M)
    (laws : Fin M × Fin M → RealEntryLaw) (S : Matrix (Fin M) (Fin M) ℝ) (hS : ∀ i j, 0 ≤ S i j)
    (v : ℕ → ℕ) (r : ℕ) (e : VariableBlockIndex v r ≃ Fin M)
    {V : ℝ} (hTotal : (∑ i, ∑ j, S i j) ≤ V * M)
    (s : Set ℂ) (hs : volume s ≠ ⊤) :
    let f := fun p : (Fin M × Fin M → ℝ) × ℂ =>
      finiteMatrixScale v r e (varianceProfileMatrix S 0 p.1 - Matrix.scalar (Fin M) p.2) ^ 2
    Integrable f ((originalFlatEntryMeasure laws).prod (volume.restrict s)) ∧
      (∫ p, f p ∂(originalFlatEntryMeasure laws).prod (volume.restrict s)) ≤ volume.real s * (2 + 2 * V) := by
  intro f
  letI : IsFiniteMeasure ((volume : Measure ℂ).restrict s) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact lt_top_iff_ne_top.mpr hs⟩
  have hEq : f = (fun p : (Fin M × Fin M → ℝ) × ℂ => finiteMatrixScale v r e (varianceProfileMatrix S 0 p.1) ^ 2) := by
    funext p
    dsimp only [f]
    rw [finiteMatrixScale_scalar_sub]
  rw [hEq]
  refine ⟨(original_profile_finiteScale_square_integrable laws S v r e).comp_fst _, ?_⟩
  change (∫ p : (Fin M × Fin M → ℝ) × ℂ, finiteMatrixScale v r e (varianceProfileMatrix S 0 p.1) ^ 2
    ∂(originalFlatEntryMeasure laws).prod (volume.restrict s)) ≤ _
  rw [integral_fun_fst (fun x => finiteMatrixScale v r e (varianceProfileMatrix S 0 x) ^ 2), smul_eq_mul]
  have hArea : (volume.restrict s).real Set.univ = volume.real s := by
    simp only [Measure.real, Measure.restrict_apply_univ]
  rw [hArea]
  exact mul_le_mul_of_nonneg_left (original_profile_finiteScale_second_moment hM laws S hS v r e hTotal) measureReal_nonneg

end PeriodicBands
