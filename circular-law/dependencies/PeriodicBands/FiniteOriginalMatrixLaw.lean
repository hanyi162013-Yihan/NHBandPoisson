module

public import PeriodicBands.VariableFlatMatrixLaw
public import PeriodicBands.OriginalArrayReindex
public import PeriodicBands.MatrixReindexSingularValues

/-! # The original flat matrix law on ordinary Fin M row and column indices -/

@[expose] public section
noncomputable section
open MeasureTheory
open scoped Matrix.Norms.L2Operator
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 6000000

def finiteOriginalEntryLaw {F : Type*} (laws : F → RealEntryLaw) {M : ℕ}
    (outside : Fin M → Fin M → RealEntryLaw) (v : ℕ → ℕ)
    (tags : (k : ℕ) → Fin (v k) → Fin (v k) → F) (r : ℕ)
    (e : VariableBlockIndex v r ≃ Fin M) (i j : Fin M) : RealEntryLaw :=
  variableFlatEntryLaw laws outside v tags r e.toEmbedding (e.symm i) (e.symm j)

def finiteOriginalArrayLaw {F : Type*} (laws : F → RealEntryLaw) {M : ℕ}
    (outside : Fin M → Fin M → RealEntryLaw) (v : ℕ → ℕ)
    (tags : (k : ℕ) → Fin (v k) → Fin (v k) → F) (r : ℕ)
    (e : VariableBlockIndex v r ≃ Fin M) : Measure (Fin M → Fin M → ℝ) :=
  Measure.pi (fun i => Measure.pi (fun j => (finiteOriginalEntryLaw laws outside v tags r e i j).law))

def finiteOriginalMatrix {M : ℕ} (v : ℕ → ℕ) (θ : (k : ℕ) → Fin (v k) → Fin (v k) → ℝ)
    (η : Matrix (Fin M) (Fin M) ℝ) (D : Matrix (Fin M) (Fin M) ℂ) (r : ℕ)
    (e : VariableBlockIndex v r ≃ Fin M) (x : Fin M → Fin M → ℝ) : Matrix (Fin M) (Fin M) ℂ :=
  ambientWeightedMatrix M ((variableFlatWeights v θ η r e.toEmbedding).submatrix e.symm e.symm) x + D

def finiteMatrixScale {M : ℕ} (v : ℕ → ℕ) (r : ℕ) (e : VariableBlockIndex v r ≃ Fin M)
    (A : Matrix (Fin M) (Fin M) ℂ) : ℝ := variableMatrixScale v r M (A.submatrix e e)

def FiniteMatrixSpectralFailure {M : ℕ} (v : ℕ → ℕ) (r a d : ℕ) (K : ℝ)
    (e : VariableBlockIndex v r ≃ Fin M) : Set (Matrix (Fin M) (Fin M) ℂ) :=
  {A | A.submatrix e e ∈ VariableMatrixSpectralFailure v r M a d K}

theorem finiteMatrixSpectralFailure_iff {M : ℕ} (v : ℕ → ℕ) (r a d : ℕ) (K : ℝ)
    (e : VariableBlockIndex v r ≃ Fin M) (A : Matrix (Fin M) (Fin M) ℂ) :
    A ∈ FiniteMatrixSpectralFailure v r a d K e ↔
      matrixSingularValues A (M - 1) < 1 / (M : ℝ) ^ a ∨
      ∃ j : Fin M, (M : ℝ) ^ (1 / 4 : ℝ) ≤ j.val ∧
        matrixSingularValues A (M - j.val - 1) <
          (1 / (K * finiteMatrixScale v r e A ^ d)) * ((j.val : ℝ) / M) ^ d := by
  simp only [FiniteMatrixSpectralFailure, VariableMatrixSpectralFailure, Set.mem_ofPred_eq,
    matrix_singular_reindex_equiv, finiteMatrixScale]

theorem finiteMatrixSpectralFailure_measurableSet {M : ℕ} (v : ℕ → ℕ) (r a d : ℕ) (K : ℝ)
    (e : VariableBlockIndex v r ≃ Fin M) : MeasurableSet (FiniteMatrixSpectralFailure v r a d K e) :=
  (matrix_submatrix_measurable e e) (variableMatrixSpectralFailure_measurableSet v r M a d K)

theorem finiteOriginalMatrix_measurable {M : ℕ} (v : ℕ → ℕ)
    (θ : (k : ℕ) → Fin (v k) → Fin (v k) → ℝ) (η : Matrix (Fin M) (Fin M) ℝ)
    (D : Matrix (Fin M) (Fin M) ℂ) (r : ℕ) (e : VariableBlockIndex v r ≃ Fin M) :
    Measurable (finiteOriginalMatrix v θ η D r e) := by
  have h : Continuous (finiteOriginalMatrix v θ η D r e) := by unfold finiteOriginalMatrix ambientWeightedMatrix; fun_prop
  exact h.measurable

theorem finiteOriginalMatrix_pullback {M : ℕ} (v : ℕ → ℕ)
    (θ : (k : ℕ) → Fin (v k) → Fin (v k) → ℝ) (η : Matrix (Fin M) (Fin M) ℝ)
    (D : Matrix (Fin M) (Fin M) ℂ) (r : ℕ) (e : VariableBlockIndex v r ≃ Fin M)
    (x : Fin M → Fin M → ℝ) :
    (finiteOriginalMatrix v θ η D r e x).submatrix e e =
      flatOriginalVariableMatrix M v θ η D r e.toEmbedding (fun i j => x (e i) (e j)) := by
  ext i j
  simp only [finiteOriginalMatrix, flatOriginalVariableMatrix, ambientWeightedMatrix,
    Matrix.add_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply, Equiv.coe_toEmbedding]

theorem finiteOriginalLabels_measurePreserving {F : Type*} (laws : F → RealEntryLaw) {M : ℕ}
    (outside : Fin M → Fin M → RealEntryLaw) (v : ℕ → ℕ)
    (tags : (k : ℕ) → Fin (v k) → Fin (v k) → F) (r : ℕ)
    (e : VariableBlockIndex v r ≃ Fin M) :
    MeasurePreserving (fun x : Fin M → Fin M → ℝ => fun i j => x (e i) (e j))
      (finiteOriginalArrayLaw laws outside v tags r e) (flatOriginalVariableLaw laws outside v tags r e.toEmbedding) := by
  have h := original_array_submatrix_measurePreserving (finiteOriginalEntryLaw laws outside v tags r e)
    e.toEmbedding e.toEmbedding
  simpa only [finiteOriginalArrayLaw, finiteOriginalEntryLaw, flatOriginalVariableLaw,
    Equiv.coe_toEmbedding, Equiv.symm_apply_apply] using h

theorem finite_original_matrix_event_probability_eq {F : Type*} (laws : F → RealEntryLaw) {M : ℕ}
    (outside : Fin M → Fin M → RealEntryLaw) (v : ℕ → ℕ)
    (tags : (k : ℕ) → Fin (v k) → Fin (v k) → F)
    (θ : (k : ℕ) → Fin (v k) → Fin (v k) → ℝ) (η : Matrix (Fin M) (Fin M) ℝ)
    (D : Matrix (Fin M) (Fin M) ℂ) (r : ℕ) (e : VariableBlockIndex v r ≃ Fin M)
    (E : Set (Matrix (VariableBlockIndex v r) (VariableBlockIndex v r) ℂ)) (hE : MeasurableSet E) :
    (finiteOriginalArrayLaw laws outside v tags r e).real
      {x | (finiteOriginalMatrix v θ η D r e x).submatrix e e ∈ E} =
    (flatOriginalVariableLaw laws outside v tags r e.toEmbedding).real
      {x | flatOriginalVariableMatrix M v θ η D r e.toEmbedding x ∈ E} := by
  have hMP := finiteOriginalLabels_measurePreserving laws outside v tags r e
  have hPE := (flatOriginalVariableMatrix_measurable M v θ η D r e.toEmbedding) hE
  have hEq := congrArg ENNReal.toReal (hMP.measure_preimage hPE.nullMeasurableSet)
  have hSetEq : (fun x : Fin M → Fin M → ℝ => fun i j => x (e i) (e j)) ⁻¹'
      {x | flatOriginalVariableMatrix M v θ η D r e.toEmbedding x ∈ E} =
      {x | (finiteOriginalMatrix v θ η D r e x).submatrix e e ∈ E} := by
    ext x
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, finiteOriginalMatrix_pullback]
  change (finiteOriginalArrayLaw laws outside v tags r e).real
    ((fun x : Fin M → Fin M → ℝ => fun i j => x (e i) (e j)) ⁻¹'
      {x | flatOriginalVariableMatrix M v θ η D r e.toEmbedding x ∈ E}) =
    (flatOriginalVariableLaw laws outside v tags r e.toEmbedding).real
      {x | flatOriginalVariableMatrix M v θ η D r e.toEmbedding x ∈ E} at hEq
  rw [hSetEq] at hEq
  exact hEq

end PeriodicBands
