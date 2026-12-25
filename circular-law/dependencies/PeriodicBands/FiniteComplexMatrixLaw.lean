module

public import PeriodicBands.FiniteOriginalMatrixLaw

public import PeriodicBands.ComplexVariableFlatMatrixLaw
public import PeriodicBands.ComplexArrayReindex
public import PeriodicBands.MatrixReindexSingularValues

/-! # The original flat matrix law on ordinary Fin M row and column indices -/

@[expose] public section
noncomputable section
open EllipticLaw.Section4
open MeasureTheory
open scoped Matrix.Norms.L2Operator
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 6000000

def finiteComplexEntryLaw {F : Type*} (laws : F → CenteredUnitLaw) {M : ℕ}
    (outside : Fin M → Fin M → CenteredUnitLaw) (v : ℕ → ℕ)
    (tags : (k : ℕ) → Fin (v k) → Fin (v k) → F) (r : ℕ)
    (e : VariableBlockIndex v r ≃ Fin M) (i j : Fin M) : CenteredUnitLaw :=
  complexVariableFlatEntryLaw laws outside v tags r e.toEmbedding (e.symm i) (e.symm j)

def finiteComplexArrayLaw {F : Type*} (laws : F → CenteredUnitLaw) {M : ℕ}
    (outside : Fin M → Fin M → CenteredUnitLaw) (v : ℕ → ℕ)
    (tags : (k : ℕ) → Fin (v k) → Fin (v k) → F) (r : ℕ)
    (e : VariableBlockIndex v r ≃ Fin M) : Measure (Fin M → Fin M → ℂ) :=
  Measure.pi (fun i => Measure.pi (fun j => (finiteComplexEntryLaw laws outside v tags r e i j).law))

def finiteComplexMatrix {M : ℕ} (v : ℕ → ℕ) (θ : (k : ℕ) → Fin (v k) → Fin (v k) → ℂ)
    (η : Matrix (Fin M) (Fin M) ℂ) (D : Matrix (Fin M) (Fin M) ℂ) (r : ℕ)
    (e : VariableBlockIndex v r ≃ Fin M) (x : Fin M → Fin M → ℂ) : Matrix (Fin M) (Fin M) ℂ :=
  ambientComplexWeightedMatrix M ((complexVariableFlatWeights v θ η r e.toEmbedding).submatrix e.symm e.symm) x + D

theorem finiteComplexMatrix_measurable {M : ℕ} (v : ℕ → ℕ)
    (θ : (k : ℕ) → Fin (v k) → Fin (v k) → ℂ) (η : Matrix (Fin M) (Fin M) ℂ)
    (D : Matrix (Fin M) (Fin M) ℂ) (r : ℕ) (e : VariableBlockIndex v r ≃ Fin M) :
    Measurable (finiteComplexMatrix v θ η D r e) := by
  have h : Continuous (finiteComplexMatrix v θ η D r e) := by unfold finiteComplexMatrix ambientComplexWeightedMatrix; fun_prop
  exact h.measurable

theorem finiteComplexMatrix_pullback {M : ℕ} (v : ℕ → ℕ)
    (θ : (k : ℕ) → Fin (v k) → Fin (v k) → ℂ) (η : Matrix (Fin M) (Fin M) ℂ)
    (D : Matrix (Fin M) (Fin M) ℂ) (r : ℕ) (e : VariableBlockIndex v r ≃ Fin M)
    (x : Fin M → Fin M → ℂ) :
    (finiteComplexMatrix v θ η D r e x).submatrix e e =
      complexFlatVariableMatrix M v θ η D r e.toEmbedding (fun i j => x (e i) (e j)) := by
  ext i j
  simp only [finiteComplexMatrix, complexFlatVariableMatrix, ambientComplexWeightedMatrix,
    Matrix.add_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply, Equiv.coe_toEmbedding]

theorem finiteComplexLabels_measurePreserving {F : Type*} (laws : F → CenteredUnitLaw) {M : ℕ}
    (outside : Fin M → Fin M → CenteredUnitLaw) (v : ℕ → ℕ)
    (tags : (k : ℕ) → Fin (v k) → Fin (v k) → F) (r : ℕ)
    (e : VariableBlockIndex v r ≃ Fin M) :
    MeasurePreserving (fun x : Fin M → Fin M → ℂ => fun i j => x (e i) (e j))
      (finiteComplexArrayLaw laws outside v tags r e) (complexFlatVariableLaw laws outside v tags r e.toEmbedding) := by
  have h := complex_array_submatrix_measurePreserving (finiteComplexEntryLaw laws outside v tags r e)
    e.toEmbedding e.toEmbedding
  simpa only [finiteComplexArrayLaw, finiteComplexEntryLaw, complexFlatVariableLaw,
    Equiv.coe_toEmbedding, Equiv.symm_apply_apply] using h

theorem finite_complex_matrix_event_probability_eq {F : Type*} (laws : F → CenteredUnitLaw) {M : ℕ}
    (outside : Fin M → Fin M → CenteredUnitLaw) (v : ℕ → ℕ)
    (tags : (k : ℕ) → Fin (v k) → Fin (v k) → F)
    (θ : (k : ℕ) → Fin (v k) → Fin (v k) → ℂ) (η : Matrix (Fin M) (Fin M) ℂ)
    (D : Matrix (Fin M) (Fin M) ℂ) (r : ℕ) (e : VariableBlockIndex v r ≃ Fin M)
    (E : Set (Matrix (VariableBlockIndex v r) (VariableBlockIndex v r) ℂ)) (hE : MeasurableSet E) :
    (finiteComplexArrayLaw laws outside v tags r e).real
      {x | (finiteComplexMatrix v θ η D r e x).submatrix e e ∈ E} =
    (complexFlatVariableLaw laws outside v tags r e.toEmbedding).real
      {x | complexFlatVariableMatrix M v θ η D r e.toEmbedding x ∈ E} := by
  have hMP := finiteComplexLabels_measurePreserving laws outside v tags r e
  have hPE := (complexFlatVariableMatrix_measurable M v θ η D r e.toEmbedding) hE
  have hEq := congrArg ENNReal.toReal (hMP.measure_preimage hPE.nullMeasurableSet)
  have hSetEq : (fun x : Fin M → Fin M → ℂ => fun i j => x (e i) (e j)) ⁻¹'
      {x | complexFlatVariableMatrix M v θ η D r e.toEmbedding x ∈ E} =
      {x | (finiteComplexMatrix v θ η D r e x).submatrix e e ∈ E} := by
    ext x
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, finiteComplexMatrix_pullback]
  change (finiteComplexArrayLaw laws outside v tags r e).real
    ((fun x : Fin M → Fin M → ℂ => fun i j => x (e i) (e j)) ⁻¹'
      {x | complexFlatVariableMatrix M v θ η D r e.toEmbedding x ∈ E}) =
    (complexFlatVariableLaw laws outside v tags r e.toEmbedding).real
      {x | complexFlatVariableMatrix M v θ η D r e.toEmbedding x ∈ E} at hEq
  rw [hSetEq] at hEq
  exact hEq

end PeriodicBands
