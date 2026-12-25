module

public import PeriodicBands.VariableMatrixSpectralEvent

/-! # Equality of the assembled original law and the flat original matrix law -/

@[expose] public section
noncomputable section
open MeasureTheory
open scoped Matrix.Norms.L2Operator
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 6000000

def flatOriginalVariableLaw {F ι : Type*} (laws : F → RealEntryLaw) (outside : ι → ι → RealEntryLaw)
    (v : ℕ → ℕ) (tags : (k : ℕ) → Fin (v k) → Fin (v k) → F) (r : ℕ)
    (e : VariableBlockIndex v r ↪ ι) : Measure (VariableBlockIndex v r → VariableBlockIndex v r → ℝ) :=
  Measure.pi (fun i => Measure.pi (fun j => (variableFlatEntryLaw laws outside v tags r e i j).law))

instance flatOriginalVariableLaw_isProbabilityMeasure {F ι : Type*} (laws : F → RealEntryLaw)
    (outside : ι → ι → RealEntryLaw) (v : ℕ → ℕ)
    (tags : (k : ℕ) → Fin (v k) → Fin (v k) → F) (r : ℕ) (e : VariableBlockIndex v r ↪ ι) :
    IsProbabilityMeasure (flatOriginalVariableLaw laws outside v tags r e) := by
  unfold flatOriginalVariableLaw
  infer_instance

def flatOriginalVariableMatrix {ι : Type*} (M : ℕ) (v : ℕ → ℕ)
    (θ : (k : ℕ) → Fin (v k) → Fin (v k) → ℝ) (η : Matrix ι ι ℝ) (D : Matrix ι ι ℂ)
    (r : ℕ) (e : VariableBlockIndex v r ↪ ι)
    (x : Matrix (VariableBlockIndex v r) (VariableBlockIndex v r) ℝ) :
    Matrix (VariableBlockIndex v r) (VariableBlockIndex v r) ℂ :=
  ambientWeightedMatrix M (variableFlatWeights v θ η r e) x + D.submatrix e e

theorem flatOriginalVariableMatrix_measurable {ι : Type*} (M : ℕ) (v : ℕ → ℕ)
    (θ : (k : ℕ) → Fin (v k) → Fin (v k) → ℝ) (η : Matrix ι ι ℝ) (D : Matrix ι ι ℂ)
    (r : ℕ) (e : VariableBlockIndex v r ↪ ι) :
    Measurable (flatOriginalVariableMatrix M v θ η D r e) := by
  have h : Continuous (flatOriginalVariableMatrix M v θ η D r e) := by
    unfold flatOriginalVariableMatrix ambientWeightedMatrix
    fun_prop
  exact h.measurable

theorem ambient_variable_matrix_eq_flat_comp {ι : Type*} (M : ℕ) (hM : 0 < M) (v : ℕ → ℕ)
    (θ : (k : ℕ) → Fin (v k) → Fin (v k) → ℝ) (η : Matrix ι ι ℝ) (D : Matrix ι ι ℂ)
    (r : ℕ) (e : VariableBlockIndex v r ↪ ι) (hZero : VariableDiagonalWeightsZero v η r e)
    (hPos : ∀ k < r, 0 < v k) :
    ambientNormalizedVariableMatrix M v θ r (variableRawOutsideData M v r e η D) =
      flatOriginalVariableMatrix M v θ η D r e ∘ variableFlatLabels v r e := by
  funext z
  exact ambient_variable_matrix_flat_identity M hM v θ η D r e hZero hPos z

theorem original_variable_matrix_map_eq_flat {F ι : Type*} [Fintype ι]
    (laws : F → RealEntryLaw) (outside : ι → ι → RealEntryLaw)
    (M : ℕ) (hM : 0 < M) (v : ℕ → ℕ)
    (tags : (k : ℕ) → Fin (v k) → Fin (v k) → F)
    (θ : (k : ℕ) → Fin (v k) → Fin (v k) → ℝ) (η : Matrix ι ι ℝ) (D : Matrix ι ι ℂ)
    (r : ℕ) (e : VariableBlockIndex v r ↪ ι) (hZero : VariableDiagonalWeightsZero v η r e)
    (hPos : ∀ k < r, 0 < v k) :
    Measure.map (ambientNormalizedVariableMatrix M v θ r (variableRawOutsideData M v r e η D))
      (originalVariableBlockLaw (Measure.pi (fun i => Measure.pi (fun j => (outside i j).law))) laws v tags r) =
    Measure.map (flatOriginalVariableMatrix M v θ η D r e)
      (Measure.pi (fun i => Measure.pi (fun j => (variableFlatEntryLaw laws outside v tags r e i j).law))) := by
  have hMP := variableFlatLabels_measurePreserving laws outside v tags r e
  rw [ambient_variable_matrix_eq_flat_comp M hM v θ η D r e hZero hPos,
    ← Measure.map_map (flatOriginalVariableMatrix_measurable M v θ η D r e) hMP.measurable, hMP.map_eq]

theorem original_variable_matrix_event_probability_eq_flat {F ι : Type*} [Fintype ι]
    (laws : F → RealEntryLaw) (outside : ι → ι → RealEntryLaw)
    (M : ℕ) (hM : 0 < M) (v : ℕ → ℕ)
    (tags : (k : ℕ) → Fin (v k) → Fin (v k) → F)
    (θ : (k : ℕ) → Fin (v k) → Fin (v k) → ℝ) (η : Matrix ι ι ℝ) (D : Matrix ι ι ℂ)
    (r : ℕ) (e : VariableBlockIndex v r ↪ ι) (hZero : VariableDiagonalWeightsZero v η r e)
    (hPos : ∀ k < r, 0 < v k)
    (E : Set (Matrix (VariableBlockIndex v r) (VariableBlockIndex v r) ℂ)) (hE : MeasurableSet E) :
    (originalVariableBlockLaw (Measure.pi (fun i => Measure.pi (fun j => (outside i j).law))) laws v tags r).real
      {z | ambientNormalizedVariableMatrix M v θ r (variableRawOutsideData M v r e η D) z ∈ E} =
    (Measure.pi (fun i => Measure.pi (fun j => (variableFlatEntryLaw laws outside v tags r e i j).law))).real
      {x | flatOriginalVariableMatrix M v θ η D r e x ∈ E} := by
  have hMP := variableFlatLabels_measurePreserving laws outside v tags r e
  have hPE := (flatOriginalVariableMatrix_measurable M v θ η D r e) hE
  have hEq := congrArg ENNReal.toReal (hMP.measure_preimage hPE.nullMeasurableSet)
  have hIdentity := ambient_variable_matrix_eq_flat_comp M hM v θ η D r e hZero hPos
  rw [hIdentity]
  exact hEq

end PeriodicBands
