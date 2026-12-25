module

public import PeriodicBands.ComplexVariableFlatBlockAlgebra

public import PeriodicBands.VariableFlatMatrixLaw

public import PeriodicBands.VariableMatrixSpectralEvent

/-! # Equality of the assembled original law and the flat original matrix law -/

@[expose] public section
noncomputable section
open EllipticLaw.Section4
open MeasureTheory
open scoped Matrix.Norms.L2Operator
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 6000000

def complexFlatVariableLaw {F ι : Type*} (laws : F → CenteredUnitLaw) (outside : ι → ι → CenteredUnitLaw)
    (v : ℕ → ℕ) (tags : (k : ℕ) → Fin (v k) → Fin (v k) → F) (r : ℕ)
    (e : VariableBlockIndex v r ↪ ι) : Measure (VariableBlockIndex v r → VariableBlockIndex v r → ℂ) :=
  Measure.pi (fun i => Measure.pi (fun j => (complexVariableFlatEntryLaw laws outside v tags r e i j).law))

instance complexFlatVariableLaw_isProbabilityMeasure {F ι : Type*} (laws : F → CenteredUnitLaw)
    (outside : ι → ι → CenteredUnitLaw) (v : ℕ → ℕ)
    (tags : (k : ℕ) → Fin (v k) → Fin (v k) → F) (r : ℕ) (e : VariableBlockIndex v r ↪ ι) :
    IsProbabilityMeasure (complexFlatVariableLaw laws outside v tags r e) := by
  unfold complexFlatVariableLaw
  infer_instance

def complexFlatVariableMatrix {ι : Type*} (M : ℕ) (v : ℕ → ℕ)
    (θ : (k : ℕ) → Fin (v k) → Fin (v k) → ℂ) (η : Matrix ι ι ℂ) (D : Matrix ι ι ℂ)
    (r : ℕ) (e : VariableBlockIndex v r ↪ ι)
    (x : Matrix (VariableBlockIndex v r) (VariableBlockIndex v r) ℂ) :
    Matrix (VariableBlockIndex v r) (VariableBlockIndex v r) ℂ :=
  ambientComplexWeightedMatrix M (complexVariableFlatWeights v θ η r e) x + D.submatrix e e

theorem complexFlatVariableMatrix_measurable {ι : Type*} (M : ℕ) (v : ℕ → ℕ)
    (θ : (k : ℕ) → Fin (v k) → Fin (v k) → ℂ) (η : Matrix ι ι ℂ) (D : Matrix ι ι ℂ)
    (r : ℕ) (e : VariableBlockIndex v r ↪ ι) :
    Measurable (complexFlatVariableMatrix M v θ η D r e) := by
  have h : Continuous (complexFlatVariableMatrix M v θ η D r e) := by
    unfold complexFlatVariableMatrix ambientComplexWeightedMatrix
    fun_prop
  exact h.measurable

theorem ambient_complex_variable_matrix_eq_flat_comp {ι : Type*} (M : ℕ) (hM : 0 < M) (v : ℕ → ℕ)
    (θ : (k : ℕ) → Fin (v k) → Fin (v k) → ℂ) (η : Matrix ι ι ℂ) (D : Matrix ι ι ℂ)
    (r : ℕ) (e : VariableBlockIndex v r ↪ ι) (hZero : ComplexVariableDiagonalWeightsZero v η r e)
    (hPos : ∀ k < r, 0 < v k) :
    complexAmbientVariableMatrix M v θ r (complexVariableRawOutsideData M v r e η D) =
      complexFlatVariableMatrix M v θ η D r e ∘ complexVariableFlatLabels v r e := by
  funext z
  exact ambient_complex_variable_matrix_flat_identity M hM v θ η D r e hZero hPos z

theorem complex_variable_matrix_map_eq_flat {F ι : Type*} [Fintype ι]
    (laws : F → CenteredUnitLaw) (outside : ι → ι → CenteredUnitLaw)
    (M : ℕ) (hM : 0 < M) (v : ℕ → ℕ)
    (tags : (k : ℕ) → Fin (v k) → Fin (v k) → F)
    (θ : (k : ℕ) → Fin (v k) → Fin (v k) → ℂ) (η : Matrix ι ι ℂ) (D : Matrix ι ι ℂ)
    (r : ℕ) (e : VariableBlockIndex v r ↪ ι) (hZero : ComplexVariableDiagonalWeightsZero v η r e)
    (hPos : ∀ k < r, 0 < v k) :
    Measure.map (complexAmbientVariableMatrix M v θ r (complexVariableRawOutsideData M v r e η D))
      (complexVariableBlockLaw (Measure.pi (fun i => Measure.pi (fun j => (outside i j).law))) laws v tags r) =
    Measure.map (complexFlatVariableMatrix M v θ η D r e)
      (Measure.pi (fun i => Measure.pi (fun j => (complexVariableFlatEntryLaw laws outside v tags r e i j).law))) := by
  have hMP := complexVariableFlatLabels_measurePreserving laws outside v tags r e
  rw [ambient_complex_variable_matrix_eq_flat_comp M hM v θ η D r e hZero hPos,
    ← Measure.map_map (complexFlatVariableMatrix_measurable M v θ η D r e) hMP.measurable, hMP.map_eq]

theorem complex_variable_matrix_event_probability_eq_flat {F ι : Type*} [Fintype ι]
    (laws : F → CenteredUnitLaw) (outside : ι → ι → CenteredUnitLaw)
    (M : ℕ) (hM : 0 < M) (v : ℕ → ℕ)
    (tags : (k : ℕ) → Fin (v k) → Fin (v k) → F)
    (θ : (k : ℕ) → Fin (v k) → Fin (v k) → ℂ) (η : Matrix ι ι ℂ) (D : Matrix ι ι ℂ)
    (r : ℕ) (e : VariableBlockIndex v r ↪ ι) (hZero : ComplexVariableDiagonalWeightsZero v η r e)
    (hPos : ∀ k < r, 0 < v k)
    (E : Set (Matrix (VariableBlockIndex v r) (VariableBlockIndex v r) ℂ)) (hE : MeasurableSet E) :
    (complexVariableBlockLaw (Measure.pi (fun i => Measure.pi (fun j => (outside i j).law))) laws v tags r).real
      {z | complexAmbientVariableMatrix M v θ r (complexVariableRawOutsideData M v r e η D) z ∈ E} =
    (Measure.pi (fun i => Measure.pi (fun j => (complexVariableFlatEntryLaw laws outside v tags r e i j).law))).real
      {x | complexFlatVariableMatrix M v θ η D r e x ∈ E} := by
  have hMP := complexVariableFlatLabels_measurePreserving laws outside v tags r e
  have hPE := (complexFlatVariableMatrix_measurable M v θ η D r e) hE
  have hEq := congrArg ENNReal.toReal (hMP.measure_preimage hPE.nullMeasurableSet)
  have hIdentity := ambient_complex_variable_matrix_eq_flat_comp M hM v θ η D r e hZero hPos
  rw [hIdentity]
  exact hEq

end PeriodicBands
