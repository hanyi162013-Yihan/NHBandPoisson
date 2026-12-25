module

public import PeriodicBands.AllSupportRowDistances
public import PeriodicBands.OriginalArrayTranspose

/-! # Polynomial sparse-image bounds from original column-distance tests

Conjugate transposition preserves the real original noise and transposes
the exact nonidentical product law. Thus all sparse column supports enjoy
the same inverse-Gram image bound, also in deleted-row rectangles.
-/

@[expose] public section
noncomputable section
open MeasureTheory Matrix
open scoped BigOperators
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4000000

theorem physicalOriginalMatrix_conjTranspose {m n : ℕ} {s : ℝ} (hs : 0 < s)
    (θ : Fin m → Fin n → ℝ) (D : Matrix (Fin m) (Fin n) ℂ) (x : Fin m → Fin n → ℝ) :
    (physicalOriginalMatrix s θ D x).conjTranspose =
      physicalOriginalMatrix s (fun j i => θ i j) D.conjTranspose (fun j i => x i j) := by
  ext i j
  simp only [Matrix.conjTranspose_apply, physicalOriginalMatrix, physicalOriginalRow_apply hs,
    star_add, Complex.star_def, Complex.conj_ofReal]

def BadScaledColumnSupports {m n k : ℕ} (s a : ℝ) (θ : Fin m → Fin n → ℝ)
    (D : Matrix (Fin m) (Fin n) ℂ) : Set (Fin m → Fin n → ℝ) :=
  {x | (fun j i => x i j) ∈ BadScaledRowSupports (k := k) s a (fun j i => θ i j) D.conjTranspose}

theorem badScaledColumnSupports_measurableSet {m n k : ℕ} (s a : ℝ) (θ : Fin m → Fin n → ℝ)
    (D : Matrix (Fin m) (Fin n) ℂ) : MeasurableSet (BadScaledColumnSupports (k := k) s a θ D) :=
  (Measurable.of_eval (fun j => Measurable.of_eval (fun i => (measurable_pi_apply j).comp (measurable_pi_apply i))))
    (badScaledRowSupports_measurableSet s a (fun j i => θ i j) D.conjTranspose)

theorem OriginalOrthogonalRowBound.all_support_column_failure_probability
    {F : Type*} {laws : F → RealEntryLaw} {ell L a : ℝ}
    (hSmall : OriginalOrthogonalRowBound laws ell L a) {m n k : ℕ} {s : ℝ} (hs : 0 < s)
    (tags : Fin m → Fin n → F) (θ : Fin m → Fin n → ℝ)
    (hθ : ∀ i j, θ i j ∈ Set.Icc ell L) (D : Matrix (Fin m) (Fin n) ℂ) :
    (Measure.pi (fun i : Fin m => Measure.pi (fun j => (laws (tags i j)).law))).real
      (BadScaledColumnSupports (k := k) s a θ D) ≤
        (n.choose (k + 1) : ℝ) * ((k + 1 : ℕ) * (3 * Real.exp (-a * (m - k : ℕ)))) := by
  have hMP := original_array_transpose_measurePreserving (fun i j => (laws (tags i j)).law)
  have hEq := congrArg ENNReal.toReal (hMP.measure_preimage
    (badScaledRowSupports_measurableSet (k := k) s a (fun j i => θ i j) D.conjTranspose).nullMeasurableSet)
  change (Measure.pi _).real ((fun x : Fin m → Fin n → ℝ => fun j i => x i j) ⁻¹'
    BadScaledRowSupports (k := k) s a (fun j i => θ i j) D.conjTranspose) ≤ _
  rw [show (Measure.pi _).real _ =
    (Measure.pi (fun j : Fin n => Measure.pi (fun i => (laws (tags i j)).law))).real
      (BadScaledRowSupports (k := k) s a (fun j i => θ i j) D.conjTranspose) from hEq]
  exact hSmall.all_support_row_failure_probability hs (fun j i => tags i j) (fun j i => θ i j)
    (fun j i => hθ i j) D.conjTranspose

theorem good_column_supports_sparse_image {m n k : ℕ} (hkn : k + 1 ≤ n) (hkm : k < m)
    {s a : ℝ} (hs : 0 < s) (ha : 0 < a) (θ : Fin m → Fin n → ℝ)
    (D : Matrix (Fin m) (Fin n) ℂ) (x : Fin m → Fin n → ℝ)
    (hx : x ∉ BadScaledColumnSupports (k := k) s a θ D) :
    SparseImageLowerBound ((physicalOriginalMatrix s θ D x).toEuclideanLin.toContinuousLinearMap)
      (k + 1) (a * Real.sqrt (((m - k : ℕ) : ℝ) / s) / Real.sqrt (k + 1 : ℕ)) := by
  have h := good_row_supports_sparse_adjoint_image hkn hkm hs ha (fun j i => θ i j)
    D.conjTranspose (fun j i => x i j) hx
  rw [← physicalOriginalMatrix_conjTranspose hs, Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
    LinearMap.adjoint_adjoint] at h
  exact h

end PeriodicBands
