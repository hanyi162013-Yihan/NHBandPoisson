module

public import PeriodicBands.ComplexAllSupportRowDistances
public import PeriodicBands.ComplexEntryConjugation
public import PeriodicBands.OriginalArrayTranspose

/-! # Complex column supports under the exact conjugate-transposed entry law -/

@[expose] public section
noncomputable section
open MeasureTheory Matrix EllipticLaw.Section4
open scoped BigOperators ComplexConjugate
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

theorem complex_physical_matrix_conjTranspose {m n : ℕ} {s : ℝ} (hs : 0 < s)
    (θ D x : Matrix (Fin m) (Fin n) ℂ) :
    (complexPhysicalMatrix s θ D x).conjTranspose =
      complexPhysicalMatrix s (fun j i => conj (θ i j)) D.conjTranspose (fun j i => conj (x i j)) := by
  ext i j
  simp only [Matrix.conjTranspose_apply, complexPhysicalMatrix, complex_physical_row_apply hs,
    Complex.star_def, map_add, map_div₀, map_mul, Complex.conj_ofReal]

theorem complex_array_adjoint_measurePreserving {ι κ : Type*} [Fintype ι] [Fintype κ]
    (laws : ι → κ → CenteredUnitLaw) :
    MeasurePreserving (fun x : ι → κ → ℂ => fun j i => conj (x i j))
      (Measure.pi (fun i => Measure.pi (fun j => (laws i j).law)))
      (Measure.pi (fun j => Measure.pi (fun i => (conjugateComplexEntryLaw (laws i j)).law))) := by
  have hConj := measurePreserving_pi _ _ (fun i : ι => measurePreserving_pi _ _
    (fun j : κ => conjugate_complex_entry_measurePreserving (laws i j)))
  exact (original_array_transpose_measurePreserving (fun i j => (conjugateComplexEntryLaw (laws i j)).law)).comp hConj

def BadComplexScaledColumnSupports {m n k : ℕ} (s a : ℝ) (θ D : Matrix (Fin m) (Fin n) ℂ) :
    Set (Fin m → Fin n → ℂ) :=
  {x | (fun j i => conj (x i j)) ∈ BadComplexScaledRowSupports (k := k) s a
    (fun j i => conj (θ i j)) D.conjTranspose}

theorem badComplexScaledColumnSupports_measurableSet {m n k : ℕ} (s a : ℝ)
    (θ D : Matrix (Fin m) (Fin n) ℂ) : MeasurableSet (BadComplexScaledColumnSupports (k := k) s a θ D) := by
  have hRead : Measurable (fun x : Fin m → Fin n → ℂ => fun j i => conj (x i j)) := by fun_prop
  exact hRead (badComplexScaledRowSupports_measurableSet s a (fun j i => conj (θ i j)) D.conjTranspose)

theorem complex_all_support_column_failure_probability
    {F : Type*} {laws : F → CenteredUnitLaw} {ell L a : ℝ}
    (hSmall : ComplexWeightedOrthogonalRowBound (fun f => conjugateComplexEntryLaw (laws f)) ell L a)
    {m n k : ℕ} {s : ℝ} (hs : 0 < s) (tags : Fin m → Fin n → F)
    (θ : Matrix (Fin m) (Fin n) ℂ) (hθ : ∀ i j, ‖θ i j‖ ∈ Set.Icc ell L)
    (D : Matrix (Fin m) (Fin n) ℂ) :
    (Measure.pi (fun i : Fin m => Measure.pi (fun j => (laws (tags i j)).law))).real
      (BadComplexScaledColumnSupports (k := k) s a θ D) ≤
      (n.choose (k + 1) : ℝ) * ((k + 1 : ℕ) * (3 * Real.exp (-a * (m - k : ℕ)))) := by
  have hMP := complex_array_adjoint_measurePreserving (fun i j => laws (tags i j))
  have hEq := congrArg ENNReal.toReal (hMP.measure_preimage
    (badComplexScaledRowSupports_measurableSet (k := k) s a (fun j i => conj (θ i j)) D.conjTranspose).nullMeasurableSet)
  change (Measure.pi _).real ((fun x : Fin m → Fin n → ℂ => fun j i => conj (x i j)) ⁻¹'
    BadComplexScaledRowSupports (k := k) s a (fun j i => conj (θ i j)) D.conjTranspose) ≤ _
  rw [show (Measure.pi _).real _ =
    (Measure.pi (fun j : Fin n => Measure.pi (fun i => (conjugateComplexEntryLaw (laws (tags i j))).law))).real
      (BadComplexScaledRowSupports (k := k) s a (fun j i => conj (θ i j)) D.conjTranspose) from hEq]
  exact hSmall.all_support_row_failure_probability hs (fun j i => tags i j) (fun j i => conj (θ i j))
    (fun j i => by simpa only [Complex.norm_conj] using hθ i j) D.conjTranspose

theorem good_complex_column_supports_sparse_image {m n k : ℕ} (hkn : k + 1 ≤ n) (hkm : k < m)
    {s a : ℝ} (hs : 0 < s) (ha : 0 < a) (θ D x : Matrix (Fin m) (Fin n) ℂ)
    (hx : x ∉ BadComplexScaledColumnSupports (k := k) s a θ D) :
    SparseImageLowerBound ((complexPhysicalMatrix s θ D x).toEuclideanLin.toContinuousLinearMap)
      (k + 1) (a * Real.sqrt (((m - k : ℕ) : ℝ) / s) / Real.sqrt (k + 1 : ℕ)) := by
  have h := good_complex_row_supports_sparse_adjoint_image hkn hkm hs ha (fun j i => conj (θ i j))
    D.conjTranspose (fun j i => conj (x i j)) hx
  rw [← complex_physical_matrix_conjTranspose hs, Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
    LinearMap.adjoint_adjoint] at h
  exact h

theorem finite_family_complex_all_support_column_bound
    {F : Type*} [Fintype F] [Nonempty F] (laws : F → CenteredUnitLaw)
    {ell L : ℝ} (hell : 0 < ell) (hL : 0 < L) :
    ∃ a : ℝ, 0 < a ∧ ∀ m n k : ℕ, ∀ s : ℝ, 0 < s →
      ∀ tags : Fin m → Fin n → F, ∀ θ D : Matrix (Fin m) (Fin n) ℂ,
      (∀ i j, ‖θ i j‖ ∈ Set.Icc ell L) →
      (Measure.pi (fun i : Fin m => Measure.pi (fun j => (laws (tags i j)).law))).real
        (BadComplexScaledColumnSupports (k := k) s a θ D) ≤
        (n.choose (k + 1) : ℝ) * ((k + 1 : ℕ) * (3 * Real.exp (-a * (m - k : ℕ)))) := by
  obtain ⟨a, ha, hSmall⟩ := finite_family_complex_weighted_orthogonal_row_bound
    (fun f => conjugateComplexEntryLaw (laws f)) hell hL
  exact ⟨a, ha, fun _ _ _ _ hs tags θ D hθ => complex_all_support_column_failure_probability hSmall hs tags θ hθ D⟩

end PeriodicBands
