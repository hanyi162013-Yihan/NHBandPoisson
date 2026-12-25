module

public import PeriodicBands.ComplexOmittedRowDistances
public import PeriodicBands.AllSupportRowDistances
public import PeriodicBands.InverseGramImageBound
public import PeriodicBands.SparseSupportExtension

/-! # Simultaneous complex row distances on every coordinate support -/

@[expose] public section
noncomputable section
open MeasureTheory EllipticLaw.Section4 Matrix
open scoped BigOperators ComplexOrder
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4000000

def BadComplexScaledRowSupports {m n k : ℕ} (s a : ℝ) (θ : Fin m → Fin n → ℂ)
    (D : Matrix (Fin m) (Fin n) ℂ) : Set (Fin m → Fin n → ℂ) :=
  {x | ∃ c : Fin (k + 1) ↪o Fin m,
    (fun i => x (c i)) ∈ BadComplexScaledRowDistances s a (fun i => θ (c i)) (D.submatrix c id)}

theorem badComplexScaledRowSupports_measurableSet {m n k : ℕ} (s a : ℝ) (θ : Fin m → Fin n → ℂ)
    (D : Matrix (Fin m) (Fin n) ℂ) : MeasurableSet (BadComplexScaledRowSupports (k := k) s a θ D) := by
  classical
  unfold BadComplexScaledRowSupports
  simp only [Set.ofPred_exists]
  apply MeasurableSet.iUnion
  intro c
  exact (Measurable.of_eval (fun i => measurable_pi_apply (c i)))
    (badComplexScaledRowDistances_measurableSet s a (fun i => θ (c i)) (D.submatrix c id))

theorem ComplexWeightedOrthogonalRowBound.all_support_row_failure_probability
    {F : Type*} {laws : F → CenteredUnitLaw} {ell L a : ℝ}
    (hSmall : ComplexWeightedOrthogonalRowBound laws ell L a) {m n k : ℕ} {s : ℝ} (hs : 0 < s)
    (tags : Fin m → Fin n → F) (θ : Fin m → Fin n → ℂ)
    (hθ : ∀ i j, ‖θ i j‖ ∈ Set.Icc ell L) (D : Matrix (Fin m) (Fin n) ℂ) :
    (Measure.pi (fun i : Fin m => Measure.pi (fun j => (laws (tags i j)).law))).real
      (BadComplexScaledRowSupports (k := k) s a θ D) ≤
        (m.choose (k + 1) : ℝ) * ((k + 1 : ℕ) * (3 * Real.exp (-a * (n - k : ℕ)))) := by
  classical
  let ν := Measure.pi (fun i : Fin m => Measure.pi (fun j => (laws (tags i j)).law))
  let E := fun c : Fin (k + 1) ↪o Fin m =>
    {x : Fin m → Fin n → ℂ |
      (fun i => x (c i)) ∈ BadComplexScaledRowDistances s a (fun i => θ (c i)) (D.submatrix c id)}
  have hEach (c : Fin (k + 1) ↪o Fin m) : ν.real (E c) ≤
      (k + 1 : ℕ) * (3 * Real.exp (-a * (n - k : ℕ))) := by
    have hMP := independent_coordinate_restriction_measurePreserving
      (fun i : Fin m => Measure.pi (fun j => (laws (tags i j)).law)) c c.injective
    have hEq := congrArg ENNReal.toReal (hMP.measure_preimage
      (badComplexScaledRowDistances_measurableSet s a (fun i => θ (c i)) (D.submatrix c id)).nullMeasurableSet)
    change ν.real ((fun x : Fin m → Fin n → ℂ => fun i => x (c i)) ⁻¹'
      BadComplexScaledRowDistances s a (fun i => θ (c i)) (D.submatrix c id)) ≤ _
    rw [show ν.real _ = (Measure.pi (fun i : Fin (k + 1) =>
      Measure.pi (fun j => (laws (tags (c i) j)).law))).real
        (BadComplexScaledRowDistances s a (fun i => θ (c i)) (D.submatrix c id)) from hEq]
    exact hSmall.scaled_row_failure_probability hs (fun i => tags (c i)) (fun i => θ (c i))
      (fun i j => hθ (c i) j) (D.submatrix c id)
  change ν.real {x | ∃ c, x ∈ E c} ≤ _
  simp only [Set.ofPred_exists]
  apply (measureReal_iUnion_fintype_le E).trans
  have hSum := Finset.sum_le_sum (s := Finset.univ) (fun c _ => hEach c)
  simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ordered_coordinate_support_card] using hSum

theorem good_complex_row_supports_sparse_adjoint_image {m n k : ℕ} (hkm : k + 1 ≤ m) (hkn : k < n)
    {s a : ℝ} (hs : 0 < s) (ha : 0 < a) (θ : Fin m → Fin n → ℂ)
    (D : Matrix (Fin m) (Fin n) ℂ) (x : Fin m → Fin n → ℂ)
    (hx : x ∉ BadComplexScaledRowSupports (k := k) s a θ D) :
    SparseImageLowerBound ((complexPhysicalMatrix s θ D x).toEuclideanLin.adjoint.toContinuousLinearMap)
      (k + 1) (a * Real.sqrt (((n - k : ℕ) : ℝ) / s) / Real.sqrt (k + 1 : ℕ)) := by
  classical
  let M := complexPhysicalMatrix s θ D x
  let τ := a * Real.sqrt (((n - k : ℕ) : ℝ) / s)
  have hτ : 0 < τ := mul_pos ha (Real.sqrt_pos.mpr (div_pos (by exact_mod_cast Nat.sub_pos_of_lt hkn) hs))
  apply coordinate_inclusion_bounds_give_sparse_image_bound hkm
  intro c z
  let y := fun i : Fin (k + 1) => x (c i)
  let row := fun i => complexPhysicalRow s (θ (c i)) ((D.submatrix c id) i)
  let A := complexPhysicalMatrix s (fun i => θ (c i)) (D.submatrix c id) y
  have hDistance : ∀ i : Fin (k + 1), τ ≤
      ‖greedyProjectionResidual (fullOmittedRowProjection row i y) (row i (y i))‖ := by
    intro i
    by_contra hi
    exact hx ⟨c, i, lt_of_not_ge hi⟩
  have hGram := separated_row_projections_inverse_gram_bound A
    (fun i => fullOmittedRowProjection row i y) (fun i => omittedRowProjection_is_projection row i _)
    (fun i j hij => fullOmittedRowProjection_fixes_other_row row i j hij y) hτ hDistance
  have hLower := separated_rows_adjoint_image_lower (by omega : 0 < k + 1) A hτ hGram.1
    (by simpa only [Fintype.card_fin] using hGram.2) z
  have hA : M.submatrix c.toEmbedding id = A := rfl
  have hFactor := row_restriction_adjoint_factor c.toEmbedding M
  rw [hA] at hFactor
  rw [hFactor] at hLower
  change τ / Real.sqrt (k + 1 : ℕ) * ‖z‖ ≤ ‖M.toEuclideanLin.adjoint (extendCoordinates c.toEmbedding z)‖
  change τ / Real.sqrt (k + 1 : ℕ) * ‖z‖ ≤ ‖M.toEuclideanLin.adjoint (extendCoordinates c.toEmbedding z)‖ at hLower
  exact hLower

end PeriodicBands
