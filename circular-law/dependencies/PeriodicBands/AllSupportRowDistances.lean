module

public import PeriodicBands.ArbitraryScaleRowDistances
public import PeriodicBands.InverseGramImageBound
public import PeriodicBands.SparseSupportExtension

/-! # Original row distances simultaneously on all sparse supports

Every support has the same original-law bound, and the number of ordered
coordinate supports is exactly the binomial coefficient.
-/

@[expose] public section
noncomputable section
open MeasureTheory Matrix
open scoped BigOperators ComplexOrder
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4000000

theorem ordered_coordinate_support_card (m r : ℕ) :
    Fintype.card (Fin r ↪o Fin m) = m.choose r := by
  have h := Fintype.card_congr (Set.powersetCard.ofFinEmbEquiv (I := Fin m) (n := r))
  have hCard := Set.powersetCard.card (α := Fin m) (n := r)
  rw [h]
  simpa only [Nat.card_eq_fintype_card, Fintype.card_fin] using hCard

def BadScaledRowSupports {m n k : ℕ} (s a : ℝ) (θ : Fin m → Fin n → ℝ)
    (D : Matrix (Fin m) (Fin n) ℂ) : Set (Fin m → Fin n → ℝ) :=
  {x | ∃ c : Fin (k + 1) ↪o Fin m,
    (fun i => x (c i)) ∈ BadScaledRowDistances s a (fun i => θ (c i)) (D.submatrix c id)}

theorem badScaledRowSupports_measurableSet {m n k : ℕ} (s a : ℝ) (θ : Fin m → Fin n → ℝ)
    (D : Matrix (Fin m) (Fin n) ℂ) : MeasurableSet (BadScaledRowSupports (k := k) s a θ D) := by
  classical
  unfold BadScaledRowSupports
  simp only [Set.ofPred_exists]
  apply MeasurableSet.iUnion
  intro c
  exact (Measurable.of_eval (fun i => measurable_pi_apply (c i)))
    (badScaledRowDistances_measurableSet s a (fun i => θ (c i)) (D.submatrix c id))

theorem OriginalOrthogonalRowBound.all_support_row_failure_probability
    {F : Type*} {laws : F → RealEntryLaw} {ell L a : ℝ}
    (hSmall : OriginalOrthogonalRowBound laws ell L a) {m n k : ℕ} {s : ℝ} (hs : 0 < s)
    (tags : Fin m → Fin n → F) (θ : Fin m → Fin n → ℝ)
    (hθ : ∀ i j, θ i j ∈ Set.Icc ell L) (D : Matrix (Fin m) (Fin n) ℂ) :
    (Measure.pi (fun i : Fin m => Measure.pi (fun j => (laws (tags i j)).law))).real
      (BadScaledRowSupports (k := k) s a θ D) ≤
        (m.choose (k + 1) : ℝ) * ((k + 1 : ℕ) * (3 * Real.exp (-a * (n - k : ℕ)))) := by
  classical
  let ν := Measure.pi (fun i : Fin m => Measure.pi (fun j => (laws (tags i j)).law))
  let E := fun c : Fin (k + 1) ↪o Fin m =>
    {x : Fin m → Fin n → ℝ |
      (fun i => x (c i)) ∈ BadScaledRowDistances s a (fun i => θ (c i)) (D.submatrix c id)}
  have hEach (c : Fin (k + 1) ↪o Fin m) : ν.real (E c) ≤
      (k + 1 : ℕ) * (3 * Real.exp (-a * (n - k : ℕ))) := by
    have hMP := independent_coordinate_restriction_measurePreserving
      (fun i : Fin m => Measure.pi (fun j => (laws (tags i j)).law)) c c.injective
    have hEq := congrArg ENNReal.toReal (hMP.measure_preimage
      (badScaledRowDistances_measurableSet s a (fun i => θ (c i)) (D.submatrix c id)).nullMeasurableSet)
    change ν.real ((fun x : Fin m → Fin n → ℝ => fun i => x (c i)) ⁻¹'
      BadScaledRowDistances s a (fun i => θ (c i)) (D.submatrix c id)) ≤ _
    rw [show ν.real _ = (Measure.pi (fun i : Fin (k + 1) =>
      Measure.pi (fun j => (laws (tags (c i) j)).law))).real
        (BadScaledRowDistances s a (fun i => θ (c i)) (D.submatrix c id)) from hEq]
    exact hSmall.scaled_row_failure_probability hs (fun i => tags (c i)) (fun i => θ (c i))
      (fun i j => hθ (c i) j) (D.submatrix c id)
  change ν.real {x | ∃ c, x ∈ E c} ≤ _
  simp only [Set.ofPred_exists]
  apply (measureReal_iUnion_fintype_le E).trans
  have hSum := Finset.sum_le_sum (s := Finset.univ) (fun c _ => hEach c)
  simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ordered_coordinate_support_card] using hSum

theorem good_row_supports_sparse_adjoint_image {m n k : ℕ} (hkm : k + 1 ≤ m) (hkn : k < n)
    {s a : ℝ} (hs : 0 < s) (ha : 0 < a) (θ : Fin m → Fin n → ℝ)
    (D : Matrix (Fin m) (Fin n) ℂ) (x : Fin m → Fin n → ℝ)
    (hx : x ∉ BadScaledRowSupports (k := k) s a θ D) :
    SparseImageLowerBound ((physicalOriginalMatrix s θ D x).toEuclideanLin.adjoint.toContinuousLinearMap)
      (k + 1) (a * Real.sqrt (((n - k : ℕ) : ℝ) / s) / Real.sqrt (k + 1 : ℕ)) := by
  classical
  let M := physicalOriginalMatrix s θ D x
  let τ := a * Real.sqrt (((n - k : ℕ) : ℝ) / s)
  have hτ : 0 < τ := mul_pos ha (Real.sqrt_pos.mpr (div_pos (by exact_mod_cast Nat.sub_pos_of_lt hkn) hs))
  apply coordinate_inclusion_bounds_give_sparse_image_bound hkm
  intro c z
  let y := fun i : Fin (k + 1) => x (c i)
  let row := fun i => physicalOriginalRow s (θ (c i)) ((D.submatrix c id) i)
  let A := physicalOriginalMatrix s (fun i => θ (c i)) (D.submatrix c id) y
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
