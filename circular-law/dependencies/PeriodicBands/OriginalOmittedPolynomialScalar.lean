module

public import PeriodicBands.OmittedScalarProbability
public import PeriodicBands.PolynomialSparseImage
public import PeriodicBands.OriginalNoisePolynomialCutoff
public import PeriodicBands.RowRestrictionOperatorNorm

/-! # Original-law scalar distance with all outside estimates discharged

The explicit good outside event uses sparse column-distance tests and the
polynomial original-noise norm cutoff. Its normal is chosen only after
the other rows are exposed; no measurable normal choice is needed.
-/

@[expose] public section
noncomputable section
open MeasureTheory
open scoped BigOperators Matrix.Norms.L2Operator
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 5000000

theorem original_omitted_polynomial_scalar_probability
    {F : Type*} {laws : F → RealEntryLaw} {ell L a c C B U : ℝ}
    (hProjection : OriginalOrthogonalRowBound laws ell L a) (ha : 0 < a)
    (hScalar : WeightedComplexPatternConcentration laws ell c C) (hC : 0 ≤ C)
    (hB : 0 ≤ B) (hU : 0 ≤ U) {n w k : ℕ} (hn : n < w) (hkn : k < n)
    (hkw : k + 1 ≤ w) (hGap : (w : ℝ) / 2 ≤ (n - k : ℕ))
    (tags : Fin (n + 1) → Fin w → F) (θ : Fin (n + 1) → Fin w → ℝ)
    (hθ : ∀ i j, θ i j ∈ Set.Icc ell L) (hθB : ∀ i j, θ i j ^ 2 ≤ B)
    (D : Matrix (Fin (n + 1)) (Fin w) ℂ) (hD : ‖D‖ ≤ U) (i : Fin (n + 1)) :
    (Measure.pi (fun i : Fin (n + 1) => Measure.pi (fun j => (laws (tags i j)).law))).real
      {x | ‖greedyProjectionResidual
        (fullOmittedRowProjection (fun j => physicalOriginalRow (w : ℝ) (θ j) (D j)) i x)
        (physicalOriginalRow (w : ℝ) (θ i) (D i) (x i))‖ <
          c * sparseNormalScale w (a / (2 * Real.sqrt w)) (U + (w : ℝ) ^ 2) / Real.sqrt w} ≤
      (w.choose (k + 1) : ℝ) * ((k + 1 : ℕ) * (3 * Real.exp (-a * (n - k : ℕ)))) +
        B / (w : ℝ) ^ 3 + C / Real.sqrt (k + 1 : ℕ) := by
  classical
  have hw : 0 < w := by omega
  have hwR : (0 : ℝ) < w := by exact_mod_cast hw
  let θr := fun j : Fin n => θ (i.succAbove j)
  let Dr := D.submatrix i.succAbove id
  let tagsr := fun j : Fin n => tags (i.succAbove j)
  let ν := Measure.pi (fun j : Fin n => Measure.pi (fun l => (laws (tagsr j l)).law))
  let Bad₁ := BadScaledColumnSupports (k := k) (w : ℝ) a θr Dr
  let Bad₂ : Set (Fin n → Fin w → ℝ) := {y | (w : ℝ) ^ 2 < ‖originalRectangularNoise θr y‖}
  let Good := (Bad₁ ∪ Bad₂)ᶜ
  have hBad₁ : MeasurableSet Bad₁ := badScaledColumnSupports_measurableSet _ _ _ _
  have hNoiseContinuous : Continuous (fun y : Fin n → Fin w → ℝ => originalRectangularNoise θr y) := by
    unfold originalRectangularNoise
    fun_prop
  have hBad₂ : MeasurableSet Bad₂ := measurableSet_lt measurable_const hNoiseContinuous.norm.measurable
  have hGood : MeasurableSet Good := (hBad₁.union hBad₂).compl
  have hOutsideBad : ν.real Goodᶜ ≤
      (w.choose (k + 1) : ℝ) * ((k + 1 : ℕ) * (3 * Real.exp (-a * (n - k : ℕ)))) + B / (w : ℝ) ^ 3 := by
    rw [show Goodᶜ = Bad₁ ∪ Bad₂ from compl_compl _]
    apply (measureReal_union_le _ _).trans
    exact add_le_add
      (hProjection.all_support_column_failure_probability hwR tagsr θr (fun j l => hθ (i.succAbove j) l) Dr)
      (original_noise_polynomial_norm_cutoff hw hn.le (fun j l => laws (tagsr j l)) θr hB
        (fun j l => hθB (i.succAbove j) l))
  have hγ : 0 < a / (2 * Real.sqrt (w : ℝ)) := by positivity
  have hM : 0 ≤ U + (w : ℝ) ^ 2 := add_nonneg hU (sq_nonneg _)
  have hSparse (y : Fin n → Fin w → ℝ) (hy : y ∈ Good) :
      SparseImageLowerBound ((omittedPhysicalMatrix (w : ℝ) θ D i y).toEuclideanLin.toContinuousLinearMap)
        (k + 1) (a / (2 * Real.sqrt w)) := by
    have hNo : y ∉ Bad₁ := fun h => hy (Or.inl h)
    exact sparse_image_lower_bound_mono _ (sparse_distance_image_scale hw hkw hGap ha)
      (good_column_supports_sparse_image hkw hkn hwR ha θr Dr y hNo)
  have hNorm (y : Fin n → Fin w → ℝ) (hy : y ∈ Good) :
      ‖omittedPhysicalMatrix (w : ℝ) θ D i y‖ ≤ U + (w : ℝ) ^ 2 := by
    have hNoise : ‖originalRectangularNoise θr y‖ ≤ (w : ℝ) ^ 2 := by
      exact le_of_not_gt (fun h => hy (Or.inr h))
    have hDr : ‖Dr‖ ≤ U := (row_restriction_operator_norm_le
      (⟨i.succAbove, Fin.succAbove_right_injective⟩ : Fin n ↪ Fin (n + 1)) D).trans hD
    change ‖physicalOriginalMatrix (w : ℝ) θr Dr y‖ ≤ _
    rw [physicalOriginalMatrix_eq_noise_add hw]
    exact (norm_add_le _ _).trans (by linarith)
  exact (hScalar.omitted_row_scalar_probability hC hn (by omega) hwR hγ hM tags θ
    (fun i j => (hθ i j).1) D i Good hGood hSparse hNorm).trans (add_le_add hOutsideBad le_rfl)

end PeriodicBands
