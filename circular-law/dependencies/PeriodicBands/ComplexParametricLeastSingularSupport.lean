module

public import PeriodicBands.ComplexOmittedPolynomialScalar
public import PeriodicBands.ComplexConjugateRowBounds
public import PeriodicBands.LeastSingularWitnessCount
public import PeriodicBands.ManyWitnessProbability
public import PeriodicBands.OriginalArrayTranspose

/-! # The actual complex least-singular estimate with an arbitrary support size -/

@[expose] public section
noncomputable section
open MeasureTheory EllipticLaw.Section4 Filter Matrix
open scoped BigOperators ComplexConjugate Matrix.Norms.L2Operator
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 7000000
attribute [local instance] Classical.propDecidable

theorem complex_least_singular_parametric_support {F : Type*} {laws : F → CenteredUnitLaw}
    {ell L a c C B U p₀ : ℝ}
    (hProjection : ComplexWeightedOrthogonalRowBound laws ell L a)
    (hProjectionConj : ComplexWeightedOrthogonalRowBound (fun f => conjugateComplexEntryLaw (laws f)) ell L a) (ha : 0 < a)
    (hScalar : ComplexWeightedScalarConcentration (fun f => conjugateComplexEntryLaw (laws f)) ell c C) (hC : 0 ≤ C)
    (hB : 0 ≤ B) (hU : 0 ≤ U) {n k : ℕ} (hkn : k < n)
    (hGap : ((n + 1 : ℕ) : ℝ) / 2 ≤ (n - k : ℕ))
    (hFull : ((n + 1).choose (k + 1) : ℝ) *
      ((k + 1 : ℕ) * (3 * Real.exp (-a * (n + 1 - k : ℕ)))) ≤ p₀)
    (hOmitted : ((n + 1).choose (k + 1) : ℝ) *
      ((k + 1 : ℕ) * (3 * Real.exp (-a * (n - k : ℕ)))) ≤ p₀)
    (tags : Fin (n + 1) → Fin (n + 1) → F)
    (θ : Fin (n + 1) → Fin (n + 1) → ℂ) (hθ : ∀ i j, ‖θ i j‖ ∈ Set.Icc ell L)
    (hθB : ∀ i j, ‖θ i j‖ ^ 2 ≤ B) (D : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (hD : ‖D‖ ≤ U) :
    let γ := a / (2 * Real.sqrt (n + 1 : ℕ))
    let β := sparseNormalScale (n + 1) γ (U + (n + 1 : ℕ) ^ (2 : ℕ))
    let p := p₀ + B / (n + 1 : ℕ) ^ (3 : ℕ)
    (Measure.pi (fun i : Fin (n + 1) => Measure.pi (fun j => (laws (tags i j)).law))).real
      {x | matrixSingularValues (complexRectangularNoise θ x + D) n <
        min (γ / 2) (β * (c * β / Real.sqrt (n + 1 : ℕ)))} ≤
      p + ((n + 1 : ℕ) : ℝ) / (k + 1 : ℕ) *
        (p + C / Real.sqrt (k + 1 : ℕ)) := by
  let w := n + 1
  have hw : 0 < w := by dsimp only [w]; omega
  have hwR : (0 : ℝ) < w := by exact_mod_cast hw
  have hnw : n < w := by dsimp only [w]; omega
  have hkw : k + 1 ≤ w := by dsimp only [w]; omega
  change (w.choose (k + 1) : ℝ) * ((k + 1 : ℕ) * (3 * Real.exp (-a * (w - k : ℕ)))) ≤ p₀ at hFull
  change (w.choose (k + 1) : ℝ) * ((k + 1 : ℕ) * (3 * Real.exp (-a * (n - k : ℕ)))) ≤ p₀ at hOmitted
  have hGapFull : (w : ℝ) / 2 ≤ (w - k : ℕ) := hGap.trans (by exact_mod_cast Nat.sub_le_sub_right hnw.le k)
  let γ := a / (2 * Real.sqrt (w : ℝ))
  let M := U + (w : ℝ) ^ 2
  let β := sparseNormalScale w γ M
  let p := p₀ + B / (w : ℝ) ^ 3
  let u := c * β / Real.sqrt (w : ℝ)
  have hγ : 0 < γ := by dsimp only [γ]; positivity
  have hM : 0 ≤ M := add_nonneg hU (sq_nonneg _)
  have hβ : 0 < β := sparseNormalScale_pos hw hγ hM
  let ν := Measure.pi (fun i : Fin w => Measure.pi (fun j => (laws (tags i j)).law))
  let rowT := fun i : Fin w => complexPhysicalRow (w : ℝ) (fun j => conj (θ j i)) (D.conjTranspose i)
  let flip := fun x : Fin w → Fin w → ℂ => fun j i => conj (x i j)
  let W := fun i : Fin w => {x : Fin w → Fin w → ℂ |
    ‖greedyProjectionResidual (fullOmittedRowProjection rowT i (flip x)) (rowT i ((flip x) i))‖ < u}
  have hRowT : ∀ i, Measurable (rowT i) := fun i => (complex_physical_row_continuous _ _ _).measurable
  have hWBase (i : Fin w) : MeasurableSet {y : Fin w → Fin w → ℂ |
      ‖greedyProjectionResidual (fullOmittedRowProjection rowT i y) (rowT i (y i))‖ < u} := by
    have hPair : Measurable (fun y : Fin w → Fin w → ℂ =>
        (fullOmittedRowProjection rowT i y, rowT i (y i))) :=
      (fullOmittedRowProjection_measurable rowT hRowT i).prodMk ((hRowT i).comp (measurable_pi_apply i))
    exact measurableSet_lt (((greedyProjectionResidual_continuous w).measurable.comp hPair).norm) measurable_const
  have hFlip : Measurable flip := by fun_prop
  have hW (i : Fin w) : MeasurableSet (W i) := hFlip (hWBase i)
  have hEach (i : Fin w) : ν.real (W i) ≤ p + C / Real.sqrt (k + 1 : ℕ) := by
    have hMP := complex_array_adjoint_measurePreserving (fun i j => laws (tags i j))
    have hEq := congrArg ENNReal.toReal (hMP.measure_preimage (hWBase i).nullMeasurableSet)
    change ν.real (flip ⁻¹' {y : Fin w → Fin w → ℂ |
      ‖greedyProjectionResidual (fullOmittedRowProjection rowT i y) (rowT i (y i))‖ < u}) ≤ _
    rw [show ν.real (flip ⁻¹' {y : Fin w → Fin w → ℂ |
      ‖greedyProjectionResidual (fullOmittedRowProjection rowT i y) (rowT i (y i))‖ < u}) =
      (Measure.pi (fun j : Fin w => Measure.pi (fun l => (conjugateComplexEntryLaw (laws (tags l j))).law))).real
        {y | ‖greedyProjectionResidual (fullOmittedRowProjection rowT i y) (rowT i (y i))‖ < u} from hEq]
    have hDStar : ‖D.conjTranspose‖ ≤ U := by rw [Matrix.l2_opNorm_conjTranspose]; exact hD
    have hDouble : ComplexWeightedOrthogonalRowBound
        (fun f => conjugateComplexEntryLaw (conjugateComplexEntryLaw (laws f))) ell L a := by
      simpa only [conjugate_complex_entry_law_involutive] using hProjection
    have hTrial := complex_omitted_polynomial_scalar_probability
      (laws := fun f => conjugateComplexEntryLaw (laws f)) hDouble ha hScalar hC hB hU
      hnw hkn hkw hGap (fun i j => tags j i) (fun i j => conj (θ j i))
      (fun i j => by simpa only [Complex.norm_conj] using hθ j i)
      (fun i j => by simpa only [Complex.norm_conj] using hθB j i) D.conjTranspose hDStar i
    apply hTrial.trans
    dsimp only [p]
    linarith [hOmitted]
  let Bad₁ := BadComplexScaledColumnSupports (k := k) (w : ℝ) a θ D
  let Bad₂ : Set (Fin w → Fin w → ℂ) := {x | (w : ℝ) ^ 2 < ‖complexRectangularNoise θ x‖}
  let Bad := Bad₁ ∪ Bad₂
  have hBadProbability : ν.real Bad ≤ p := by
    apply (measureReal_union_le _ _).trans
    have hOne := complex_all_support_column_failure_probability (k := k) hProjectionConj hwR tags θ hθ D
    have hOne' := hOne.trans hFull
    exact add_le_add hOne' (complex_noise_polynomial_norm_cutoff hw le_rfl (fun i j => laws (tags i j)) θ hB hθB)
  let E := {x : Fin w → Fin w → ℂ | matrixSingularValues (complexRectangularNoise θ x + D) n < min (γ / 2) (β * u)}
  have hCount : ∀ x ∈ E, x ∉ Bad → (k + 1) ≤ (Finset.univ.filter (fun i => x ∈ W i)).card := by
    intro x hx hNo
    have hNo₁ : x ∉ Bad₁ := fun h => hNo (Or.inl h)
    have hNoise : ‖complexRectangularNoise θ x‖ ≤ (w : ℝ) ^ 2 := le_of_not_gt (fun h => hNo (Or.inr h))
    let A := complexPhysicalMatrix (w : ℝ) θ D x
    have hSparse : SparseImageLowerBound A.toEuclideanLin.toContinuousLinearMap (k + 1) γ :=
      sparse_image_lower_bound_mono _ (sparse_distance_image_scale hw hkw hGapFull ha)
        (good_complex_column_supports_sparse_image hkw (by omega : k < w) hwR ha θ D x hNo₁)
    have hNorm : ‖A‖ ≤ M := by
      rw [show A = complexRectangularNoise θ x + D from complex_physical_matrix_eq_noise_add hw θ D x]
      exact (norm_add_le _ _).trans (by dsimp only [M]; linarith)
    let Q := fun i => fullOmittedRowProjection rowT i (flip x)
    have hQ (i : Fin w) : IsStarProjection (Q i) := omittedRowProjection_is_projection rowT i _
    have hRows (i j : Fin w) (hij : i ≠ j) :
        Q i (WithLp.toLp 2 (A.conjTranspose j)) = WithLp.toLp 2 (A.conjTranspose j) := by
      have hAStar := complex_physical_matrix_conjTranspose hwR θ D x
      change Q i (WithLp.toLp 2 ((complexPhysicalMatrix (w : ℝ) θ D x).conjTranspose j)) = _
      rw [hAStar]
      change Q i (rowT j ((flip x) j)) = rowT j ((flip x) j)
      exact fullOmittedRowProjection_fixes_other_row rowT i j hij (flip x)
    have hSmall : matrixSingularValues A (w - 1) < min (γ / 2) (sparseNormalScale w γ M * u) := by
      have hIndex : w - 1 = n := by dsimp only [w]; omega
      rw [hIndex, show A = complexRectangularNoise θ x + D from complex_physical_matrix_eq_noise_add hw θ D x]
      exact hx
    have hWitness := least_singular_many_distance_witnesses hw A hγ hM hSparse hNorm Q hQ hRows hSmall
    apply hWitness.trans
    apply Finset.card_le_card
    intro i hi
    obtain ⟨hiUniv, hiDist⟩ := Finset.mem_filter.mp hi
    apply Finset.mem_filter.mpr
    refine ⟨hiUniv, ?_⟩
    have hAStar := complex_physical_matrix_conjTranspose hwR θ D x
    change ‖greedyProjectionResidual (Q i) (WithLp.toLp 2 (A.conjTranspose i))‖ < u at hiDist
    dsimp only [A] at hiDist
    rw [hAStar] at hiDist
    exact hiDist
  have hAverage := probability_le_of_many_witnesses ν E Bad W hW (Nat.succ_pos k) hCount
  apply hAverage.trans
  have hSum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hEach i)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hSum
  have hDivide := div_le_div_of_nonneg_right hSum (Nat.cast_nonneg ((k + 1)) : (0 : ℝ) ≤ _)
  have hFinal := add_le_add hBadProbability hDivide
  simpa only [p, w, Nat.cast_add, Nat.cast_one, Nat.succ_eq_add_one, div_mul_eq_mul_div] using hFinal

end PeriodicBands
