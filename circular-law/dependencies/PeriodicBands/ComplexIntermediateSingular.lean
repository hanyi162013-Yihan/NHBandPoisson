module

public import PeriodicBands.DeletedRowQuantileScale
public import PeriodicBands.ComplexOmittedRowDistances
public import PeriodicBands.ComplexNoisePolynomialCutoff
public import PeriodicBands.OriginalCoordinateSelection

/-! # The fresh-square intermediate singular-value estimate (C.28)

The selected rows are fixed before the entries are sampled. Their original
omitted-row distance bounds control the inverse row Gram; the actual
ordered singular-value comparison then gives the j/w scale.
-/

@[expose] public section
noncomputable section
open MeasureTheory Matrix EllipticLaw.Section4
open scoped BigOperators ComplexOrder
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 5000000

theorem ComplexWeightedOrthogonalRowBound.intermediate_singular_probability
    {F : Type*} {laws : F → CenteredUnitLaw} {ell L a : ℝ}
    (hSmall : ComplexWeightedOrthogonalRowBound laws ell L a) (ha : 0 < a)
    {w j k : ℕ} (hj : 2 ≤ j) (hjw : 2 * j ≤ w) (hRows : k + 1 = w - j / 2)
    (e : Fin (k + 1) ↪ Fin w) (tags : Fin w → Fin w → F)
    (θ : Fin w → Fin w → ℂ) (hθ : ∀ i l, ‖θ i l‖ ∈ Set.Icc ell L)
    (D : Matrix (Fin w) (Fin w) ℂ) :
    (Measure.pi (fun i : Fin w => Measure.pi (fun l => (laws (tags i l)).law))).real
      {x | (complexPhysicalMatrix (w : ℝ) θ D x).toEuclideanLin.singularValues (w - j) <
        a * j / (2 * w)} ≤ (k + 1 : ℕ) * (3 * Real.exp (-a * (w - k : ℕ))) := by
  have hw : 0 < w := by omega
  have hk : k < w := by omega
  have hGap : w - k = j / 2 + 1 := by omega
  have hIndex : w - j < k + 1 := by omega
  have hCount : k + 1 - (w - j) = j - j / 2 := by omega
  let θr := fun i : Fin (k + 1) => θ (e i)
  let Dr := D.submatrix e id
  let row := fun i => complexPhysicalRow (w : ℝ) (θr i) (Dr i)
  let τ := a * Real.sqrt (((w - k : ℕ) : ℝ) / w)
  let Bad : Set (Fin (k + 1) → Fin w → ℂ) := {y | ∃ i : Fin (k + 1),
    ‖greedyProjectionResidual (fullOmittedRowProjection row i y) (row i (y i))‖ < τ}
  have hBad : MeasurableSet Bad := badComplexScaledRowDistances_measurableSet (w : ℝ) a θr Dr
  let ν := Measure.pi (fun i : Fin w => Measure.pi (fun l => (laws (tags i l)).law))
  let νr := Measure.pi (fun i : Fin (k + 1) => Measure.pi (fun l => (laws (tags (e i) l)).law))
  let select := fun x : Fin w → Fin w → ℂ => fun i => x (e i)
  have hMP := independent_coordinate_restriction_measurePreserving (fun i : Fin w => Measure.pi (fun l => (laws (tags i l)).law)) e e.injective
  have hProbability : ν.real (select ⁻¹' Bad) = νr.real Bad :=
    congrArg ENNReal.toReal (hMP.measure_preimage hBad.nullMeasurableSet)
  have hSub : {x : Fin w → Fin w → ℂ |
      (complexPhysicalMatrix (w : ℝ) θ D x).toEuclideanLin.singularValues (w - j) < a * j / (2 * w)} ⊆
      select ⁻¹' Bad := by
    intro x hx
    by_contra hNo
    let y := select x
    let M := complexPhysicalMatrix (w : ℝ) θ D x
    let A := complexPhysicalMatrix (w : ℝ) θr Dr y
    have hDistance : ∀ i : Fin (k + 1), τ ≤
        ‖greedyProjectionResidual (fullOmittedRowProjection row i y) (row i (y i))‖ := by
      intro i
      by_contra hi
      exact hNo ⟨i, lt_of_not_ge hi⟩
    have hτ : 0 < τ := mul_pos ha (Real.sqrt_pos.mpr
      (div_pos (by exact_mod_cast Nat.sub_pos_of_lt hk) (by exact_mod_cast hw)))
    have hGram := separated_row_projections_inverse_gram_bound A
      (fun i => fullOmittedRowProjection row i y) (fun i => omittedRowProjection_is_projection row i _)
      (fun i l hil => fullOmittedRowProjection_fixes_other_row row i l hil y) hτ hDistance
    have hMatrix : M.submatrix e id = A := rfl
    have hQuant := deleted_row_inverse_gram_quantile M e (by rw [hMatrix]; exact hGram.1) ⟨w - j, hIndex⟩
    rw [hMatrix, hCount] at hQuant
    have hTrace : ((A * A.conjTranspose)⁻¹).trace.re ≤ (w : ℝ) ^ 2 / (a ^ 2 * ((j / 2 + 1 : ℕ) : ℝ)) := by
      have hTrace := hGram.2
      simp only [Fintype.card_fin, τ, mul_pow,
        Real.sq_sqrt (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)), mul_div_assoc] at hTrace
      rw [hGap, ← mul_div_assoc, div_div_eq_mul_div] at hTrace
      apply hTrace.trans
      have hDim : ((k + 1 : ℕ) : ℝ) ≤ w := by exact_mod_cast (Nat.succ_le_iff.mpr hk)
      have hNumer := mul_le_mul_of_nonneg_right hDim (Nat.cast_nonneg w : (0 : ℝ) ≤ w)
      apply div_le_div_of_nonneg_right _ (by positivity)
      nlinarith
    have hLower := half_deletion_trace_quantile_scale hw ha (M.toEuclideanLin.singularValues_nonneg (w - j))
      hQuant hTrace
    exact (not_lt_of_ge hLower) hx
  calc
    ν.real _ ≤ ν.real (select ⁻¹' Bad) := measureReal_mono (h₂ := measure_ne_top _ _) hSub
    _ = νr.real Bad := hProbability
    _ ≤ _ := hSmall.scaled_row_failure_probability (by exact_mod_cast hw) (fun i l => tags (e i) l) θr
      (fun i l => hθ (e i) l) Dr

end PeriodicBands
