module

public import PeriodicBands.RectangularOriginalVolume

/-! # Original-law inverse row-Gram control for rectangular fresh squares

All omitted-row distances are tested under their original conditional
laws. Their union bound supplies full row rank and the negative-second-
moment trace budget used in C.10, uniformly in deterministic deformation.
-/

@[expose] public section
noncomputable section
open MeasureTheory Matrix
open scoped BigOperators ComplexOrder
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4000000

theorem OriginalOrthogonalRowBound.rectangular_inverse_gram_probability
    {F : Type*} {laws : F → RealEntryLaw} {ell L a : ℝ}
    (hSmall : OriginalOrthogonalRowBound laws ell L a) (ha : 0 < a)
    {w k : ℕ} (hw : k < w) (tags : Fin (k + 1) → Fin w → F)
    (θ : Fin (k + 1) → Fin w → ℝ) (hθ : ∀ i j, θ i j ∈ Set.Icc ell L)
    (D : Matrix (Fin (k + 1)) (Fin w) ℂ) :
    (Measure.pi (fun i : Fin (k + 1) => Measure.pi (fun j => (laws (tags i j)).law))).real
      {x | ¬(((physicalOriginalMatrix (w : ℝ) θ D x) *
          (physicalOriginalMatrix (w : ℝ) θ D x).conjTranspose).PosDef ∧
        (((physicalOriginalMatrix (w : ℝ) θ D x) *
          (physicalOriginalMatrix (w : ℝ) θ D x).conjTranspose)⁻¹).trace.re ≤
          (k + 1 : ℕ) / (a ^ 2 * ((w - k : ℕ) : ℝ) / w))} ≤
      (k + 1 : ℕ) * (3 * Real.exp (-a * (w - k : ℕ))) := by
  have hwPos : 0 < w := by omega
  let row := fun i => physicalOriginalRow (w : ℝ) (θ i) (D i)
  let τ := a * Real.sqrt (((w - k : ℕ) : ℝ) / w)
  have hτ : 0 < τ := mul_pos ha (Real.sqrt_pos.mpr
    (div_pos (by exact_mod_cast Nat.sub_pos_of_lt hw) (by exact_mod_cast hwPos)))
  let ν := Measure.pi (fun i : Fin (k + 1) => Measure.pi (fun j => (laws (tags i j)).law))
  apply (measureReal_mono (μ := ν) (h₂ := measure_ne_top _ _) ?_).trans
    (hSmall.rectangular_row_failure_probability hwPos tags θ hθ D)
  intro x hx
  by_contra hNo
  have hDistance : ∀ i : Fin (k + 1), τ ≤
      ‖greedyProjectionResidual (fullOmittedRowProjection row i x) (row i (x i))‖ := by
    intro i
    by_contra hi
    exact hNo ⟨i, lt_of_not_ge hi⟩
  have hGram := separated_row_projections_inverse_gram_bound
    (physicalOriginalMatrix (w : ℝ) θ D x) (fun i => fullOmittedRowProjection row i x)
    (fun i => omittedRowProjection_is_projection row i _)
    (fun i j hij => fullOmittedRowProjection_fixes_other_row row i j hij x) hτ hDistance
  apply hx
  refine ⟨hGram.1, ?_⟩
  simpa only [Fintype.card_fin, τ, mul_pow, Real.sq_sqrt (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)),
    mul_div_assoc] using hGram.2

end PeriodicBands
