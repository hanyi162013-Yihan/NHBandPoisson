module

public import PeriodicBands.ComplexEntryProjectionOperator
public import PeriodicBands.WeightedCoisometry
public import PeriodicBands.ProjectionRangeCoisometry

/-! # A genuinely complex fresh row has the paper's uniform orthogonal projection bound -/

@[expose] public section
noncomputable section
open Matrix MeasureTheory EllipticLaw.Section4 ContinuousLinearMap
open scoped BigOperators Matrix.Norms.L2Operator
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

def complexEntryAffineRow {w : ℕ} (θ : Fin w → ℝ) (b : Fin w → ℂ) (x : Fin w → ℂ) :
    EuclideanSpace ℂ (Fin w) := WithLp.toLp 2 (fun j => (θ j : ℂ) * x j + b j)

theorem complex_entry_weighted_quotient_affine_image {r w : ℕ}
    (P : Matrix (Fin r) (Fin w) ℂ) (θ : Fin w → ℝ) (b : Fin w → ℂ) (x : Fin w → ℂ) :
    complexEntryAffineVector (weightedQuotientMatrix P θ) (P *ᵥ b) x =
      WithLp.toLp 2 (P *ᵥ (complexEntryAffineRow θ b x : Fin w → ℂ)) := by
  ext i
  change (∑ j, (P i j * (θ j : ℂ)) * x j) + (∑ j, P i j * b j) =
    ∑ j, P i j * ((θ j : ℂ) * x j + b j)
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun j _ => by ring)

def ComplexEntryOrthogonalRowBound {F : Type*} (laws : F → CenteredUnitLaw) (ell L a : ℝ) : Prop :=
  ∀ w : ℕ, ∀ tags : Fin w → F, ∀ θ : Fin w → ℝ, (∀ j, θ j ∈ Set.Icc ell L) →
    ∀ b : Fin w → ℂ, ∀ R : EuclideanSpace ℂ (Fin w) →L[ℂ] EuclideanSpace ℂ (Fin w), IsStarProjection R →
    ∀ r : ℕ, r ≤ Module.finrank ℂ R.range →
      (Measure.pi (fun j => (laws (tags j)).law)).real
        {x | ‖R (complexEntryAffineRow θ b x)‖ < a * Real.sqrt (r : ℝ)} ≤ 3 * Real.exp (-a * r)

theorem finite_family_centered_complex_orthogonal_row_bound
    {F : Type*} [Fintype F] [Nonempty F] (laws : F → CenteredUnitLaw)
    {ell L : ℝ} (hell : 0 < ell) (hL : 0 < L) :
    ∃ a : ℝ, 0 < a ∧ ComplexEntryOrthogonalRowBound laws ell L a := by
  obtain ⟨a, ha, hSmall⟩ := finite_family_centered_complex_projection_small_ball laws hL (sq_pos_of_pos hell)
  refine ⟨a, ha, ?_⟩
  intro w tags θ hθ b R hR r hr
  obtain ⟨P, hP, hNorm⟩ := starProjection_coisometry_representation R hR
  have hT := weightedQuotientMatrix_norm_bound P hP θ hL.le
    (fun j => ⟨hell.le.trans (hθ j).1, (hθ j).2⟩)
  have hMass : ell ^ 2 * (r : ℝ) ≤ ∑ i, ∑ j, ‖weightedQuotientMatrix P θ i j‖ ^ 2 := by
    have hRank : (r : ℝ) ≤ (Module.finrank ℂ R.range : ℝ) := by exact_mod_cast hr
    exact (mul_le_mul_of_nonneg_left hRank (sq_nonneg ell)).trans
      (weightedQuotientMatrix_energy_lower P hP θ hell.le (fun j => (hθ j).1))
  have h := hSmall _ _ tags (weightedQuotientMatrix P θ) hT (P *ᵥ b) r (Nat.cast_nonneg _) hMass
  have hImageNorm (x : Fin w → ℂ) : ‖complexEntryAffineVector (weightedQuotientMatrix P θ) (P *ᵥ b) x‖ =
      ‖R (complexEntryAffineRow θ b x)‖ := by
    rw [complex_entry_weighted_quotient_affine_image, hNorm]
  simpa only [hImageNorm] using h

end PeriodicBands
