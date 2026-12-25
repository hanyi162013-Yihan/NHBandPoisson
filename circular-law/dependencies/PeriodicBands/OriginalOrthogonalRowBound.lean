module

public import PeriodicBands.WeightedCoisometry
public import PeriodicBands.OriginalRowProjectionSmallBall

/-! # The original-law projection estimate for a weighted row and any past quotient -/

@[expose] public section
noncomputable section
open MeasureTheory Matrix ContinuousLinearMap
open scoped BigOperators Matrix.Norms.L2Operator
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4000000

theorem weightedQuotientMatrix_affine_image {r w : ℕ} (P : Matrix (Fin r) (Fin w) ℂ)
    (θ : Fin w → ℝ) (b : Fin w → ℂ) (x : Fin w → ℝ) :
    complexAffineVector (weightedQuotientMatrix P θ) (P *ᵥ b) x =
      WithLp.toLp 2 (P *ᵥ (originalAffineRow θ b x : Fin w → ℂ)) := by
  ext i
  change (∑ j, (P i j * (θ j : ℂ)) * (x j : ℂ)) + (∑ j, P i j * b j) =
    ∑ j, P i j * (((θ j * x j : ℝ) : ℂ) + b j)
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  push_cast
  ring

def OriginalOrthogonalRowBound {F : Type*} (laws : F → RealEntryLaw) (ell L a : ℝ) : Prop :=
  ∀ w : ℕ, ∀ tags : Fin w → F, ∀ θ : Fin w → ℝ, (∀ j, θ j ∈ Set.Icc ell L) →
    ∀ b : Fin w → ℂ, ∀ R : EuclideanSpace ℂ (Fin w) →L[ℂ] EuclideanSpace ℂ (Fin w), IsStarProjection R →
    ∀ r : ℕ, r ≤ Module.finrank ℂ R.range →
      (Measure.pi (fun j => (laws (tags j)).law)).real
        {x | ‖R (originalAffineRow θ b x)‖ < a * Real.sqrt (r : ℝ)} ≤ 3 * Real.exp (-a * r)

theorem finite_family_original_orthogonal_row_bound {F : Type*} [Fintype F] [Nonempty F]
    (laws : F → RealEntryLaw) {ell L : ℝ} (hell : 0 < ell) (hL : 0 < L) :
    ∃ a : ℝ, 0 < a ∧ OriginalOrthogonalRowBound laws ell L a := by
  obtain ⟨a, ha, hSmall⟩ := finite_family_original_projection_smallBall laws hL (sq_pos_of_pos hell)
  refine ⟨a, ha, ?_⟩
  intro w tags θ hθ b R hR r hr
  obtain ⟨P, hP, hNorm⟩ := starProjection_coisometry_representation R hR
  have hT := weightedQuotientMatrix_norm_bound P hP θ hL.le (fun j => ⟨hell.le.trans (hθ j).1, (hθ j).2⟩)
  have hMass : ell ^ 2 * (r : ℝ) ≤ ∑ i, ∑ j, ‖weightedQuotientMatrix P θ i j‖ ^ 2 := by
    have hRank : (r : ℝ) ≤ (Module.finrank ℂ R.range : ℝ) := by exact_mod_cast hr
    apply (mul_le_mul_of_nonneg_left hRank (sq_nonneg ell)).trans
    exact weightedQuotientMatrix_energy_lower P hP θ hell.le (fun j => (hθ j).1)
  have h := hSmall _ _ tags (weightedQuotientMatrix P θ) hT (P *ᵥ b) r (Nat.cast_nonneg _) hMass
  have hImageNorm (x : Fin w → ℝ) :
      ‖complexAffineVector (weightedQuotientMatrix P θ) (P *ᵥ b) x‖ = ‖R (originalAffineRow θ b x)‖ := by
    rw [weightedQuotientMatrix_affine_image, hNorm]
  simpa only [hImageNorm] using h

end PeriodicBands
