module

public import PeriodicBands.ProjectedScalarSmallBall

/-! # Large-coordinate unit normals obtained from actual row kernels -/

@[expose] public section
noncomputable section
open MeasureTheory Matrix ContinuousLinearMap
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4000000

def LargeCoordinateNormal {w : ℕ}
    (R : EuclideanSpace ℂ (Fin w) →L[ℂ] EuclideanSpace ℂ (Fin w)) (β : ℝ) (k : ℕ) : Prop :=
  ∃ v : EuclideanSpace ℂ (Fin w), ‖v‖ = 1 ∧ R v = v ∧
    k ≤ ((Finset.univ : Finset (Fin w)).filter (fun i => β ≤ ‖v i‖)).card

theorem row_kernel_bounds_give_large_coordinate_normal {m w k : ℕ} {β : ℝ}
    (A : Matrix (Fin m) (Fin w) ℂ)
    (Q : EuclideanSpace ℂ (Fin w) →L[ℂ] EuclideanSpace ℂ (Fin w)) (hQ : IsStarProjection Q)
    (hRows : ∀ i, Q (WithLp.toLp 2 (A i)) = WithLp.toLp 2 (A i))
    (hRank : 0 < Module.finrank ℂ (1 - Q).range)
    (hKernel : ∀ u : EuclideanSpace ℂ (Fin w), ‖u‖ = 1 → A *ᵥ (u : Fin w → ℂ) = 0 →
      k ≤ ((Finset.univ : Finset (Fin w)).filter (fun i => β ≤ ‖u i‖)).card) :
    LargeCoordinateNormal (1 - Q) β k := by
  obtain ⟨v, hv, hRv⟩ := starProjection_exists_unit_fixed (1 - Q) hQ.one_sub hRank
  have hQv := complement_fixed_implies_kernel Q v hRv
  have hKer := projection_normal_annihilates_row_matrix A Q hQ hRows v hQv
  have hCount := hKernel (conjugateEuclideanVector v) ((conjugateEuclideanVector_norm v).trans hv) hKer
  refine ⟨v, hv, hRv, ?_⟩
  simpa only [conjugateEuclideanVector, PiLp.toLp_apply, norm_star] using hCount

theorem WeightedComplexPatternConcentration.projected_row_with_large_normal_count
    {F : Type*} {laws : F → RealEntryLaw} {ell c C : ℝ}
    (hSmall : WeightedComplexPatternConcentration laws ell c C) (hC : 0 ≤ C)
    {w k : ℕ} (hk : 0 < k) {s β : ℝ} (hs : 0 < s) (hβ : 0 < β)
    (tags : Fin w → F) (θ : Fin w → ℝ) (hθ : ∀ j, ell ≤ θ j) (D : Fin w → ℂ)
    (R : EuclideanSpace ℂ (Fin w) →L[ℂ] EuclideanSpace ℂ (Fin w)) (hR : IsStarProjection R)
    (hNormal : LargeCoordinateNormal R β k) :
    (Measure.pi (fun j => (laws (tags j)).law)).real
      {x | ‖R (physicalOriginalRow s θ D x)‖ < c * β / Real.sqrt s} ≤ C / Real.sqrt k := by
  obtain ⟨v, hv, hRv, hCount⟩ := hNormal
  let S := (Finset.univ : Finset (Fin w)).filter (fun i => β ≤ ‖v i‖)
  have hS : S.Nonempty := Finset.card_pos.mp (lt_of_lt_of_le hk hCount)
  have hLarge : ∀ j ∈ S, β ≤ ‖v j‖ := fun _ hj => (Finset.mem_filter.mp hj).2
  have h := hSmall.projected_row_with_large_normal hs tags θ D R hR v hv hRv S hS hβ hLarge (fun j _ => hθ j)
  apply h.trans
  have hRoot : 0 < Real.sqrt (k : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hk)
  have hCard : (k : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hCount
  exact div_le_div_of_nonneg_left hC hRoot (Real.sqrt_le_sqrt hCard)

end PeriodicBands
