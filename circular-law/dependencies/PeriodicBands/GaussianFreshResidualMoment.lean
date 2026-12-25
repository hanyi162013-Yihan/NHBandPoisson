module

public import PeriodicBands.GaussianProjectionInverseMoment
public import PeriodicBands.IndependentVectorsNullSubspaces

/-! # The original fresh Gaussian column has the required chronological residual moment -/

@[expose] public section
noncomputable section
open MeasureTheory Module
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true
set_option maxHeartbeats 1700000

theorem independent_prefix_orthogonal_finrank {d r : ℕ}
    (v : Fin r → EuclideanSpace ℂ (Fin d)) (hv : LinearIndependent ℂ v) (hr : r ≤ d) :
    finrank ℂ (Submodule.span ℂ (Set.range v))ᗮ = d - r := by
  have hSpan : finrank ℂ (Submodule.span ℂ (Set.range v)) = r := by
    simpa only [Fintype.card_fin] using finrank_span_eq_card hv
  have hDim := (Submodule.span ℂ (Set.range v)).finrank_add_finrank_orthogonal
  simp only [finrank_euclideanSpace, Fintype.card_fin] at hDim
  rw [hSpan] at hDim
  omega

theorem standard_complex_gaussian_fresh_residual_inverse_moment {d r : ℕ}
    (v : Fin r → EuclideanSpace ℂ (Fin d)) (hv : LinearIndependent ℂ v) (hr : r < d) :
    Integrable (fun x => ‖(Submodule.span ℂ (Set.range v))ᗮ.starProjection x‖⁻¹) (standardComplexGaussian d) ∧
      (∫ x, ‖(Submodule.span ℂ (Set.range v))ᗮ.starProjection x‖⁻¹ ∂standardComplexGaussian d) ≤
        (1 + Real.exp 1) / Real.sqrt (d - r : ℕ) := by
  have hDim := independent_prefix_orthogonal_finrank v hv hr.le
  have hPos : 0 < finrank ℂ (Submodule.span ℂ (Set.range v))ᗮ := by rw [hDim]; omega
  have h := standard_complex_gaussian_projection_inverse_moment (Submodule.span ℂ (Set.range v))ᗮ hPos
  rw [hDim] at h
  exact h

theorem standard_complex_gaussian_fresh_column_independent_ae {d r : ℕ}
    (v : Fin r → EuclideanSpace ℂ (Fin d)) (hv : LinearIndependent ℂ v) (hr : r < d) :
    ∀ᵐ x ∂standardComplexGaussian d, LinearIndependent ℂ (Fin.snoc v x) := by
  have hProper : Submodule.span ℂ (Set.range v) ≠ ⊤ := by
    intro h
    have hDim := finrank_span_eq_card hv
    rw [h, finrank_top, finrank_euclideanSpace, Fintype.card_fin, Fintype.card_fin] at hDim
    omega
  have hFresh : ∀ᵐ x ∂standardComplexGaussian d, x ∉ Submodule.span ℂ (Set.range v) := by
    rw [ae_iff]
    have hSet : {x : EuclideanSpace ℂ (Fin d) | ¬ x ∉ Submodule.span ℂ (Set.range v)} =
      (Submodule.span ℂ (Set.range v) : Set (EuclideanSpace ℂ (Fin d))) := by ext x; simp
    rw [hSet]
    exact standard_complex_gaussian_proper_subspace_null _ hProper
  exact hFresh.mono (fun x hx => linearIndependent_finSnoc.mpr ⟨hv, hx⟩)

end PeriodicBands
