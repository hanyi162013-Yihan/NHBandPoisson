module

public import PeriodicBands.KernelIncompressibility
public import PeriodicBands.LargeMinorSparseImage

/-! # Exact-size support bounds control every vector with at most that support -/

@[expose] public section
noncomputable section
open Matrix BernoulliLinearAlgebra
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4000000

theorem coordinate_inclusion_bounds_give_sparse_image_bound {k w : ℕ} (hkw : k ≤ w)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    (T : EuclideanSpace ℂ (Fin w) →L[ℂ] F) {γ : ℝ}
    (hInclusions : ∀ c : Fin k ↪o Fin w, ∀ x : EuclideanSpace ℂ (Fin k),
      γ * ‖x‖ ≤ ‖T (extendCoordinates c.toEmbedding x)‖) : SparseImageLowerBound T k γ := by
  classical
  intro S hS x hx
  obtain ⟨U, hSU, _, hCard⟩ := Finset.exists_subsuperset_card_eq (Finset.subset_univ S) hS
    (by simpa only [Finset.card_univ, Fintype.card_fin] using hkw)
  let c := U.orderEmbOfFin hCard
  have hRange : Set.range c = (U : Set (Fin w)) := Finset.range_orderEmbOfFin U hCard
  have hSupport : ∀ i, i ∉ Set.range c → x i = 0 := by
    intro i hi
    apply hx i
    intro hiS
    exact hi (by rw [hRange]; exact hSU hiS)
  have hReconstruct := extend_restrict_coordinates_eq c.toEmbedding x hSupport
  change extendCoordinates c.toEmbedding (restrictCoordinates c x) = x at hReconstruct
  have hNorm : ‖restrictCoordinates c x‖ = ‖x‖ := by
    have h := (extendCoordinates c.toEmbedding).norm_map (restrictCoordinates c x)
    rw [hReconstruct] at h
    exact h.symm
  have h := hInclusions c (restrictCoordinates c x)
  rwa [hReconstruct, hNorm] at h

theorem all_large_support_minors_give_sparse_image_bound {k w : ℕ} (hk : 0 < k) (hkw : k ≤ w)
    (A : Matrix (Fin w) (Fin w) ℂ) {τ : ℝ}
    (hMinors : ∀ c : Fin k ↪o Fin w, HasLargeRowMinor τ (A.submatrix id c)) :
    SparseImageLowerBound (Matrix.toEuclideanCLM (n := Fin w) (𝕜 := ℂ) A) k
      (τ ^ k / ((k : ℝ) * gramVolume A)) := by
  apply coordinate_inclusion_bounds_give_sparse_image_bound hkw
  intro c x
  exact large_row_minor_gives_sparse_lower_image hk A c (hMinors c) x

end PeriodicBands
