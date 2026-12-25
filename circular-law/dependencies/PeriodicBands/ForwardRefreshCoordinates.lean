module

public import PeriodicBands.ImageFrameCoordinates
public import PeriodicBands.FreshMiddleTransfer

/-! # The actual early image supplies the forward refresh affine coordinates -/

@[expose] public section
noncomputable section
open Matrix Module
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1100000

theorem scalar_shift_euclidean_action {w : ℕ} (Z : Matrix (Fin w) (Fin w) ℂ) (z : ℂ)
    (v : EuclideanSpace ℂ (Fin w)) :
    (Z - z • 1).toEuclideanLin v = Z.toEuclideanLin v - z • v := by
  have hOp : (Z - z • 1).toEuclideanLin = Z.toEuclideanLin - z • LinearMap.id := by
    rw [map_sub, map_smul, to_euclidean_lin_one]
  rw [hOp, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply]

theorem forward_refresh_image_kernel_presentation
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] {w : ℕ}
    (X Q : E →ₗ[ℂ] EuclideanSpace ℂ (Fin w)) (C : Matrix (Fin w) (Fin w) ℂ) (z : ℂ) :
    ∃ K : E →ₗ[ℂ] X.ker, ∃ N : X.ker →ₗ[ℂ] EuclideanSpace ℂ (Fin w),
      ∃ D : EuclideanSpace ℂ (Fin (finrank ℂ X.range)) →ₗ[ℂ] EuclideanSpace ℂ (Fin w),
      finrank ℂ N.range + finrank ℂ X.range ≤ finrank ℂ E ∧
      ∀ L Z : Matrix (Fin w) (Fin w) ℂ, ∀ Y : E →ₗ[ℂ] EuclideanSpace ℂ (Fin w),
      (∀ v, L.toEuclideanLin (Y v) + C.toEuclideanLin (Q v) + (Z - z • 1).toEuclideanLin (X v) = 0) →
      ∀ v, L.toEuclideanLin (Y v) = N (K v) + D (imageCoordinates X v) -
        Z.toEuclideanLin ((imageRangeFrame X).toEuclideanLin (imageCoordinates X v)) := by
  obtain ⟨R, K, hLift, hSplit, hDim⟩ := exists_image_frame_kernel_coordinates X
  let N := -(C.toEuclideanLin ∘ₗ Q ∘ₗ X.ker.subtype)
  let D := -(C.toEuclideanLin ∘ₗ Q ∘ₗ R) + z • (imageRangeFrame X).toEuclideanLin
  have hNRank : finrank ℂ N.range ≤ finrank ℂ X.ker := LinearMap.finrank_range_le N
  refine ⟨K, N, D, by omega, ?_⟩
  intro L Z Y hEquation v
  have hQ := congrArg Q (hSplit v)
  rw [map_add] at hQ
  have hC := congrArg C.toEuclideanLin hQ
  rw [map_add] at hC
  have hX : X v = (imageRangeFrame X).toEuclideanLin (imageCoordinates X v) := (image_coordinates_reconstruct X v).symm
  have hRow := hEquation v
  rw [hX, scalar_shift_euclidean_action, ← hC] at hRow
  change L.toEuclideanLin (Y v) = -(C.toEuclideanLin (Q (K v : E))) +
    (-(C.toEuclideanLin (Q (R (imageCoordinates X v)))) +
      z • (imageRangeFrame X).toEuclideanLin (imageCoordinates X v)) -
        Z.toEuclideanLin ((imageRangeFrame X).toEuclideanLin (imageCoordinates X v))
  apply eq_of_sub_eq_zero
  calc
    _ = L.toEuclideanLin (Y v) +
        (C.toEuclideanLin (Q (R (imageCoordinates X v))) + C.toEuclideanLin (Q (K v : E))) +
        (Z.toEuclideanLin ((imageRangeFrame X).toEuclideanLin (imageCoordinates X v)) -
          z • (imageRangeFrame X).toEuclideanLin (imageCoordinates X v)) := by abel
    _ = 0 := hRow

end PeriodicBands
