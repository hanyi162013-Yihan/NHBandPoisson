module

public import PeriodicBands.LinearImageKernelSplit
public import PeriodicBands.EuclideanRowRestriction

/-! # Actual orthonormal image coordinates and the exact kernel parametrization -/

@[expose] public section
noncomputable section
open Matrix Module
open scoped BigOperators ComplexInnerProductSpace
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] {w : ℕ}

def imageRangeBasis (X : E →ₗ[ℂ] EuclideanSpace ℂ (Fin w)) :
    OrthonormalBasis (Fin (finrank ℂ X.range)) ℂ X.range := stdOrthonormalBasis ℂ X.range

def imageRangeFrame (X : E →ₗ[ℂ] EuclideanSpace ℂ (Fin w)) :
    Matrix (Fin w) (Fin (finrank ℂ X.range)) ℂ := fun i j => (imageRangeBasis X j : EuclideanSpace ℂ (Fin w)) i

def imageCoordinates (X : E →ₗ[ℂ] EuclideanSpace ℂ (Fin w)) :
    E →ₗ[ℂ] EuclideanSpace ℂ (Fin (finrank ℂ X.range)) :=
  (imageRangeBasis X).repr.toLinearEquiv.toLinearMap ∘ₗ X.rangeRestrict

theorem imageRangeFrame_isometry (X : E →ₗ[ℂ] EuclideanSpace ℂ (Fin w)) :
    (imageRangeFrame X).conjTranspose * imageRangeFrame X = 1 := by
  ext i j
  have h := (imageRangeBasis X).inner_eq_ite i j
  change inner ℂ (imageRangeBasis X i : EuclideanSpace ℂ (Fin w))
    (imageRangeBasis X j : EuclideanSpace ℂ (Fin w)) = _ at h
  simpa only [imageRangeFrame, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply,
    EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply, mul_comm] using! h

theorem imageRangeFrame_action (X : E →ₗ[ℂ] EuclideanSpace ℂ (Fin w))
    (c : EuclideanSpace ℂ (Fin (finrank ℂ X.range))) :
    (imageRangeFrame X).toEuclideanLin c = ((imageRangeBasis X).repr.symm c : EuclideanSpace ℂ (Fin w)) := by
  let b := imageRangeBasis X
  have hSum := congrArg (fun y : X.range => (y : EuclideanSpace ℂ (Fin w))) (b.sum_repr (b.repr.symm c))
  simp only [Submodule.coe_sum, Submodule.coe_smul, LinearIsometryEquiv.apply_symm_apply] at hSum
  ext i
  change (∑ j, (b j : EuclideanSpace ℂ (Fin w)) i * c j) = (b.repr.symm c : EuclideanSpace ℂ (Fin w)) i
  have hEntry := congrArg (fun y : EuclideanSpace ℂ (Fin w) => y i) hSum
  simpa only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, mul_comm] using! hEntry

theorem image_coordinates_reconstruct (X : E →ₗ[ℂ] EuclideanSpace ℂ (Fin w)) (v : E) :
    (imageRangeFrame X).toEuclideanLin (imageCoordinates X v) = X v := by
  rw [imageRangeFrame_action]
  change ((imageRangeBasis X).repr.symm ((imageRangeBasis X).repr (X.rangeRestrict v)) : EuclideanSpace ℂ (Fin w)) = X v
  rw [LinearIsometryEquiv.symm_apply_apply]
  rfl

theorem exists_image_frame_kernel_coordinates (X : E →ₗ[ℂ] EuclideanSpace ℂ (Fin w)) :
    ∃ R : EuclideanSpace ℂ (Fin (finrank ℂ X.range)) →ₗ[ℂ] E, ∃ K : E →ₗ[ℂ] X.ker,
      (∀ c, X (R c) = (imageRangeFrame X).toEuclideanLin c) ∧
      (∀ v, R (imageCoordinates X v) + (K v : E) = v) ∧
      finrank ℂ X.ker + finrank ℂ X.range = finrank ℂ E := by
  obtain ⟨R₀, K, hRight, hSplit, hDim⟩ := exists_linear_image_kernel_split X
  let R := R₀ ∘ₗ (imageRangeBasis X).repr.symm.toLinearEquiv.toLinearMap
  refine ⟨R, K, ?_, ?_, hDim⟩
  · intro c
    have h := congrArg (fun y : X.range => (y : EuclideanSpace ℂ (Fin w)))
      (LinearMap.congr_fun hRight ((imageRangeBasis X).repr.symm c))
    change X (R c) = ((imageRangeBasis X).repr.symm c : EuclideanSpace ℂ (Fin w)) at h
    rw [imageRangeFrame_action]
    exact h
  · intro v
    have hLift : R (imageCoordinates X v) = R₀ (X.rangeRestrict v) := by
      change R₀ ((imageRangeBasis X).repr.symm ((imageRangeBasis X).repr (X.rangeRestrict v))) = _
      rw [LinearIsometryEquiv.symm_apply_apply]
    rw [hLift]
    exact hSplit v

end PeriodicBands
