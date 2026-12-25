module

public import PeriodicBands.GreedyProjectionTrace
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.CStarAlgebra.Matrix

/-! # An actual coisometry representing a finite orthogonal projection

An orthonormal basis of the operator range supplies the quotient matrix.
Its output norm equals the norm of the projected vector for every input.
-/

@[expose] public section
noncomputable section
open Matrix ContinuousLinearMap
open scoped BigOperators ComplexInnerProductSpace
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4000000

def projectionRangeMatrix {k r : ℕ}
    (R : EuclideanSpace ℂ (Fin k) →L[ℂ] EuclideanSpace ℂ (Fin k))
    (b : OrthonormalBasis (Fin r) ℂ R.range) : Matrix (Fin r) (Fin k) ℂ :=
  fun i j => star ((b i : EuclideanSpace ℂ (Fin k)) j)

theorem projectionRangeMatrix_coisometry {k r : ℕ}
    (R : EuclideanSpace ℂ (Fin k) →L[ℂ] EuclideanSpace ℂ (Fin k))
    (b : OrthonormalBasis (Fin r) ℂ R.range) :
    projectionRangeMatrix R b * (projectionRangeMatrix R b).conjTranspose = 1 := by
  ext i j
  simp only [projectionRangeMatrix, Matrix.mul_apply, Matrix.conjTranspose_apply, star_star, Matrix.one_apply]
  have h := b.inner_eq_ite i j
  change ⟪(b i : EuclideanSpace ℂ (Fin k)), (b j : EuclideanSpace ℂ (Fin k))⟫ = _ at h
  simpa only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply, mul_comm] using h

theorem starProjection_fixes_range {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (R : E →L[ℂ] E) (hR : IsStarProjection R) (x : R.range) : R x = x := by
  obtain ⟨y, hy⟩ := x.property
  change R y = (x : E) at hy
  have hIdem : R (R y) = R y := congrArg (fun T : E →L[ℂ] E => T y) hR.isIdempotentElem.eq
  rw [hy] at hIdem
  exact hIdem

theorem projectionRangeMatrix_apply {k r : ℕ}
    (R : EuclideanSpace ℂ (Fin k) →L[ℂ] EuclideanSpace ℂ (Fin k)) (hR : IsStarProjection R)
    (b : OrthonormalBasis (Fin r) ℂ R.range) (x : EuclideanSpace ℂ (Fin k)) :
    WithLp.toLp 2 (projectionRangeMatrix R b *ᵥ (x : Fin k → ℂ)) =
      b.repr ⟨R x, ⟨x, rfl⟩⟩ := by
  ext i
  change (∑ j, star ((b i : EuclideanSpace ℂ (Fin k)) j) * x j) = _
  rw [b.repr_apply_apply]
  change (∑ j, star ((b i : EuclideanSpace ℂ (Fin k)) j) * x j) =
    ⟪(b i : EuclideanSpace ℂ (Fin k)), R x⟫
  have hSym := hR.isSymmetricProjection.isSymmetric (b i : EuclideanSpace ℂ (Fin k)) x
  change ⟪R (b i : EuclideanSpace ℂ (Fin k)), x⟫ =
    ⟪(b i : EuclideanSpace ℂ (Fin k)), R x⟫ at hSym
  rw [starProjection_fixes_range R hR (b i)] at hSym
  simpa only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply, mul_comm] using hSym

theorem projectionRangeMatrix_norm {k r : ℕ}
    (R : EuclideanSpace ℂ (Fin k) →L[ℂ] EuclideanSpace ℂ (Fin k)) (hR : IsStarProjection R)
    (b : OrthonormalBasis (Fin r) ℂ R.range) (x : EuclideanSpace ℂ (Fin k)) :
    ‖WithLp.toLp 2 (projectionRangeMatrix R b *ᵥ (x : Fin k → ℂ))‖ = ‖R x‖ := by
  rw [projectionRangeMatrix_apply R hR b x]
  exact b.repr.norm_map _

theorem starProjection_coisometry_representation {k : ℕ}
    (R : EuclideanSpace ℂ (Fin k) →L[ℂ] EuclideanSpace ℂ (Fin k)) (hR : IsStarProjection R) :
    ∃ P : Matrix (Fin (Module.finrank ℂ R.range)) (Fin k) ℂ, P * P.conjTranspose = 1 ∧
      ∀ x : EuclideanSpace ℂ (Fin k), ‖WithLp.toLp 2 (P *ᵥ (x : Fin k → ℂ))‖ = ‖R x‖ := by
  let b := stdOrthonormalBasis ℂ R.range
  exact ⟨projectionRangeMatrix R b, projectionRangeMatrix_coisometry R b, projectionRangeMatrix_norm R hR b⟩

end PeriodicBands
