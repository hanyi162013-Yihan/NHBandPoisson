module

public import PeriodicBands.ProjectionRangeCoisometry
public import PeriodicBands.ChronologicalProjectionHistory

/-! # Pointwise unit normals and their relation to the actual row kernel -/

@[expose] public section
noncomputable section
open Matrix ContinuousLinearMap
open scoped ComplexInnerProductSpace
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4000000

theorem starProjection_exists_unit_fixed {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] [FiniteDimensional ℂ E] (R : E →L[ℂ] E) (hR : IsStarProjection R)
    (hRank : 0 < Module.finrank ℂ R.range) : ∃ v : E, ‖v‖ = 1 ∧ R v = v := by
  let b := stdOrthonormalBasis ℂ R.range
  let i : Fin (Module.finrank ℂ R.range) := ⟨0, hRank⟩
  exact ⟨(b i : E), b.orthonormal.1 i, starProjection_fixes_range R hR (b i)⟩

theorem fixed_unit_normal_inner_norm_le_projection {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (R : E →L[ℂ] E) (hR : IsStarProjection R) (v : E) (hv : ‖v‖ = 1)
    (hRv : R v = v) (x : E) : ‖⟪v, x⟫‖ ≤ ‖R x‖ := by
  have hSym := hR.isSymmetricProjection.isSymmetric v x
  change ⟪R v, x⟫ = ⟪v, R x⟫ at hSym
  rw [hRv] at hSym
  rw [hSym]
  simpa only [hv, one_mul] using norm_inner_le_norm v (R x)

def conjugateEuclideanVector {w : ℕ} (v : EuclideanSpace ℂ (Fin w)) : EuclideanSpace ℂ (Fin w) :=
  WithLp.toLp 2 (fun i => star (v i))

theorem conjugateEuclideanVector_norm {w : ℕ} (v : EuclideanSpace ℂ (Fin w)) :
    ‖conjugateEuclideanVector v‖ = ‖v‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  simp only [conjugateEuclideanVector, PiLp.toLp_apply, norm_star]

theorem complement_fixed_implies_kernel {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (Q : E →L[ℂ] E) (v : E) (h : (1 - Q) v = v) : Q v = 0 := by
  change v - Q v = v at h
  exact sub_eq_self.mp h

theorem projection_normal_annihilates_row_matrix {m w : ℕ} (A : Matrix (Fin m) (Fin w) ℂ)
    (Q : EuclideanSpace ℂ (Fin w) →L[ℂ] EuclideanSpace ℂ (Fin w)) (hQ : IsStarProjection Q)
    (hRows : ∀ i, Q (WithLp.toLp 2 (A i)) = WithLp.toLp 2 (A i))
    (v : EuclideanSpace ℂ (Fin w)) (hv : Q v = 0) :
    A *ᵥ (conjugateEuclideanVector v : Fin w → ℂ) = 0 := by
  funext i
  have hSym := hQ.isSymmetricProjection.isSymmetric v (WithLp.toLp 2 (A i))
  change ⟪Q v, WithLp.toLp 2 (A i)⟫ = ⟪v, Q (WithLp.toLp 2 (A i))⟫ at hSym
  rw [hv, hRows i, inner_zero_left] at hSym
  simpa only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply, Matrix.mulVec,
    conjugateEuclideanVector, PiLp.toLp_apply, Pi.zero_apply, mul_comm] using hSym.symm

end PeriodicBands
