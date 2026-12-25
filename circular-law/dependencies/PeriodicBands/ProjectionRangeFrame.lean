module

public import PeriodicBands.ProjectionRangeCoisometry

/-! # The quotient coisometry reconstructs the actual projection -/

@[expose] public section
noncomputable section
open Matrix ContinuousLinearMap
open scoped BigOperators ComplexInnerProductSpace
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4000000

theorem projectionRangeMatrix_reconstruction {k r : ℕ}
    (R : EuclideanSpace ℂ (Fin k) →L[ℂ] EuclideanSpace ℂ (Fin k)) (hR : IsStarProjection R)
    (b : OrthonormalBasis (Fin r) ℂ R.range) (x : EuclideanSpace ℂ (Fin k)) :
    WithLp.toLp 2 ((projectionRangeMatrix R b).conjTranspose *ᵥ
      (projectionRangeMatrix R b *ᵥ (x : Fin k → ℂ))) = R x := by
  let y : R.range := ⟨R x, ⟨x, rfl⟩⟩
  have hCoord (i : Fin r) : (projectionRangeMatrix R b *ᵥ (x : Fin k → ℂ)) i = b.repr y i := by
    exact congrArg (fun v : EuclideanSpace ℂ (Fin r) => v i) (projectionRangeMatrix_apply R hR b x)
  have hSum := congrArg (fun v : R.range => (v : EuclideanSpace ℂ (Fin k))) (b.sum_repr y)
  simp only [Submodule.coe_sum, Submodule.coe_smul] at hSum
  ext j
  change (∑ i, star (projectionRangeMatrix R b i j) * (projectionRangeMatrix R b *ᵥ (x : Fin k → ℂ)) i) = R x j
  simp only [projectionRangeMatrix, star_star, hCoord]
  have hEntry := congrArg (fun v : EuclideanSpace ℂ (Fin k) => v j) hSum
  simpa only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, mul_comm] using hEntry

theorem projectionRangeMatrix_gram_eq_projection {k r : ℕ}
    (R : EuclideanSpace ℂ (Fin k) →L[ℂ] EuclideanSpace ℂ (Fin k)) (hR : IsStarProjection R)
    (b : OrthonormalBasis (Fin r) ℂ R.range) :
    (projectionRangeMatrix R b).conjTranspose * projectionRangeMatrix R b = (Matrix.toEuclideanCLM (n := Fin k) (𝕜 := ℂ)).symm R := by
  apply (Matrix.toEuclideanCLM (n := Fin k) (𝕜 := ℂ)).injective
  have hSymm : (Matrix.toEuclideanCLM (n := Fin k) (𝕜 := ℂ)).toRingEquiv
      ((Matrix.toEuclideanCLM (n := Fin k) (𝕜 := ℂ)).symm R) = R :=
    (Matrix.toEuclideanCLM (n := Fin k) (𝕜 := ℂ)).apply_symm_apply R
  rw [hSymm]
  ext x j
  change (((projectionRangeMatrix R b).conjTranspose * projectionRangeMatrix R b) *ᵥ (x : Fin k → ℂ)) j = R x j
  have h := projectionRangeMatrix_reconstruction R hR b x
  simpa only [Matrix.mulVec_mulVec] using congrArg (fun v : EuclideanSpace ℂ (Fin k) => v j) h

theorem starProjection_has_orthonormal_frame {k : ℕ}
    (R : EuclideanSpace ℂ (Fin k) →L[ℂ] EuclideanSpace ℂ (Fin k)) (hR : IsStarProjection R) :
    ∃ Q : Matrix (Fin k) (Fin (Module.finrank ℂ R.range)) ℂ,
      Q.conjTranspose * Q = 1 ∧ Q * Q.conjTranspose = (Matrix.toEuclideanCLM (n := Fin k) (𝕜 := ℂ)).symm R := by
  let b := stdOrthonormalBasis ℂ R.range
  refine ⟨(projectionRangeMatrix R b).conjTranspose, ?_, ?_⟩
  · rw [Matrix.conjTranspose_conjTranspose]
    exact projectionRangeMatrix_coisometry R b
  · rw [Matrix.conjTranspose_conjTranspose]
    exact projectionRangeMatrix_gram_eq_projection R hR b

end PeriodicBands
