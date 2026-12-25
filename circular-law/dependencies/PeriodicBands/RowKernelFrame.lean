module

public import PeriodicBands.RowKernelProjection

/-! # An actual orthonormal kernel frame with the exact complementary dimension -/

@[expose] public section
noncomputable section
open Matrix ContinuousLinearMap
open scoped ComplexOrder
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4000000

theorem full_row_rank_kernel_frame {n w : ℕ} (A : Matrix (Fin n) (Fin w) ℂ)
    (hGram : (A * A.conjTranspose).PosDef) :
    ∃ Q : Matrix (Fin w) (Fin (w - n)) ℂ,
      Q.conjTranspose * Q = 1 ∧ Q * Q.conjTranspose = rowKernelMatrix A ∧ A * Q = 0 := by
  let R := Matrix.toEuclideanCLM (n := Fin w) (𝕜 := ℂ) (rowKernelMatrix A)
  have hR : IsStarProjection R := (row_kernel_matrix_is_projection A hGram).map
    (Matrix.toEuclideanCLM (n := Fin w) (𝕜 := ℂ))
  have hRank : Module.finrank ℂ R.range = w - n := row_kernel_projection_finrank A hGram
  have hGeneral : ∀ r : ℕ, r = Module.finrank ℂ R.range →
      ∃ Q : Matrix (Fin w) (Fin r) ℂ,
        Q.conjTranspose * Q = 1 ∧ Q * Q.conjTranspose = rowKernelMatrix A ∧ A * Q = 0 := by
    intro r heq
    subst r
    obtain ⟨Q, hQ, hProjection⟩ := starProjection_has_orthonormal_frame R hR
    have hMatrix : (Matrix.toEuclideanCLM (n := Fin w) (𝕜 := ℂ)).symm R = rowKernelMatrix A :=
      (Matrix.toEuclideanCLM (n := Fin w) (𝕜 := ℂ)).symm_apply_apply (rowKernelMatrix A)
    rw [hMatrix] at hProjection
    have hFixes : rowKernelMatrix A * Q = Q := by
      rw [← hProjection, Matrix.mul_assoc, hQ, Matrix.mul_one]
    refine ⟨Q, hQ, hProjection, ?_⟩
    calc
      A * Q = A * (rowKernelMatrix A * Q) := congrArg (fun B => A * B) hFixes.symm
      _ = (A * rowKernelMatrix A) * Q := (Matrix.mul_assoc _ _ _).symm
      _ = 0 := by rw [row_kernel_matrix_annihilated A hGram, Matrix.zero_mul]
  exact hGeneral (w - n) hRank.symm

end PeriodicBands
