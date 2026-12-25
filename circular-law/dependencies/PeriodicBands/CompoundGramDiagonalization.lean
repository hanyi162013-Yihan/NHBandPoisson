module

public import PeriodicBands.CompoundDiagonal
public import PeriodicBands.CompoundOrthonormalFrames
public import Mathlib.Analysis.Matrix.Spectrum

/-! # The Gram matrix of an actual compound diagonalizes through actual compounds of unitary base frames -/

@[expose] public section
noncomputable section
open Matrix BernoulliLinearAlgebra
open scoped BigOperators Matrix.Norms.Elementwise
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true
set_option maxHeartbeats 2500000

theorem compound_gram_unitary_diagonalization {d : ℕ} (r : ℕ) (A : Matrix (Fin d) (Fin d) ℂ) :
    ∃ U : Matrix (Fin d) (Fin d) ℂ, ∃ v : Set.powersetCard (Fin d) r → ℂ,
      U.conjTranspose * U = 1 ∧
      (compound r A * compound r U).conjTranspose * (compound r A * compound r U) = Matrix.diagonal v := by
  let hG := Matrix.isHermitian_conjTranspose_mul_self A
  let U : Matrix (Fin d) (Fin d) ℂ := hG.eigenvectorUnitary
  let vals : Fin d → ℂ := RCLike.ofReal ∘ hG.eigenvalues
  have hU : U.conjTranspose * U = 1 := by
    exact Unitary.coe_star_mul_self hG.eigenvectorUnitary
  have hDiag : U.conjTranspose * (A.conjTranspose * A) * U = Matrix.diagonal vals := by
    simpa only [Unitary.conjStarAlgAut_star_apply, Matrix.star_eq_conjTranspose] using
      hG.conjStarAlgAut_star_eigenvectorUnitary
  refine ⟨U, (fun I => ∏ j : Fin r, vals (Set.powersetCard.ofFinEmbEquiv.symm I j)), hU, ?_⟩
  calc
    _ = compound r (U.conjTranspose * (A.conjTranspose * A) * U) := by
      simp only [compound_mul, compound_conjTranspose, Matrix.conjTranspose_mul, Matrix.mul_assoc]
    _ = _ := by rw [hDiag, compound_diagonal_matrix]

end PeriodicBands
