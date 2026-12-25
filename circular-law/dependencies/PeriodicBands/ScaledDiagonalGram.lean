module

public import PeriodicBands.DiagonalGramEnergy

/-! # Complex scalar multiplication preserves the actual diagonal Gram form -/

@[expose] public section
noncomputable section
open Matrix
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000

theorem matrix_scaled_diagonal_gram {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (M : Matrix ι κ ℂ) (v : κ → ℂ) (hGram : M.conjTranspose * M = Matrix.diagonal v) (c : ℂ) :
    (c • M).conjTranspose * (c • M) = Matrix.diagonal (fun i => (star c * c) * v i) := by
  calc
    _ = (star c * c) • (M.conjTranspose * M) := by
      rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    _ = _ := by
      rw [hGram]
      ext i j
      by_cases hij : i = j <;> simp [Matrix.smul_apply, Matrix.diagonal, hij]

end PeriodicBands
