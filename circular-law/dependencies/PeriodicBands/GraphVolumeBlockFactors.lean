module

public import PeriodicBands.GraphVolumeShift
public import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-! # Block factors for the graph-volume addition inequality

The identity `[I A; 0 0] [B 0; I 0] = [A+B 0; 0 0]` reduces addition
to the already proved product inequality. Sylvester's determinant identity
computes the two factor energies without a determinant monotonicity axiom.
-/

@[expose] public section
noncomputable section
open Matrix BernoulliLinearAlgebra
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4000000

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [LinearOrder ι]

def zeroBlockExtension (A : Matrix ι ι ℂ) : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ := fromBlocks A 0 0 0
def graphAdditionRowFactor (A : Matrix ι ι ℂ) : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ := fromBlocks 1 A 0 0
def graphAdditionColumnFactor (A : Matrix ι ι ℂ) : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ := fromBlocks A 0 1 0

theorem graphAddition_factorization (A B : Matrix ι ι ℂ) :
    graphAdditionRowFactor A * graphAdditionColumnFactor B = zeroBlockExtension (A + B) := by
  simp only [graphAdditionRowFactor, graphAdditionColumnFactor, zeroBlockExtension,
    fromBlocks_multiply, one_mul, mul_one, mul_zero, zero_mul, add_zero, zero_add, add_comm]

theorem zeroBlockExtension_gram_det (A : Matrix ι ι ℂ) :
    Matrix.det (1 + (zeroBlockExtension A).conjTranspose * zeroBlockExtension A) =
      Matrix.det (1 + A.conjTranspose * A) := by
  have hGram : 1 + (zeroBlockExtension A).conjTranspose * zeroBlockExtension A =
      fromBlocks (1 + A.conjTranspose * A) 0 0 (1 : Matrix ι ι ℂ) := by
    rw [zeroBlockExtension, fromBlocks_conjTranspose, fromBlocks_multiply]
    simp only [conjTranspose_zero, zero_mul, mul_zero, add_zero, zero_add]
    rw [← fromBlocks_one (l := ι) (m := ι), fromBlocks_add]
    simp
  rw [hGram, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one]

theorem zeroBlockExtension_graphEnergy (A : Matrix ι ι ℂ) :
    gramEnergy (zeroBlockExtension A) = gramEnergy A := by
  exact congrArg Complex.re (zeroBlockExtension_gram_det A)

theorem zeroBlockExtension_graphLogVolume (A : Matrix ι ι ℂ) :
    graphLogVolume (zeroBlockExtension A) = graphLogVolume A := by
  change Real.log (Real.sqrt (gramEnergy (zeroBlockExtension A))) = Real.log (Real.sqrt (gramEnergy A))
  rw [zeroBlockExtension_graphEnergy]

theorem graphAdditionRowFactor_gram_det (A : Matrix ι ι ℂ) :
    Matrix.det (1 + (graphAdditionRowFactor A).conjTranspose * graphAdditionRowFactor A) =
      Matrix.det ((2 : ℂ) • (1 : Matrix ι ι ℂ) + A * A.conjTranspose) := by
  rw [Matrix.det_one_add_mul_comm]
  have hGram : 1 + graphAdditionRowFactor A * (graphAdditionRowFactor A).conjTranspose =
      fromBlocks ((2 : ℂ) • (1 : Matrix ι ι ℂ) + A * A.conjTranspose) 0 0 (1 : Matrix ι ι ℂ) := by
    rw [graphAdditionRowFactor, fromBlocks_conjTranspose, fromBlocks_multiply]
    simp only [conjTranspose_one, conjTranspose_zero, one_mul, mul_one, zero_mul, mul_zero,
      add_zero, zero_add]
    rw [← fromBlocks_one (l := ι) (m := ι), fromBlocks_add]
    congr 1
    · rw [two_smul]
      abel
    all_goals simp
  rw [hGram, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one]

theorem graphAdditionColumnFactor_gram_det (A : Matrix ι ι ℂ) :
    Matrix.det (1 + (graphAdditionColumnFactor A).conjTranspose * graphAdditionColumnFactor A) =
      Matrix.det ((2 : ℂ) • (1 : Matrix ι ι ℂ) + A.conjTranspose * A) := by
  have hGram : 1 + (graphAdditionColumnFactor A).conjTranspose * graphAdditionColumnFactor A =
      fromBlocks ((2 : ℂ) • (1 : Matrix ι ι ℂ) + A.conjTranspose * A) 0 0 (1 : Matrix ι ι ℂ) := by
    rw [graphAdditionColumnFactor, fromBlocks_conjTranspose, fromBlocks_multiply]
    simp only [conjTranspose_one, conjTranspose_zero, one_mul, mul_one, zero_mul, mul_zero,
      add_zero, zero_add]
    rw [← fromBlocks_one (l := ι) (m := ι), fromBlocks_add]
    congr 1
    · rw [two_smul]
      abel
    all_goals simp
  rw [hGram, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one]

end PeriodicBands
