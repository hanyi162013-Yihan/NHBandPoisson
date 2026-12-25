module

public import NHBandPoisson.OpenBox
public import NHBandPoisson.BlockUnitary

/-! Blockwise unitary conjugation of the ordinary open Gaussian ensemble. -/

@[expose] public section

open MeasureTheory
open scoped Matrix

namespace NHBandPoisson

variable {W ℓ : ℕ}

theorem extractBlock_cutPeriodicWrap (A : BandMatrix W ℓ) (b c : Fin ℓ) :
    extractBlock (cutPeriodicWrap A) b c =
      if OpenAdjacent b c then extractBlock A b c else 0 := by
  ext r s
  by_cases h : OpenAdjacent b c <;> simp [extractBlock, cutPeriodicWrap, h]

theorem cutPeriodicWrap_diagonalBlock_transform (U V : Fin ℓ → Matrix (Fin W) (Fin W) ℂ)
    (A : BandMatrix W ℓ) :
    cutPeriodicWrap (diagonalBlockMatrix U * A * (diagonalBlockMatrix V)ᴴ) =
      diagonalBlockMatrix U * cutPeriodicWrap A * (diagonalBlockMatrix V)ᴴ := by
  have he (b c : Fin ℓ) :
      extractBlock (cutPeriodicWrap (diagonalBlockMatrix U * A * (diagonalBlockMatrix V)ᴴ)) b c =
        extractBlock (diagonalBlockMatrix U * cutPeriodicWrap A * (diagonalBlockMatrix V)ᴴ) b c := by
    simp only [diagonalBlockMatrix_conjTranspose, extractBlock_cutPeriodicWrap,
      extractBlock_mul_diagonalBlockMatrix, extractBlock_diagonalBlockMatrix_mul]
    split <;> simp
  ext j k
  exact congrArg (fun T : Matrix (Fin W) (Fin W) ℂ ↦ T j.2 k.2) (he j.1 k.1)

/-- Cutting the wraparound bonds preserves separate unitary invariance
in the row and column blocks. -/
theorem openMatrixLaw_map_diagonalBlock_transform (U V : Fin ℓ → Matrix (Fin W) (Fin W) ℂ)
    (hU : ∀ b, U b * (U b)ᴴ = 1) (hV : ∀ b, V b * (V b)ᴴ = 1) :
    (openMatrixLaw W ℓ).map (fun A ↦ diagonalBlockMatrix U * A * (diagonalBlockMatrix V)ᴴ) =
      openMatrixLaw W ℓ := by
  let C (A : BandMatrix W ℓ) := diagonalBlockMatrix U * A * (diagonalBlockMatrix V)ᴴ
  have hC : Measurable C := ((continuous_const.mul continuous_id).mul continuous_const).measurable
  have hM := (continuous_cutPeriodicWrap W ℓ).measurable
  have he : C ∘ cutPeriodicWrap = cutPeriodicWrap ∘ C :=
    funext fun A ↦ (cutPeriodicWrap_diagonalBlock_transform U V A).symm
  change (openMatrixLaw W ℓ).map C = _
  rw [← matrixLaw_map_cutPeriodicWrap, Measure.map_map hC hM, he,
    ← Measure.map_map hM hC, show (matrixLaw W ℓ).map C = matrixLaw W ℓ from
      matrixLaw_map_diagonalBlock_transform U V hU hV]

theorem cutPeriodicWrap_diagonalBlock_conjugation (U : Fin ℓ → Matrix (Fin W) (Fin W) ℂ)
    (A : BandMatrix W ℓ) :
    cutPeriodicWrap (diagonalBlockMatrix U * A * (diagonalBlockMatrix U)ᴴ) =
      diagonalBlockMatrix U * cutPeriodicWrap A * (diagonalBlockMatrix U)ᴴ :=
  cutPeriodicWrap_diagonalBlock_transform U U A

theorem openMatrixLaw_map_diagonalBlock_conjugation (U : Fin ℓ → Matrix (Fin W) (Fin W) ℂ)
    (hU : ∀ b, U b * (U b)ᴴ = 1) :
    (openMatrixLaw W ℓ).map (fun A ↦ diagonalBlockMatrix U * A * (diagonalBlockMatrix U)ᴴ) =
      openMatrixLaw W ℓ :=
  openMatrixLaw_map_diagonalBlock_transform U U hU hU

/-- The open Gaussian law is invariant under rotating the output rows
within each block, with the input coordinates kept fixed. -/
theorem openMatrixLaw_map_diagonalBlock_mul (U : Fin ℓ → Matrix (Fin W) (Fin W) ℂ)
    (hU : ∀ b, U b * (U b)ᴴ = 1) :
    (openMatrixLaw W ℓ).map (fun A ↦ diagonalBlockMatrix U * A) = openMatrixLaw W ℓ := by
  have h := openMatrixLaw_map_diagonalBlock_transform U (fun _ ↦ 1) hU (by simp)
  simpa only [diagonalBlockMatrix_one, Matrix.conjTranspose_one, Matrix.mul_one] using h

end NHBandPoisson
