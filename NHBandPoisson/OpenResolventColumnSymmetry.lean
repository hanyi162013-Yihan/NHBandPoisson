module

public import NHBandPoisson.OpenBlockUnitary
public import NHBandPoisson.BoxResolventMoments
public import Mathlib.LinearAlgebra.Matrix.Permutation

/-! Relabel the within-block coordinates of an open Gaussian matrix. -/

@[expose] public section

open MeasureTheory
open scoped BigOperators ENNReal Matrix

namespace NHBandPoisson

variable {W ℓ : ℕ}

def blockCoordinatePermutation (ℓ : ℕ) (σ : Equiv.Perm (Fin W)) : Equiv.Perm (Site W ℓ) :=
  (Equiv.refl (Fin ℓ)).prodCongr σ

theorem diagonalBlock_permMatrix_conjugation (σ : Equiv.Perm (Fin W)) (A : BandMatrix W ℓ) :
    diagonalBlockMatrix (fun _ ↦ σ.permMatrix ℂ) * A * (diagonalBlockMatrix (fun _ ↦ σ.permMatrix ℂ))ᴴ =
      A.submatrix (blockCoordinatePermutation ℓ σ) (blockCoordinatePermutation ℓ σ) := by
  have hLeft (B : Matrix (Fin W) (Fin W) ℂ) (i j : Fin W) :
      (σ.permMatrix ℂ * B) i j = B (σ i) j := by
    change (σ.permMatrix ℂ *ᵥ B.col j) i = _
    rw [Matrix.permMatrix_mulVec]
    rfl
  have hRight (B : Matrix (Fin W) (Fin W) ℂ) (i j : Fin W) :
      (B * (σ.permMatrix ℂ)ᴴ) i j = B i (σ j) := by
    rw [Matrix.conjTranspose_permMatrix]
    change (B.row i ᵥ* (σ⁻¹).permMatrix ℂ) j = _
    rw [Matrix.vecMul_permMatrix]
    rfl
  ext i j
  change extractBlock (diagonalBlockMatrix (fun _ ↦ σ.permMatrix ℂ) * A *
      (diagonalBlockMatrix (fun _ ↦ σ.permMatrix ℂ))ᴴ) i.1 j.1 i.2 j.2 =
    A (i.1,σ i.2) (j.1,σ j.2)
  rw [diagonalBlockMatrix_conjTranspose,extractBlock_mul_diagonalBlockMatrix,
    extractBlock_diagonalBlockMatrix_mul,hRight,hLeft]
  rfl

theorem openMatrixLaw_map_blockCoordinatePermutation (σ : Equiv.Perm (Fin W)) :
    (openMatrixLaw W ℓ).map (fun A ↦ A.submatrix (blockCoordinatePermutation ℓ σ)
      (blockCoordinatePermutation ℓ σ)) = openMatrixLaw W ℓ := by
  have hU : σ.permMatrix ℂ * (σ.permMatrix ℂ)ᴴ = 1 := by
    rw [Matrix.conjTranspose_permMatrix,← Matrix.permMatrix_mul,inv_mul_cancel,Matrix.permMatrix_one]
  have h := openMatrixLaw_map_diagonalBlock_conjugation (fun _ : Fin ℓ ↦ σ.permMatrix ℂ) (fun _ ↦ hU)
  simpa only [diagonalBlock_permMatrix_conjugation] using h

theorem shiftedBandMatrix_submatrix_perm (A : BandMatrix W ℓ) (z : ℂ) (τ : Equiv.Perm (Site W ℓ)) :
    shiftedBandMatrix (A.submatrix τ τ) z = (shiftedBandMatrix A z).submatrix τ τ := by
  ext i j
  simp [shiftedBandMatrix,Matrix.one_apply,τ.injective.eq_iff]

theorem blockMass_resolventColumn_blockCoordinatePermutation (σ : Equiv.Perm (Fin W))
    (A : BandMatrix W ℓ) (z : ℂ) (b c : Fin ℓ) (a : Fin W) :
    let τ := blockCoordinatePermutation ℓ σ
    blockMass ((shiftedBandMatrix (A.submatrix τ τ) z)⁻¹.col (c,a)) b =
      blockMass ((shiftedBandMatrix A z)⁻¹.col (c,σ a)) b := by
  let τ := blockCoordinatePermutation ℓ σ
  change blockMass ((shiftedBandMatrix (A.submatrix τ τ) z)⁻¹.col (c,a)) b =
    blockMass ((shiftedBandMatrix A z)⁻¹.col (c,σ a)) b
  rw [shiftedBandMatrix_submatrix_perm,Matrix.inv_submatrix_equiv]
  unfold blockMass
  exact Equiv.sum_comp σ (fun j ↦ ‖(shiftedBandMatrix A z)⁻¹ (b,j) (c,σ a)‖^2)

theorem measurable_resolventBlockColumnMoment (z : ℂ) (b : Fin ℓ) (i : Site W ℓ) (p : ℝ) :
    Measurable (fun A : BandMatrix W ℓ ↦ ENNReal.ofReal ((blockMass ((shiftedBandMatrix A z)⁻¹.col i) b)^p)) := by
  apply ENNReal.measurable_ofReal.comp
  apply (measurable_realRpow_const p).comp
  unfold blockMass
  apply Finset.measurable_fun_sum
  intro j _
  exact (((measurable_complexMatrixInverse.comp (continuous_shiftedBandMatrix z).measurable).eval_matrix
    (i := (b,j)) (j := i)).norm.pow_const 2)

theorem lintegral_openResolventBlockColumnMoment_eq (z : ℂ) (b c : Fin ℓ) (a d : Fin W) (p : ℝ) :
    (∫⁻ A, ENNReal.ofReal ((blockMass ((shiftedBandMatrix A z)⁻¹.col (c,a)) b)^p)
      ∂openMatrixLaw W ℓ) =
    ∫⁻ A, ENNReal.ofReal ((blockMass ((shiftedBandMatrix A z)⁻¹.col (c,d)) b)^p)
      ∂openMatrixLaw W ℓ := by
  let σ := Equiv.swap a d
  let τ := blockCoordinatePermutation ℓ σ
  let T (A : BandMatrix W ℓ) := A.submatrix τ τ
  let F (A : BandMatrix W ℓ) := ENNReal.ofReal ((blockMass ((shiftedBandMatrix A z)⁻¹.col (c,a)) b)^p)
  have hT : Measurable T := (continuous_id.matrix_submatrix τ τ).measurable
  have hF : Measurable F := measurable_resolventBlockColumnMoment z b (c,a) p
  have hL : (openMatrixLaw W ℓ).map T = openMatrixLaw W ℓ := openMatrixLaw_map_blockCoordinatePermutation σ
  change (∫⁻ A, F A ∂openMatrixLaw W ℓ) = _
  nth_rw 1 [← hL]
  rw [lintegral_map hF hT]
  apply lintegral_congr
  intro A
  unfold F T
  rw [blockMass_resolventColumn_blockCoordinatePermutation]
  simp [σ]

end NHBandPoisson
