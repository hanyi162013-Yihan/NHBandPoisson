module

public import NHBandPoisson.OpenKernelActionWeight
public import NHBandPoisson.OpenBlockUnitary

/-! Regression of all shifted rows before projecting the output. -/

@[expose] public section

open scoped BigOperators ComplexConjugate Matrix

namespace NHBandPoisson

variable {J : Type*} [Fintype J]

theorem gaussianRowAction_smul (a x : J → ℂ) (c : ℂ) :
    gaussianRowAction a (c • x) = c * gaussianRowAction a x := by
  unfold gaussianRowAction
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

theorem gaussianRowLift_sub (a : J → ℂ) (u v : ℂ) :
    gaussianRowLift a (u-v) = gaussianRowLift a u - gaussianRowLift a v := by
  funext j
  simp [gaussianRowLift, mul_sub]

/-- Gaussian residual is a complex-linear map in the sampled row. -/
noncomputable def gaussianRowResidualLinear (a : J → ℂ) : (J → ℂ) →ₗ[ℂ] (J → ℂ) where
  toFun := gaussianRowResidual a
  map_add' x y := by
    rw [gaussianRowResidual, gaussianRowAction_add]
    funext j
    simp only [gaussianRowResidual, gaussianRowLift, Pi.add_apply, Pi.sub_apply]
    ring
  map_smul' c x := by
    rw [gaussianRowResidual, gaussianRowAction_smul]
    funext j
    simp only [RingHom.id_apply, gaussianRowResidual, gaussianRowLift, Pi.smul_apply,
      Pi.sub_apply, smul_eq_mul]
    ring

theorem gaussianRowResidual_sub_eq_regressed_sub (a x b : J → ℂ) :
    gaussianRowResidual a (x-b) = gaussianRowAtAction a (gaussianRowAction a b) x - b := by
  rw [gaussianRowAtAction, gaussianRowResidual, gaussianRowAction_sub, gaussianRowLift_sub]
  funext j
  simp only [gaussianRowResidual, Pi.sub_apply, Pi.add_apply]
  ring

variable {W ℓ : ℕ}

def openKernelInput (v : BandVector W ℓ) (b : Fin ℓ) : BandVector W ℓ :=
  fun j ↦ if OpenAdjacent b j.1 then v j else 0

/-- Condition every shifted row on sending the kernel vector to zero.
Rows within a block have the same regression operator. -/
noncomputable def openKernelFullResidual (v : BandVector W ℓ) (A : BandMatrix W ℓ) :
    BandMatrix W ℓ :=
  Matrix.of fun r ↦ gaussianRowResidual (openKernelInput v r.1) (A r)

theorem diagonalBlockMatrix_mul_rows (U : Fin ℓ → Matrix (Fin W) (Fin W) ℂ)
    (A : BandMatrix W ℓ) (b : Fin ℓ) (r : Fin W) :
    (diagonalBlockMatrix U * A) (b,r) = ∑ s, U b r s • A (b,s) := by
  funext j
  have h := congrArg (fun B : Matrix (Fin W) (Fin W) ℂ ↦ B r j.2)
    (extractBlock_diagonalBlockMatrix_mul U A b j.1)
  simpa only [extractBlock, Matrix.of_apply, Matrix.mul_apply, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul] using h

/-- Rotating the output rows commutes with the full centered regression.
Deleting the rotated row afterwards therefore gives the projected regression. -/
theorem openKernelFullResidual_mul_diagonalBlock (v : BandVector W ℓ)
    (U : Fin ℓ → Matrix (Fin W) (Fin W) ℂ) (A : BandMatrix W ℓ) :
    openKernelFullResidual v (diagonalBlockMatrix U * A) =
      diagonalBlockMatrix U * openKernelFullResidual v A := by
  funext r
  obtain ⟨b,i⟩ := r
  rw [diagonalBlockMatrix_mul_rows]
  let L := gaussianRowResidualLinear (openKernelInput v b)
  change L ((diagonalBlockMatrix U * A) (b,i)) = ∑ j, U b i j • L (A (b,j))
  rw [diagonalBlockMatrix_mul_rows, map_sum]
  apply Finset.sum_congr rfl
  intro j _
  exact L.map_smul (U b i j) (A (b,j))

theorem openKernelFullResidual_off_support (v : BandVector W ℓ) (A : BandMatrix W ℓ)
    {r j : Site W ℓ} (ha : A r j = 0) (h : ¬ OpenAdjacent r.1 j.1) :
    openKernelFullResidual v A r j = 0 := by
  simp [openKernelFullResidual, gaussianRowResidual, gaussianRowLift, openKernelInput, ha, h]

theorem openKernelFullResidual_mulVec_eq_zero (v : BandVector W ℓ) (A : BandMatrix W ℓ)
    (hA : ∀ r j, ¬ OpenAdjacent r.1 j.1 → A r j = 0)
    (hv : ∀ b, 0 < ∑ j, ‖openKernelInput v b j‖^2) :
    openKernelFullResidual v A *ᵥ v = 0 := by
  funext r
  change (∑ j, openKernelFullResidual v A r j * v j) = 0
  rw [← gaussianRowAction_residual _ (A r) (hv r.1)]
  unfold gaussianRowAction
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : OpenAdjacent r.1 j.1
  · simp only [openKernelFullResidual, Matrix.of_apply, openKernelInput, ite_eq_left hj]
    exact mul_comm _ _
  · have he := openKernelFullResidual_off_support v A (hA r j hj) hj
    change openKernelFullResidual v A r j * v j = openKernelInput v r.1 j * openKernelFullResidual v A r j
    simp [he]

end NHBandPoisson
