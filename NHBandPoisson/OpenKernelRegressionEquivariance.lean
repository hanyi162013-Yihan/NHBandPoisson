module

public import NHBandPoisson.OpenKernelProjectedRegression
public import NHBandPoisson.RegressionEquivariance

/-! Block-unitary equivariance of the exact open-chain regression. -/

@[expose] public section

open scoped Matrix BigOperators ComplexConjugate

namespace NHBandPoisson

variable {W ℓ : ℕ}

noncomputable def openKernelCorrectionTerm (b : Fin ℓ) (v u : BandVector W ℓ) : BandMatrix W ℓ :=
  let w := openKernelInput v b
  Matrix.vecMulVec (((directionLengthSq w : ℂ)⁻¹) • keepBlocks (fun j ↦ j=b) u)
    (fun j ↦ conj (w j))

theorem openKernelFullResidual_eq_correction (v : BandVector W ℓ) (A : BandMatrix W ℓ)
    (hA : ∀ r j, ¬OpenAdjacent r.1 j.1 → A r j = 0) :
    openKernelFullResidual v A = A + ∑ b, openKernelCorrectionTerm b v (-(A *ᵥ v)) := by
  ext r j
  let u := -(A *ᵥ v)
  have hK (b : Fin ℓ) (hb : b ≠ r.1) : openKernelCorrectionTerm b v u r j = 0 := by
    simp [openKernelCorrectionTerm,keepBlocks,Matrix.vecMulVec_apply,Ne.symm hb]
  have hsum : (∑ b, openKernelCorrectionTerm b v u r j) = openKernelCorrectionTerm r.1 v u r j :=
    Finset.sum_eq_single r.1 (fun b _ hb ↦ hK b hb) (by simp)
  have hAction : gaussianRowAction (openKernelInput v r.1) (A r) = (A *ᵥ v) r := by
    unfold gaussianRowAction Matrix.mulVec dotProduct
    apply Finset.sum_congr rfl
    intro k _
    by_cases hk : OpenAdjacent r.1 k.1
    · simp [openKernelInput,hk,mul_comm]
    · simp [openKernelInput,hk,hA r k hk]
  rw [Matrix.add_apply, Matrix.sum_apply, hsum]
  simp only [openKernelFullResidual,Matrix.of_apply,gaussianRowResidual,gaussianRowLift,Pi.sub_apply,
    openKernelCorrectionTerm,keepBlocks,Matrix.vecMulVec_apply,Pi.smul_apply,ite_true,
    smul_eq_mul,directionLengthSq,hAction,u,Pi.neg_apply]
  ring

theorem openKernelFullResidual_diagonalBlock_conjugation
    (U : Fin ℓ → Matrix (Fin W) (Fin W) ℂ) (hU : ∀ b, (U b)ᴴ * U b = 1)
    (v : BandVector W ℓ) (A : BandMatrix W ℓ)
    (hA : ∀ r j, ¬OpenAdjacent r.1 j.1 → A r j = 0) :
    let D := diagonalBlockMatrix U
    openKernelFullResidual (D *ᵥ v) (D * A * Dᴴ) = D * openKernelFullResidual v A * Dᴴ := by
  let D := diagonalBlockMatrix U
  have hD : Dᴴ * D = 1 := diagonalBlockMatrix_conjTranspose_mul U hU
  have hcut : cutPeriodicWrap A = A := by
    ext r j
    by_cases h : OpenAdjacent r.1 j.1 <;> simp [cutPeriodicWrap,h,hA]
  have hcut' : cutPeriodicWrap (D * A * Dᴴ) = D * A * Dᴴ := by
    rw [cutPeriodicWrap_diagonalBlock_conjugation, hcut]
  have hA' (r j : Site W ℓ) (h : ¬OpenAdjacent r.1 j.1) : (D * A * Dᴴ) r j = 0 := by
    rw [← hcut']
    simp [cutPeriodicWrap,h]
  have hMove : -( (D * A * Dᴴ) *ᵥ (D *ᵥ v)) = D *ᵥ (-(A *ᵥ v)) := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_assoc (D * A), hD, Matrix.mul_one,
      ← Matrix.mulVec_mulVec, Matrix.mulVec_neg]
  have hterm (b : Fin ℓ) :
      openKernelCorrectionTerm b (D *ᵥ v) (D *ᵥ (-(A *ᵥ v))) =
        D * openKernelCorrectionTerm b v (-(A *ᵥ v)) * Dᴴ := by
    have hmask : openKernelInput (D *ᵥ v) b = D *ᵥ openKernelInput v b :=
      keepBlocks_diagonalBlockMatrix_mulVec U (OpenAdjacent b) v
    dsimp only [openKernelCorrectionTerm]
    rw [hmask, keepBlocks_diagonalBlockMatrix_mulVec,
      show directionLengthSq (D *ᵥ openKernelInput v b) =
        directionLengthSq (openKernelInput v b) from
          sum_norm_sq_mulVec_of_conjTranspose_mul_eq_one D hD _,
      mixedProjector_mulVec, Matrix.mulVec_smul]
  change openKernelFullResidual (D *ᵥ v) (D * A * Dᴴ) = D * openKernelFullResidual v A * Dᴴ
  rw [openKernelFullResidual_eq_correction _ _ hA',openKernelFullResidual_eq_correction v A hA,hMove]
  simp only [mul_add,add_mul,Finset.mul_sum,Finset.sum_mul,hterm]

end NHBandPoisson
