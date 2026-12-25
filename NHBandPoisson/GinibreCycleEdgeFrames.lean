module

public import NHBandPoisson.GinibreFrameNormalAverage

/-! Fourier splitting of the cycle difference into its nonconstant and constant modes. -/

@[expose] public noncomputable section

open Matrix
open scoped Kronecker

namespace NHBandPoisson

variable {J : Type*} [Fintype J] [DecidableEq J]

def ginibreCycleModeEquiv (l : ℕ) (J : Type*) : ((J × Fin l) ⊕ J) ≃ (J × Fin (l+1)) where
  toFun := Sum.elim (fun p ↦ (p.1,p.2.succ)) (fun j ↦ (j,0))
  invFun := fun p ↦ Fin.cases (.inr p.1) (fun t ↦ .inl (p.1,t)) p.2
  left_inv := by rintro (⟨j,t⟩|j) <;> simp
  right_inv := by rintro ⟨j,t⟩; refine Fin.cases ?_ (fun u ↦ ?_) t <;> simp

local notation "A" l => ((J × Fin l) ⊕ J)
local notation "P" l => (J × Fin (l+1))

def ginibreFlavoredCycleDifference (l : ℕ) : Matrix (A l) (A l) ℂ :=
  ((1:Matrix J J ℂ) ⊗ₖ (ginibreForwardShiftComplex (l+1)-1)).submatrix
    (ginibreCycleModeEquiv l J) (ginibreCycleModeEquiv l J)

def ginibreFlavoredCycleFourier (l : ℕ) : Matrix (A l) (A l) ℂ :=
  ((1:Matrix J J ℂ) ⊗ₖ (ginibreUnitaryCycleFourier l).val).submatrix
    (ginibreCycleModeEquiv l J) (ginibreCycleModeEquiv l J)

def ginibreCycleNormalColumns (l : ℕ) : Matrix (A l) J ℂ :=
  (ginibreConstantSiteFrame l).submatrix (ginibreCycleModeEquiv l J) id

def ginibreCycleNonconstantColumns (l : ℕ) : Matrix (A l) (J × Fin l) ℂ :=
  (ginibreFlavoredCycleFourier l).submatrix id Sum.inl

omit [Fintype J] in
theorem ginibreCycleFourier_eq_fromCols (l : ℕ) :
    (ginibreFlavoredCycleFourier l : Matrix (A l) (A l) ℂ) =
      Matrix.fromCols (ginibreCycleNonconstantColumns l) (ginibreCycleNormalColumns l) := by
  ext i (j|j)
  · rfl
  · simp [ginibreFlavoredCycleFourier,ginibreCycleNormalColumns,ginibreConstantSiteFrame,
      ginibreCycleModeEquiv,ginibreUnitaryCycleFourier_first_col,mul_comm]

theorem ginibreFlavoredCycleFourier_mem_unitary (l : ℕ) :
    (ginibreFlavoredCycleFourier l : Matrix (A l) (A l) ℂ)∈Matrix.unitaryGroup (A l) ℂ := by
  let U := (ginibreUnitaryCycleFourier l).val
  have hU : Uᴴ*U=1 := Unitary.star_mul_self_of_mem (ginibreUnitaryCycleFourier l).property
  apply Matrix.mem_unitaryGroup_iff'.mpr
  change (ginibreFlavoredCycleFourier l : Matrix (A l) (A l) ℂ)ᴴ*
    ginibreFlavoredCycleFourier l=1
  unfold ginibreFlavoredCycleFourier
  rw [Matrix.conjTranspose_submatrix,Matrix.submatrix_mul_equiv,
    Matrix.conjTranspose_kronecker,← Matrix.mul_kronecker_mul,Matrix.conjTranspose_one,
    Matrix.one_mul,hU,Matrix.one_kronecker_one,Matrix.submatrix_one_equiv]

theorem ginibreFlavoredCycleFourier_diagonalizes (l : ℕ) :
    let U : Matrix (A l) (A l) ℂ := ginibreFlavoredCycleFourier l
    Uᴴ*ginibreFlavoredCycleDifference l*U =
      Matrix.fromBlocks ((1:Matrix J J ℂ) ⊗ₖ ginibreCycleDifferenceNonconstant l) 0 0 0 := by
  dsimp only [ginibreFlavoredCycleFourier,ginibreFlavoredCycleDifference]
  rw [Matrix.conjTranspose_submatrix,Matrix.submatrix_mul_equiv,Matrix.submatrix_mul_equiv,
    Matrix.conjTranspose_kronecker,← Matrix.mul_kronecker_mul,← Matrix.mul_kronecker_mul,
    Matrix.conjTranspose_one,Matrix.one_mul,Matrix.one_mul,
    ginibreUnitaryCycleFourier_diagonalizes_difference]
  ext (i|i) (j|j)
  · simp only [Matrix.submatrix_apply,Matrix.fromBlocks_apply₁₁,
      ginibreCycleDifferenceNonconstant]
    simp [ginibreCycleModeEquiv,Matrix.diagonal_apply]
  · simp [ginibreCycleModeEquiv]
  · simp [ginibreCycleModeEquiv,Matrix.diagonal_apply]
  · simp [ginibreCycleModeEquiv]

end NHBandPoisson
