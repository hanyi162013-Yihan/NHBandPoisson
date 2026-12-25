module

public import NHBandPoisson.CrossoverPhysicalRawBorder
public import NHBandPoisson.CrossoverPhysicalCausalGauge

/-! The raw site and edge normal fields are the two physical frame
factors times the single constant-mode normalization. -/

@[expose] public noncomputable section

open Matrix
open scoped Kronecker

namespace NHBandPoisson

variable {l k : ℕ}
local notation "J" => Fin (l+1)
local notation "F" => Fin (k+1)
local notation "P" => F×F
local notation "A" => (P×Fin l)⊕P
local notation "I" => J×P
local notation "M" => Matrix F F ℂ
local notation "X" => (GinibreHermitianComponent (k+1)→RingIncrements (l+1))

private theorem ginibreCycleFrameAdjoint_inv_conjTranspose
    {K : Type*} [Fintype K] [DecidableEq K] (H : J→Matrix K K ℂ)
    (hH : ∀ i,IsUnit (H i).det) :
    (ginibreCycleFrameAdjoint l H)⁻¹ᴴ=ginibreCycleFrameAdjoint l (fun i ↦ (H i)⁻¹ᴴ) := by
  have hInv : (Matrix.blockDiagonal H)⁻¹=Matrix.blockDiagonal (fun i ↦ (H i)⁻¹) := by
    apply Matrix.inv_eq_right_inv
    rw [← Matrix.blockDiagonal_mul]
    simp only [Matrix.mul_nonsing_inv _ (hH _)]
    exact Matrix.blockDiagonal_one
  simp only [ginibreCycleFrameAdjoint,Matrix.inv_submatrix_equiv,Matrix.conjTranspose_submatrix,
    Matrix.conjTranspose_nonsing_inv,Matrix.conjTranspose_conjTranspose,hInv,
    Matrix.blockDiagonal_conjTranspose]

private theorem ginibreCycleFrameAdjoint_normal_apply (H : J→M) (i : I) (j : P) :
    let e := ginibreCycleModeToRingIndex l P
    (ginibreCycleFrameAdjoint l (fun t ↦ H t ⊗ₖ (1:M))*ginibreCycleNormalColumns l : Matrix A P ℂ)
      (e.symm i) j=ginibreRingFrameNormalScale l*((H i.1)ᴴ ⊗ₖ (1:M)) i.2 j := by
  intro e
  have hMode := ginibreRingAmplitudeFrame_in_modes H
  rw [← hMode]
  rcases i with ⟨s,a,b⟩
  rcases j with ⟨c,d⟩
  simp only [Matrix.submatrix_apply,Function.comp_apply,show ginibreCycleModeToRingIndex l P
    (e.symm (s,a,b))=(s,a,b) from e.apply_symm_apply _]
  change (ginibreRingFrameNormalScale l*(H s)ᴴ a c)*(1:M) b d=
    ginibreRingFrameNormalScale l*((H s)ᴴ a c*(1:M) b d)
  rw [mul_assoc]

theorem crossoverPhysicalRawNormals_apply (x : X) (i : I) (j : P) :
    let H := ginibreFramePhysicalPrefix x
    let C := crossoverPhysicalRawNormals x
    let c := ginibreRingFrameNormalScale l
    C (.inl i) (.inl j)=c*((H i.1)ᴴ ⊗ₖ (1:M)) i.2 j ∧
    C (.inl i) (.inr j)=0 ∧ C (.inr i) (.inl j)=0 ∧
    C (.inr i) (.inr j)=c*((H i.1)⁻¹ ⊗ₖ (1:M)) i.2 j := by
  intro H C c
  refine ⟨ginibreCycleFrameAdjoint_normal_apply H i j,rfl,rfl,?_⟩
  let e := ginibreCycleModeToRingIndex l P
  change ((ginibreCycleFrameAdjoint l (fun s ↦ H s ⊗ₖ (1:M)))⁻¹ᴴ*ginibreCycleNormalColumns l : Matrix A P ℂ)
    (e.symm i) j=_
  have hU (s : J) : IsUnit (H s ⊗ₖ (1:M)).det := ginibreFrameTensorPhysicalPrefix_isUnit x s
  rw [ginibreCycleFrameAdjoint_inv_conjTranspose (fun s ↦ H s ⊗ₖ (1:M)) hU]
  have hEq (s : J) : (H s ⊗ₖ (1:M))⁻¹ᴴ=(H s)⁻¹ᴴ ⊗ₖ (1:M) := by
    rw [Matrix.inv_kronecker,inv_one,Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one]
  simp_rw [hEq]
  rw [ginibreCycleFrameAdjoint_normal_apply,Matrix.conjTranspose_conjTranspose]

end NHBandPoisson
