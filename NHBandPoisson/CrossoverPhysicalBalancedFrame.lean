module

public import NHBandPoisson.CrossoverPhysicalCalibratedBorder
public import NHBandPoisson.CrossoverPhysicalRawNormalReadout
public import NHBandPoisson.CrossoverBalancedCutBorder

/-! Sitewise similarity for the physical residual and its exact normal readout. -/

@[expose] public noncomputable section

open Matrix
open scoped Kronecker BigOperators

namespace NHBandPoisson

variable {l k : ℕ}
local notation "J" => Fin (l+1)
local notation "F" => Fin (k+1)
local notation "P" => F×F
local notation "I" => J×P
local notation "M" => Matrix F F ℂ
local notation "H" => Matrix P P ℂ
local notation "A" => Matrix (I⊕I) (I⊕I) ℂ
local notation "U" => ComplexUnitary F
local notation "X" => (GinibreHermitianComponent (k+1)→RingIncrements (l+1))

def crossoverFrameDiagonal (T : J→H) : Matrix I I ℂ :=
  (Matrix.blockDiagonal T).submatrix (Equiv.prodComm J P) (Equiv.prodComm J P)

theorem crossoverFrameDiagonal_mul (T V : J→H) :
    crossoverFrameDiagonal T*crossoverFrameDiagonal V=crossoverFrameDiagonal (fun j ↦ T j*V j) :=
by
  simp only [crossoverFrameDiagonal,Matrix.submatrix_mul_equiv,Matrix.blockDiagonal_mul]

theorem crossoverFrameDiagonal_det_isUnit (T : J→H) (hT : ∀ i,IsUnit (T i).det) :
    IsUnit (crossoverFrameDiagonal T).det := by
  have hInv : crossoverFrameDiagonal T*crossoverFrameDiagonal (fun j ↦ (T j)⁻¹)=1 := by
    rw [crossoverFrameDiagonal_mul]
    simp only [Matrix.mul_nonsing_inv _ (hT _),crossoverFrameDiagonal]
    change (Matrix.blockDiagonal (1:J→H)).submatrix _ _=1
    rw [Matrix.blockDiagonal_one,Matrix.submatrix_one_equiv]
  exact Matrix.isUnit_det_of_right_inverse hInv

theorem crossoverFrameDiagonal_inv (T : J→H) (hT : ∀ i,IsUnit (T i).det) :
    (crossoverFrameDiagonal T)⁻¹=crossoverFrameDiagonal (fun j ↦ (T j)⁻¹) := by
  apply Matrix.inv_eq_right_inv
  rw [crossoverFrameDiagonal_mul]
  simp only [Matrix.mul_nonsing_inv _ (hT _),crossoverFrameDiagonal]
  change (Matrix.blockDiagonal (1:J→H)).submatrix _ _=1
  rw [Matrix.blockDiagonal_one,Matrix.submatrix_one_equiv]

theorem crossoverFrameDiagonal_mul_normal (T V : J→H) :
    crossoverFrameDiagonal T*crossoverBlockCausalOuterLeft V=
      crossoverBlockCausalOuterLeft (fun i ↦ T i*V i) := by
  ext ⟨i,p⟩ q
  rw [Matrix.mul_apply,Fintype.sum_prod_type]
  change (∑ j, ∑ r, (if i=j then T i p r else 0)*V j r q)=_
  simp only [ite_mul,zero_mul,Finset.sum_ite_irrel,Finset.sum_const_zero,Finset.sum_ite_eq,
    Finset.mem_univ,ite_true,crossoverBlockCausalOuterLeft,Matrix.mul_apply]

theorem crossoverFrameDiagonal_normal_mul (T V : J→H) :
    crossoverBlockCausalOuterRight V*crossoverFrameDiagonal T=
      crossoverBlockCausalOuterRight (fun i ↦ V i*T i) := by
  ext p ⟨j,q⟩
  rw [Matrix.mul_apply,Fintype.sum_prod_type]
  change (∑ i,∑ r,V i p r*(if i=j then T i r q else 0))=_
  simp only [mul_ite,mul_zero,Finset.sum_ite_irrel,Finset.sum_const_zero,Finset.sum_ite_eq',
    Finset.mem_univ,ite_true,crossoverBlockCausalOuterRight,Matrix.mul_apply]

theorem ginibreRingSiteFlavorUnitary_eq_crossoverFrameDiagonal (y : J→U) :
    (ginibreRingSiteFlavorUnitary y).val=crossoverFrameDiagonal (fun i ↦ (1:M) ⊗ₖ (y i).val) := by
  ext ⟨i,a,b⟩ ⟨j,c,d⟩
  by_cases h : i=j
  · subst j
    by_cases h₁ : a=c
    · subst c
      simp [ginibreRingSiteFlavorUnitary,ginibreRingFlavorDiagonal,ginibreRingFlavorBlocks,
        crossoverFrameDiagonal,Matrix.submatrix_apply,Matrix.blockDiagonal_apply_eq,Matrix.kronecker_apply]
    · simp [ginibreRingSiteFlavorUnitary,ginibreRingFlavorDiagonal,ginibreRingFlavorBlocks,
        crossoverFrameDiagonal,Matrix.submatrix_apply,Matrix.blockDiagonal_apply_eq,Matrix.kronecker_apply,h₁]
  · simp [ginibreRingSiteFlavorUnitary,ginibreRingFlavorDiagonal,ginibreRingFlavorBlocks,
      crossoverFrameDiagonal,Matrix.submatrix_apply,Matrix.blockDiagonal_apply',h]

def crossoverPhysicalBalancedFrame (h : J→M) (y : J→U) (s : ℂ) : A :=
  Matrix.fromBlocks (crossoverFrameDiagonal (fun i ↦ crossoverPhysicalCausalTopFrame (h i))) 0 0
    (crossoverFrameDiagonal (fun i ↦ s • crossoverPhysicalCausalBottomFrame (h i) (y i)))

private theorem crossoverPhysicalCausalTopFrame_det_isUnit {E : M} (hE : IsUnit E.det) :
    IsUnit (crossoverPhysicalCausalTopFrame E).det := by
  have h : IsUnit Eᴴ.det := by rw [Matrix.det_conjTranspose]; exact hE.star
  exact (Matrix.isUnit_iff_isUnit_det _).mp
    (Matrix.IsUnit.kronecker ((Matrix.isUnit_iff_isUnit_det _).mpr h) isUnit_one)

private theorem crossoverPhysicalCausalBottomFrame_det_isUnit {E : M} (hE : IsUnit E.det) (v : U) :
    IsUnit (crossoverPhysicalCausalBottomFrame E v).det := by
  have h : IsUnit v.val := (Matrix.isUnit_iff_isUnit_det _).mpr
    (Matrix.isUnit_det_of_right_inverse (complexUnitary_mul_conjTranspose v))
  exact (Matrix.isUnit_iff_isUnit_det _).mp
    (Matrix.IsUnit.kronecker ((Matrix.isUnit_iff_isUnit_det _).mpr
      (Matrix.isUnit_nonsing_inv_det_iff.mpr hE)) h)

theorem crossoverPhysicalBalancedFrame_det_isUnit (h : J→M) (hh : ∀ i,IsUnit (h i).det)
    (y : J→U) {s : ℂ} (hs : s≠0) :
    IsUnit (crossoverPhysicalBalancedFrame h y s).det := by
  rw [crossoverPhysicalBalancedFrame,Matrix.det_fromBlocks_zero₂₁]
  apply IsUnit.mul
  · exact crossoverFrameDiagonal_det_isUnit _ (fun i ↦ crossoverPhysicalCausalTopFrame_det_isUnit (hh i))
  · apply crossoverFrameDiagonal_det_isUnit
    intro i
    rw [Matrix.det_smul]
    exact ((isUnit_iff_ne_zero.mpr hs).pow _).mul (crossoverPhysicalCausalBottomFrame_det_isUnit (hh i) (y i))

theorem crossoverPhysicalRawNormals_eq_blocks (x : X) :
    let h := ginibreFramePhysicalPrefix x
    let c := ginibreRingFrameNormalScale l
    crossoverPhysicalRawNormals x=
      Matrix.fromBlocks (crossoverBlockCausalOuterLeft (fun i ↦ c • ((h i)ᴴ ⊗ₖ (1:M)))) 0 0
        (crossoverBlockCausalOuterLeft (fun i ↦ c • ((h i)⁻¹ ⊗ₖ (1:M)))) := by
  intro h c
  ext (i|i) (j|j)
  · exact (crossoverPhysicalRawNormals_apply x i j).1
  · exact (crossoverPhysicalRawNormals_apply x i j).2.1
  · exact (crossoverPhysicalRawNormals_apply x i j).2.2.1
  · exact (crossoverPhysicalRawNormals_apply x i j).2.2.2

end NHBandPoisson
