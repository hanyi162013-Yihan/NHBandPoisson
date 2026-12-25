module

public import NHBandPoisson.CrossoverPhysicalBalancedFrame

/-! The unperturbed normal readout and incoming zero mode in balanced
physical coordinates. -/

@[expose] public noncomputable section

open Matrix
open scoped Kronecker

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

theorem crossoverPhysicalBalancedNormal_leftGauge (x : X) (y : J→U) :
    let h := ginibreFramePhysicalPrefix x
    let c := ginibreRingFrameNormalScale l
    (ginibreAugmentedLeftUnitary (ginibreRingSiteFlavorUnitary y)).val*crossoverPhysicalRawNormals x =
      c • Matrix.fromBlocks
        (crossoverBlockCausalOuterLeft (fun i ↦ crossoverPhysicalCausalTopFrame (h i))) 0 0
        (crossoverBlockCausalOuterLeft (fun i ↦ crossoverPhysicalCausalBottomFrame (h i) (y i))) := by
  intro h c
  rw [crossoverPhysicalRawNormals_eq_blocks]
  change Matrix.fromBlocks (1 : Matrix I I ℂ) 0 0 (ginibreRingSiteFlavorUnitary y).val *
    Matrix.fromBlocks (crossoverBlockCausalOuterLeft (fun i ↦ c • ((h i)ᴴ ⊗ₖ (1:M)))) 0 0
      (crossoverBlockCausalOuterLeft (fun i ↦ c • ((h i)⁻¹ ⊗ₖ (1:M)))) = _
  rw [ginibreRingSiteFlavorUnitary_eq_crossoverFrameDiagonal]
  simp only [Matrix.fromBlocks_multiply,Matrix.one_mul,Matrix.zero_mul,Matrix.mul_zero,zero_add,add_zero,
    crossoverFrameDiagonal_mul_normal,Matrix.fromBlocks_smul,smul_zero]
  congr 1
  change crossoverBlockCausalOuterLeft _=
    crossoverBlockCausalOuterLeft (fun i ↦ c • crossoverPhysicalCausalBottomFrame (h i) (y i))
  apply congrArg crossoverBlockCausalOuterLeft
  funext i
  rw [Matrix.mul_smul,← Matrix.mul_kronecker_mul,Matrix.one_mul,Matrix.mul_one]
  rfl

private theorem crossoverBalancedNormal_readout_top (h : M) (u : U) :
    (h ⊗ₖ (1:M))*((1:M) ⊗ₖ u.valᴴ)*crossoverPhysicalCausalTopFrame h =
      crossoverPositiveTensor (h*hᴴ) u := by
  simp only [crossoverPhysicalCausalTopFrame,crossoverPositiveTensor,← Matrix.mul_kronecker_mul,
    Matrix.one_mul,Matrix.mul_one]

private theorem crossoverBalancedNormal_readout_bottom (h : M) (u : U) :
    ((h⁻¹)ᴴ ⊗ₖ (1:M))*crossoverPhysicalCausalBottomFrame h u =
      crossoverInverseTensor (h*hᴴ) u := by
  rw [crossoverPhysicalCausalBottomFrame,crossoverInverseTensor,← Matrix.mul_kronecker_mul,
    Matrix.one_mul,Matrix.mul_inv_rev,Matrix.conjTranspose_nonsing_inv]

set_option maxHeartbeats 1400000 in
theorem crossoverPhysicalBalancedNormal_readout (x : X) (y : J→U) (s : ℂ) (hs : s≠0) :
    let h := ginibreFramePhysicalPrefix x
    let g i := h i*(h i)ᴴ
    let c := ginibreRingFrameNormalScale l
    let P₀ := crossoverPhysicalBalancedFrame h y s
    let V := (crossoverPhysicalRawNormals x)ᴴ*(ginibreAugmentedRightUnitary (ginibreRingSiteFlavorUnitary y)).val
    crossoverCalibratedBorderOutput s (V*P₀) =
      c • Matrix.fromBlocks
        (crossoverBlockCausalOuterRight (fun i ↦ crossoverPositiveTensor (g i) (y i))) 0 0
        (crossoverBlockCausalOuterRight (fun i ↦ crossoverInverseTensor (g i) (y i))) := by
  intro h g c P₀ V
  have hc : star c=c := by
    change star (((Real.sqrt ((l+1:ℕ):ℝ))⁻¹:ℝ):ℂ)=_
    exact Complex.conj_ofReal _
  have hAdj (T : J→H) :
      (crossoverBlockCausalOuterLeft (fun i ↦ c • T i))ᴴ=
        crossoverBlockCausalOuterRight (fun i ↦ c • (T i)ᴴ) := by
    ext i j
    change star (c*T j.1 j.2 i)=c*star (T j.1 j.2 i)
    rw [star_mul', hc]
  unfold V
  rw [crossoverPhysicalRawNormals_eq_blocks,Matrix.fromBlocks_conjTranspose,hAdj,hAdj]
  simp only [Matrix.conjTranspose_zero]
  change crossoverCalibratedBorderOutput s
    ((Matrix.fromBlocks (crossoverBlockCausalOuterRight (fun i ↦ c • ((h i)ᴴ ⊗ₖ (1:M))ᴴ)) 0 0
      (crossoverBlockCausalOuterRight (fun i ↦ c • ((h i)⁻¹ ⊗ₖ (1:M))ᴴ)) *
      Matrix.fromBlocks (ginibreRingSiteFlavorUnitary y).valᴴ 0 0 (1:Matrix I I ℂ))*P₀) = _
  rw [ginibreRingSiteFlavorUnitary_eq_crossoverFrameDiagonal]
  have hStar (T : J→H) : (crossoverFrameDiagonal T)ᴴ=crossoverFrameDiagonal (fun i ↦ (T i)ᴴ) := by
    rw [crossoverFrameDiagonal,Matrix.conjTranspose_submatrix,Matrix.blockDiagonal_conjTranspose]
    rfl
  simp only [P₀,crossoverPhysicalBalancedFrame,crossoverCalibratedBorderOutput,hStar,
    Matrix.fromBlocks_multiply,Matrix.mul_one,Matrix.one_mul,Matrix.zero_mul,Matrix.mul_zero,zero_add,add_zero,
    crossoverFrameDiagonal_normal_mul,Matrix.fromBlocks_smul,smul_zero,Matrix.smul_mul,
    Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one,Matrix.conjTranspose_conjTranspose,
    Matrix.mul_smul,crossoverBalancedNormal_readout_top,crossoverBalancedNormal_readout_bottom]
  congr 1
  rw [show crossoverBlockCausalOuterRight
      (fun i ↦ s • c • crossoverInverseTensor (h i*(h i)ᴴ) (y i)) =
      s • (c • crossoverBlockCausalOuterRight
        (fun i ↦ crossoverInverseTensor (h i*(h i)ᴴ) (y i))) from rfl,
    smul_smul,inv_mul_cancel₀ hs,one_smul]

def crossoverPhysicalZeroMode (r : ℂ) : A :=
  Matrix.fromBlocks (r⁻¹ • (1:Matrix I I ℂ)) 0 0 ((3/2:ℂ) • (1:Matrix I I ℂ))

set_option maxHeartbeats 1400000 in
theorem crossoverPhysicalBalancedNormal_zeroMode (x : X) (y : J→U)
    {r s : ℂ} (hr : r≠0) (hs : s≠0) :
    let h := ginibreFramePhysicalPrefix x
    let c := ginibreRingFrameNormalScale l
    let P₀ := crossoverPhysicalBalancedFrame h y s
    let V := (ginibreAugmentedLeftUnitary (ginibreRingSiteFlavorUnitary y)).val*crossoverPhysicalRawNormals x
    crossoverCalibratedBorderInput r s (P₀⁻¹*(crossoverPhysicalZeroMode r*V)) =
      c • crossoverBalancedCutColumns (L:=l+1) (k:=k+1) := by
  intro h c P₀ V
  have hP : IsUnit P₀.det :=
    crossoverPhysicalBalancedFrame_det_isUnit h (fun i ↦ ginibreFramePhysicalPrefix_isUnit_det x i) y hs
  unfold crossoverCalibratedBorderInput
  rw [Matrix.mul_assoc P₀⁻¹]
  suffices (crossoverPhysicalZeroMode r*V)*
      Matrix.fromBlocks (r • (1:H)) 0 0 (((2/3:ℂ)*s) • (1:H)) =
      P₀*(c • crossoverBalancedCutColumns (L:=l+1) (k:=k+1)) by
    rw [this,← Matrix.mul_assoc,Matrix.nonsing_inv_mul _ hP,Matrix.one_mul]
  unfold V
  rw [crossoverPhysicalBalancedNormal_leftGauge]
  simp only [crossoverPhysicalZeroMode,crossoverBalancedCutColumns,P₀,crossoverPhysicalBalancedFrame,
    Matrix.fromBlocks_multiply,Matrix.fromBlocks_smul,smul_zero,Matrix.zero_mul,Matrix.mul_zero,
    zero_add,add_zero,Matrix.mul_one,Matrix.one_mul,Matrix.smul_mul,Matrix.mul_smul,
    crossoverFrameDiagonal_mul_normal]
  have h₁ (V : Matrix I P ℂ) : r • (c • r⁻¹ • V)=c • V := by
    rw [← smul_comm c r,smul_smul r r⁻¹,mul_inv_cancel₀ hr,one_smul]
  have h₂ (V : Matrix I P ℂ) : ((2/3:ℂ)*s) • (c • ((3/2:ℂ) • V))=c • (s • V) := by
    rw [← smul_comm c ((2/3:ℂ)*s),smul_smul ((2/3:ℂ)*s) (3/2:ℂ),show (2/3:ℂ)*s*(3/2)=s by ring]
  rw [h₁,h₂]
  congr 1 <;> first
    | rfl
    | apply congrArg crossoverBlockCausalOuterLeft; funext i; rw [Matrix.mul_one]

end NHBandPoisson
