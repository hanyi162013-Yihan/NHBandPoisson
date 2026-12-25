module

public import NHBandPoisson.GinibreRingSpecialEdgeCompression
public import NHBandPoisson.GinibreRingSpecialJacobi
public import NHBandPoisson.GinibreFrameNormalAverage

/-! The physical site amplitude, relative difference, and normal frame
agree in the site coordinates of the Gaussian integral and in the mode
coordinates of the scalar Jacobi identity. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators Kronecker

namespace NHBandPoisson

variable {l k : ℕ}
local notation "J" => Fin (l+1)
local notation "F" => Fin k
local notation "I" => J × F
local notation "M" => Matrix F F ℂ
local notation "P" => F×F
local notation "A" => (P×Fin l)⊕P
local notation "layout" => Equiv.symm (Equiv.prodAssoc J F F)
local notation "modes" => ginibreCycleModeToRingIndex l P

def ginibreRingFrameNormalScale (l : ℕ) : ℂ := ((Real.sqrt ((l+1:ℕ):ℝ))⁻¹:ℝ)

theorem ginibreRingFrameNormalScale_ne_zero (l : ℕ) : ginibreRingFrameNormalScale l≠0 := by
  exact Complex.ofReal_ne_zero.mpr (inv_ne_zero (Real.sqrt_pos.mpr (by positivity)).ne')

private theorem ginibreRingModeFrameDiagonal_adjoint (H : J → M) :
    ((ginibreRingSpatialFrameDiagonal H)ᴴ ⊗ₖ (1:M)).submatrix (layout ∘ modes) (layout ∘ modes) =
      ginibreCycleFrameAdjoint l (fun j ↦ H j ⊗ₖ (1:M)) := by
  rw [ginibreRingSpatialFrameDiagonal_adjoint]
  ext i j
  let s := modes i
  let t := modes j
  change ((if s.1=t.1 then (H s.1)ᴴ s.2.1 t.2.1 else 0)*(1:M) s.2.2 t.2.2) =
    ((Matrix.blockDiagonal (fun v ↦ H v ⊗ₖ (1:M)))ᴴ) (s.2,s.1) (t.2,t.1)
  rw [Matrix.blockDiagonal_conjTranspose,Matrix.blockDiagonal_apply']
  simp only [Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one,Matrix.kroneckerMap_apply,
    ite_mul,zero_mul]

private theorem ginibreRingModeDifference :
    (ginibreRingSpatialCycleDifference l k ⊗ₖ (1:M)).submatrix (layout ∘ modes) (layout ∘ modes) =
      @ginibreFlavoredCycleDifference P _ l := by
  ext i j
  let s := modes i
  let t := modes j
  change ((1:M) s.2.1 t.2.1*(ginibreForwardShiftComplex (l+1)-1) s.1 t.1)*(1:M) s.2.2 t.2.2=
    (1:Matrix P P ℂ) s.2 t.2*(ginibreForwardShiftComplex (l+1)-1) s.1 t.1
  have h := congrArg (fun B : Matrix P P ℂ ↦ B s.2 t.2) (Matrix.one_kronecker_one (α:=ℂ) (m:=F) (n:=F))
  change (1:M) s.2.1 t.2.1*(1:M) s.2.2 t.2.2=(1:Matrix P P ℂ) s.2 t.2 at h
  rw [← h]
  ring

theorem ginibreRingFlavoredFrameDifference_in_modes (H : J → M) :
    let S := ginibreCycleFrameAdjoint l (fun i ↦ H i ⊗ₖ (1:M))
    (ginibreRingFlavoredFrameDifference H).submatrix modes modes =
      S*ginibreFlavoredCycleDifference l*S⁻¹ := by
  intro S
  let e : A ≃ I×F := Equiv.trans modes layout
  change ((ginibreRingFrameDifference H) ⊗ₖ (1:M)).submatrix e e=_
  let B := (ginibreRingSpatialFrameDiagonal H)ᴴ
  let G := ginibreRingSpatialCycleDifference l k
  have hMul (B₁ B₂ : Matrix I I ℂ) : (B₁*B₂) ⊗ₖ (1:M)=(B₁ ⊗ₖ (1:M))*(B₂ ⊗ₖ (1:M)) := by
    simpa only [Matrix.mul_one] using Matrix.mul_kronecker_mul B₁ B₂ (1:M) (1:M)
  have hInv : (B⁻¹ ⊗ₖ (1:M))=(B ⊗ₖ (1:M))⁻¹ := by rw [Matrix.inv_kronecker,inv_one]
  change ((B*G*B⁻¹) ⊗ₖ (1:M)).submatrix e e=_
  rw [hMul (B*G) B⁻¹,hMul B G,hInv,
    ← Matrix.submatrix_mul_equiv ((B ⊗ₖ (1:M))*(G ⊗ₖ (1:M))) (B ⊗ₖ (1:M))⁻¹ e e e,
    ← Matrix.submatrix_mul_equiv (B ⊗ₖ (1:M)) (G ⊗ₖ (1:M)) e e e,
    ← Matrix.inv_submatrix_equiv]
  have hB : (B ⊗ₖ (1:M)).submatrix e e=S := ginibreRingModeFrameDiagonal_adjoint H
  have hG : (G ⊗ₖ (1:M)).submatrix e e=@ginibreFlavoredCycleDifference P _ l :=
    ginibreRingModeDifference
  rw [hB,hG]

theorem ginibreRingAmplitudeFrame_in_modes (H : J → M) :
    let V := ginibreRingFrameNormalScale l • ginibreRingAmplitudeFrameFromHeights H
    (V ⊗ₖ (1:M)).submatrix (layout ∘ modes) id =
      ginibreCycleFrameAdjoint l (fun i ↦ H i ⊗ₖ (1:M))*ginibreCycleNormalColumns l := by
  intro V
  let s := ginibreCycleModeEquiv l P
  let B := Matrix.blockDiagonal (fun i ↦ H i ⊗ₖ (1:M))
  let v : Matrix (P×J) P ℂ := ginibreConstantSiteFrame l
  change _=Bᴴ.submatrix s s*v.submatrix s id
  rw [Matrix.submatrix_mul_equiv]
  ext i j
  let t := modes i
  change (ginibreRingFrameNormalScale l*(H t.1)ᴴ t.2.1 j.1)*(1:M) t.2.2 j.2 =
    (Bᴴ*v) (t.2,t.1) j
  dsimp only [B]
  rw [Matrix.blockDiagonal_conjTranspose,Matrix.mul_apply,Fintype.sum_prod_type]
  simp only [Matrix.blockDiagonal_apply',Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one,
    Matrix.kroneckerMap_apply,ginibreRingFrameNormalScale,ite_mul,zero_mul,
    Finset.sum_const_zero,Finset.sum_ite_eq,Finset.mem_univ,ite_true,Matrix.one_apply,mul_ite,mul_one,mul_zero]
  rw [Finset.sum_eq_single j]
  · by_cases hj : t.2.2=j.2 <;>
      simp [v,ginibreConstantSiteFrame,Matrix.one_apply,hj,mul_comm]
  · intro q _ hq
    simp [v,ginibreConstantSiteFrame,Matrix.one_apply,hq]
  · simp

end NHBandPoisson
