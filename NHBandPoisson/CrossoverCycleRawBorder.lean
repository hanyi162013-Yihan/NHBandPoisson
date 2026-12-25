module

public import NHBandPoisson.CrossoverPairedBorderExact
public import NHBandPoisson.GinibreCycleNormalFrames

/-! The finite compression Jacobian cancels the Gram determinant
of the normalized edge columns exactly, even for singular perturbations. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators

namespace NHBandPoisson

variable {I N : Type*} [Fintype I] [Fintype N] [DecidableEq I] [DecidableEq N]

theorem det_ginibreBorder_normalizer_mul_gram
    (A : Matrix I I ℂ) (C : Matrix I N ℂ) (R : Matrix N N ℂ)
    (hR : (C*R)ᴴ*(C*R)=1) :
    (Matrix.fromBlocks (0:Matrix N N ℂ) (C*R)ᴴ (C*R) A).det*(Cᴴ*C).det=
      (Matrix.fromBlocks (0:Matrix N N ℂ) Cᴴ C A).det := by
  let K := Matrix.fromBlocks (0:Matrix N N ℂ) Cᴴ C A
  let T : Matrix (N⊕I) (N⊕I) ℂ := Matrix.fromBlocks R 0 0 1
  have hB : Matrix.fromBlocks (0:Matrix N N ℂ) (C*R)ᴴ (C*R) A=Tᴴ*K*T := by
    simp only [T,K,Matrix.fromBlocks_conjTranspose,Matrix.fromBlocks_multiply,Matrix.conjTranspose_zero,
      Matrix.conjTranspose_one,Matrix.mul_zero,Matrix.zero_mul,zero_add,add_zero,Matrix.one_mul,
      Matrix.mul_one,Matrix.conjTranspose_mul]
  have hG : (Rᴴ*(Cᴴ*C)*R).det=1 := by
    rw [show Rᴴ*(Cᴴ*C)*R=(C*R)ᴴ*(C*R) by simp only [Matrix.conjTranspose_mul,Matrix.mul_assoc],
      hR,Matrix.det_one]
  simp only [Matrix.det_mul] at hG
  rw [hB,Matrix.det_mul,Matrix.det_mul,show T.det=R.det by
    simp [T,Matrix.det_fromBlocks_zero₂₁],show Tᴴ.det=Rᴴ.det by
    simp [T,Matrix.det_conjTranspose,Matrix.det_fromBlocks_zero₂₁]]
  calc
    _ = K.det*(Rᴴ.det*(Cᴴ*C).det*R.det) := by ring
    _ = _ := by rw [hG,mul_one]

variable {P : Type*} [Fintype P] [DecidableEq P]
local notation "A[" l "]" => ((P×Fin l)⊕P)

set_option maxHeartbeats 3400000 in
theorem det_ginibreCyclePairedBorder_raw
    (l : ℕ) (H : Fin (l+1)→Matrix P P ℂ) (hH : ∀ i, IsUnit (H i).det)
    (A : Matrix (A[l]⊕A[l]) (A[l]⊕A[l]) ℂ)
    (Q Y : Matrix A[l] (P×Fin l) ℂ) (R : Matrix P P ℂ) :
    let S := ginibreCycleFrameAdjoint l H
    let v : Matrix A[l] P ℂ := ginibreCycleNormalColumns l
    let D := S*ginibreFlavoredCycleDifference l*S⁻¹
    let V := S*v
    let U := S⁻¹ᴴ*v
    Matrix.fromCols Q V∈Matrix.unitaryGroup A[l] ℂ →
    Matrix.fromCols Y (U*R)∈Matrix.unitaryGroup A[l] ℂ →
    let B := Matrix.fromBlocks Q 0 0 Y
    let C := Matrix.fromBlocks V 0 0 U
    (‖(Yᴴ*D*Q).det‖^2:ℂ)*(Bᴴ*A*B).det =
      ((l+1:ℕ):ℂ)^(2*Fintype.card P)*
        (Matrix.fromBlocks (0:Matrix (P⊕P) (P⊕P) ℂ) Cᴴ C A).det := by
  intro S v D V U hQ hY B C
  let R₀ := Matrix.fromBlocks (1:Matrix P P ℂ) 0 0 R
  have hY₀ : (U*R)ᴴ*(U*R)=1 := by
    have h := Unitary.star_mul_self_of_mem hY
    change (Matrix.fromCols Y (U*R))ᴴ*Matrix.fromCols Y (U*R)=1 at h
    rw [Matrix.conjTranspose_fromCols_eq_fromRows_conjTranspose,Matrix.fromRows_mul_fromCols] at h
    simpa only [← Matrix.fromBlocks_one,Matrix.toBlocks_fromBlocks₂₂] using
      congrArg Matrix.toBlocks₂₂ h
  have hQ₀ : Vᴴ*V=1 := by
    have h := Unitary.star_mul_self_of_mem hQ
    change (Matrix.fromCols Q V)ᴴ*Matrix.fromCols Q V=1 at h
    rw [Matrix.conjTranspose_fromCols_eq_fromRows_conjTranspose,Matrix.fromRows_mul_fromCols] at h
    simpa only [← Matrix.fromBlocks_one,Matrix.toBlocks_fromBlocks₂₂] using
      congrArg Matrix.toBlocks₂₂ h
  have hCR : C*R₀=Matrix.fromBlocks V 0 0 (U*R) := by
    simp only [C,R₀,Matrix.fromBlocks_multiply,Matrix.mul_zero,Matrix.zero_mul,zero_add,
      add_zero,Matrix.mul_one]
  have hCR₀ : (C*R₀)ᴴ*(C*R₀)=1 := by
    rw [hCR]
    simp only [Matrix.fromBlocks_conjTranspose,Matrix.conjTranspose_zero,Matrix.fromBlocks_multiply,
      Matrix.zero_mul,Matrix.mul_zero,zero_add,add_zero,hQ₀,hY₀,Matrix.fromBlocks_one]
  have hGram : (Cᴴ*C).det=((((l+1:ℕ):ℝ)⁻¹:ℝ) • ∑ i, (H i*(H i)ᴴ)⁻¹).det := by
    have h := ginibreCycleNormalGram_eq l H hH
    change vᴴ*S⁻¹*S⁻¹ᴴ*v=(((l+1:ℕ):ℝ)⁻¹:ℝ) • ∑ i,(H i*(H i)ᴴ)⁻¹ at h
    have hU : Uᴴ*U=vᴴ*S⁻¹*S⁻¹ᴴ*v := by
      simp only [U,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,Matrix.mul_assoc]
    simp only [C,Matrix.fromBlocks_conjTranspose,Matrix.conjTranspose_zero,Matrix.fromBlocks_multiply,
      Matrix.zero_mul,Matrix.mul_zero,zero_add,add_zero,hQ₀,Matrix.det_fromBlocks_zero₂₁,
      Matrix.det_one,one_mul,hU,h]
  have hNorm := det_ginibreBorder_normalizer_mul_gram A C R₀ hCR₀
  rw [hCR,det_ginibrePairedBorder_eq_compression A Q Y V (U*R) hQ hY] at hNorm
  have hJac := ginibreCycleEdgeCompressionJacobian l H hH Q Y R hQ hY
  change (‖(Yᴴ*D*Q).det‖^2:ℂ)=
    ((l+1:ℕ):ℂ)^(2*Fintype.card P)*
      ((((l+1:ℕ):ℝ)⁻¹:ℝ) • ∑ i,(H i*(H i)ᴴ)⁻¹).det at hJac
  rw [hJac,← hGram,mul_assoc,mul_comm (Cᴴ*C).det]
  exact congrArg (((l+1:ℕ):ℂ)^(2*Fintype.card P) * ·) hNorm

end NHBandPoisson
