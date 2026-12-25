module

public import NHBandPoisson.CrossoverArcSpatialMeanBlocks
public import NHBandPoisson.GinibrePolarDeterminantPolynomial

/-! The rank-one spatial special factor is an ambient compression with
independent output and input complements. -/

@[expose] public noncomputable section

open Matrix

namespace NHBandPoisson

private theorem arcDet_fromBlocks_rotate {I : Type*} [Fintype I] [DecidableEq I]
    (A B C D : Matrix I I ℂ) :
    (Matrix.fromBlocks A (-B) C D).det=(Matrix.fromBlocks B A (-D) C).det := by
  let P : Matrix (I⊕I) (I⊕I) ℂ := Matrix.fromBlocks 1 1 0 1
  let Q : Matrix (I⊕I) (I⊕I) ℂ := Matrix.fromBlocks 1 0 (-1) 1
  have hP : P.det=1 := by simp [P]
  have hQ : Q.det=1 := by simp [Q]
  have h : P*Q*P=Matrix.fromBlocks 0 (1:Matrix I I ℂ) (-1) 0 := by
    simp [P,Q,Matrix.fromBlocks_multiply]
  have h' : Matrix.fromBlocks A (-B) C D*(P*Q*P)=Matrix.fromBlocks B A (-D) C := by
    rw [h,Matrix.fromBlocks_multiply]
    simp
  rw [← h',Matrix.det_mul,Matrix.det_mul,Matrix.det_mul,hP,hQ,one_mul,mul_one,mul_one]

variable {I : Type*} [Fintype I] {l m : ℕ}
local notation "J" => Fin (l+1)
local notation "K" => Fin 1
local notation "P" => Fin m

set_option maxHeartbeats 2100000 in
theorem det_ginibreFormalSpatialRankOneSpecial_eq_ambientCompression
    (E Λ : J→Matrix I I ℂ) (Q : Matrix I K ℂ) (L H : Matrix I P ℂ)
    (a : J→Matrix K K ℂ) (Z : Matrix I I ℂ) (x y : J→Matrix K K ℂ) :
    let B := ∑ i : J,x i 0 0 • E i
    let C := ∑ i : J,y i 0 0 • flagRowResidualCovariance (Λ i) Q
    let S := Z-∑ i : J,E i*(Q*a i)*((flagConstraintCovariance (Λ i) Q)⁻¹*Qᴴ*Λ i)
    let T := Lᴴ*S*H
    (ginibreFormalSpecialMatrix (RingHom.id ℂ) (ginibreSpatialProjectedFlagMean E Λ Q L H a Z)
      (fun _ ↦ 0) (fun i ↦ Lᴴ*E i*L) (fun i ↦ flagComplementCovariance (Λ i) Q H) x y).det=
      (Matrix.fromBlocks (Lᴴ*B*L) T (-Tᴴ) (Hᴴ*C*H)).det := by
  intro B C S T
  let D := ginibreSpatialProjectedFlagMean E Λ Q L H a Z
  have hT : T=-D := by
    unfold T S D ginibreSpatialProjectedFlagMean
    simp only [Matrix.mul_sub,Matrix.sub_mul,neg_sub]
  rw [← arcDet_fromBlocks_rotate]
  let e : P×K≃P := Equiv.prodUnique P K
  let f := e.symm.sumCongr e.symm
  rw [← Matrix.det_submatrix_equiv_self f _]
  congr 1
  have hB (i j : P) : (Lᴴ*B*L) i j=∑ b : J,(Lᴴ*E b*L) i j*x b 0 0 := by
    simp only [B,Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_smul,Matrix.smul_mul,Matrix.sum_apply,
      Matrix.smul_apply,smul_eq_mul]
    exact Finset.sum_congr rfl (fun _ _ ↦ mul_comm _ _)
  have hC (i j : P) : (Hᴴ*C*H) i j=∑ b : J,flagComplementCovariance (Λ b) Q H i j*y b 0 0 := by
    simp only [C,Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_smul,Matrix.smul_mul,Matrix.sum_apply,
      Matrix.smul_apply,smul_eq_mul,flagComplementCovariance]
    exact Finset.sum_congr rfl (fun _ _ ↦ mul_comm _ _)
  have he (i : P) : e.symm i=(i,0) := rfl
  change (ginibreFormalSpecialMatrix (RingHom.id ℂ) D (fun _ ↦ 0)
    (fun i ↦ Lᴴ*E i*L) (fun i ↦ flagComplementCovariance (Λ i) Q H) x y).submatrix f f=_
  ext (i|i) (j|j) <;>
    simp only [f,Equiv.sumCongr_apply,Sum.map_inl,Sum.map_inr,he,Matrix.submatrix_apply,
      ginibreFormalSpecialMatrix,Matrix.map_apply,Matrix.of_apply,Matrix.fromBlocks_apply₁₁,
      Matrix.fromBlocks_apply₁₂,Matrix.fromBlocks_apply₂₁,Matrix.fromBlocks_apply₂₂,
      RingHom.id_apply,Matrix.blockDiagonal_apply_eq,zero_smul,zero_sub,hT,hB,hC,Matrix.neg_apply]

end NHBandPoisson
