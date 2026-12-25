module

public import NHBandPoisson.GinibreLocalSpecialLinear
public import NHBandPoisson.ComplexUnitaryMatrix

/-! Right-unitary changes of the three frames act by conjugation on
the two local positive edge coordinates. -/

@[expose] public noncomputable section

open Matrix

namespace NHBandPoisson

variable {F : Type*} [Fintype F] [DecidableEq F]
local notation "M" => Matrix F F ℂ
local notation "U" => ComplexUnitary F

set_option maxHeartbeats 9500000 in
theorem ginibreLocalSpecialEdgeCovariance_right_unitary (g h : M) (u v w : U) :
    let K := ginibreLocalSpecialEdgeCovariance g h
    ginibreLocalSpecialEdgeCovariance (u.valᴴ*g*v.val) (u.valᴴ*h*w.val)=
      Matrix.fromBlocks (v.valᴴ*K.toBlocks₁₁*v.val) (v.valᴴ*K.toBlocks₁₂*u.val)
        (u.valᴴ*K.toBlocks₂₁*v.val) (u.valᴴ*K.toBlocks₂₂*u.val) := by
  intro K
  let A := u.val
  let B := v.val
  let C := w.val
  let g' := Aᴴ*g*B
  let h' := Aᴴ*h*C
  let G := h*hᴴ
  let S := (ginibreLocalSpecialWeight g h)⁻¹
  have hAA : A*Aᴴ=1 := complexUnitary_mul_conjTranspose u
  have hAA' : Aᴴ*A=1 := complexUnitary_conjTranspose_mul u
  have hBB : Bᴴ*B=1 := complexUnitary_conjTranspose_mul v
  have hGram (f : M) (b : U) : (Aᴴ*f*b.val)*(Aᴴ*f*b.val)ᴴ=Aᴴ*(f*fᴴ)*A := by
    simp only [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose]
    calc
      _ = Aᴴ*f*(b.val*b.valᴴ)*fᴴ*A := by noncomm_ring
      _ = _ := by rw [complexUnitary_mul_conjTranspose b,Matrix.mul_one]; noncomm_ring
  have hW : ginibreLocalSpecialWeight g' h'=Aᴴ*ginibreLocalSpecialWeight g h*A := by
    unfold ginibreLocalSpecialWeight ginibreTripleWeight
    rw [show g'*g'ᴴ=Aᴴ*(g*gᴴ)*A from hGram g v,show h'*h'ᴴ=Aᴴ*(h*hᴴ)*A from hGram h w]
    simp only [Matrix.mul_smul,Matrix.smul_mul]
    congr 1
    simp only [Matrix.mul_add,Matrix.add_mul,Matrix.mul_one]
    rw [hAA']
  have hAi : A⁻¹=Aᴴ := Matrix.inv_eq_right_inv hAA
  have hAc : (Aᴴ)⁻¹=A := Matrix.inv_eq_right_inv hAA'
  have hS : (ginibreLocalSpecialWeight g' h')⁻¹=Aᴴ*S*A := by
    rw [hW,Matrix.mul_inv_rev,Matrix.mul_inv_rev,hAi,hAc]
    unfold S
    rw [Matrix.mul_assoc]
  have hG : h'*h'ᴴ=Aᴴ*G*A := hGram h w
  have hGstar : (h'*h'ᴴ)ᴴ=Aᴴ*Gᴴ*A := by rw [hG,Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose,Matrix.mul_assoc]
  have hg : g'ᴴ=Bᴴ*gᴴ*A := by unfold g'; simp only [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,Matrix.mul_assoc]
  have hTriple (p q f j : M) : (pᴴ*f*A)*(Aᴴ*S*A)*(Aᴴ*j*q)=pᴴ*(f*S*j)*q := by
    calc
      _ = pᴴ*f*(A*Aᴴ)*S*(A*Aᴴ)*j*q := by noncomm_ring
      _ = _ := by rw [hAA]; simp only [Matrix.mul_one]; noncomm_ring
  have h₁ := hTriple B B gᴴ g
  have h₂ := hTriple B A gᴴ G
  have h₃ := hTriple A B Gᴴ g
  have h₄ := hTriple A A Gᴴ G
  have hK := ginibreLocalSpecialEdgeCovariance_eq_blocks g h
  change K=Matrix.fromBlocks ((1/3:ℂ) • (1:M)-(1/9:ℂ) • (gᴴ*S*g)) ((1/9:ℂ) • (gᴴ*S*G))
    ((1/9:ℂ) • (Gᴴ*S*g)) ((1/3:ℂ) • G-(1/9:ℂ) • (Gᴴ*S*G)) at hK
  change ginibreLocalSpecialEdgeCovariance g' h'=_
  rw [ginibreLocalSpecialEdgeCovariance_eq_blocks g' h',hS,hGstar,hG,hg]
  change Matrix.fromBlocks
    ((1/3:ℂ) • (1:M)-(1/9:ℂ) • (Bᴴ*gᴴ*A*(Aᴴ*S*A)*(Aᴴ*g*B)))
    ((1/9:ℂ) • (Bᴴ*gᴴ*A*(Aᴴ*S*A)*(Aᴴ*G*A)))
    ((1/9:ℂ) • (Aᴴ*Gᴴ*A*(Aᴴ*S*A)*(Aᴴ*g*B)))
    ((1/3:ℂ) • (Aᴴ*G*A)-(1/9:ℂ) • (Aᴴ*Gᴴ*A*(Aᴴ*S*A)*(Aᴴ*G*A)))=_
  rw [h₁,h₂,h₃,h₄,hK]
  simp only [Matrix.toBlocks_fromBlocks₁₁,Matrix.toBlocks_fromBlocks₁₂,Matrix.toBlocks_fromBlocks₂₁,
    Matrix.toBlocks_fromBlocks₂₂,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul,
    Matrix.mul_one,complexUnitary_conjTranspose_mul v,A,B]

end NHBandPoisson
