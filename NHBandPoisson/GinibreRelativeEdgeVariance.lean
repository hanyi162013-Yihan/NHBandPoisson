module

public import NHBandPoisson.GinibreRelativeEdgeWeights

/-! The edge covariance in the relative frame variables of Lemma 11.30. -/

@[expose] public noncomputable section

open Matrix

namespace NHBandPoisson

variable {J K : Type*} [Fintype J] [DecidableEq J]
local notation "M" => Matrix J J ℂ

def ginibreRelativeEdgeVariance (P C N : M) (s t : Matrix J K ℂ) : Matrix K K ℂ :=
  let G := (C⁻¹*N)*(C⁻¹*N)ᴴ
  let Z := -((C⁻¹*P)*s)+G*t
  (1/3:ℂ) • (sᴴ*s+tᴴ*G*t)-(1/9:ℂ) • (Zᴴ*(ginibreRelativeTripleWeight P C N)⁻¹*Z)

theorem ginibreTripleEdgeVariance_eq_relative
    (P C N : M) (s t : Matrix J K ℂ) (hP : IsUnit P.det) (hC : IsUnit C.det) :
    ginibreTripleEdgeVariance (P*Pᴴ) (C*Cᴴ) (N*Nᴴ) (P⁻¹ᴴ*s) (C⁻¹ᴴ*t) =
      ginibreRelativeEdgeVariance P C N s t := by
  let S := ginibreTripleWeight (P*Pᴴ) (C*Cᴴ) (N*Nᴴ)
  let F := ginibreRelativeTripleWeight P C N
  let G := (C⁻¹*N)*(C⁻¹*N)ᴴ
  let Z := -((C⁻¹*P)*s)+G*t
  have hPInv : Pᴴ*P⁻¹ᴴ=1 := by
    rw [← Matrix.conjTranspose_mul,Matrix.nonsing_inv_mul _ hP,Matrix.conjTranspose_one]
  have hP' : (P*Pᴴ)*(P⁻¹ᴴ*s)=P*s := by
    rw [Matrix.mul_assoc,← Matrix.mul_assoc Pᴴ P⁻¹ᴴ s,hPInv,Matrix.one_mul]
  have hQprev : (P⁻¹ᴴ*s)ᴴ*(P*Pᴴ)*(P⁻¹ᴴ*s)=sᴴ*s := by
    rw [Matrix.mul_assoc,hP',Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,
      Matrix.mul_assoc sᴴ,← Matrix.mul_assoc P⁻¹ P s,
      Matrix.nonsing_inv_mul _ hP,Matrix.one_mul]
  have hN' : (N*Nᴴ)*(C⁻¹ᴴ*t)=C*(G*t) := by
    calc
      _ = (C*(C⁻¹*N))*Nᴴ*(C⁻¹ᴴ*t) := by
        rw [← Matrix.mul_assoc C C⁻¹ N,Matrix.mul_nonsing_inv _ hC,Matrix.one_mul]
      _ = _ := by simp only [G,Matrix.conjTranspose_mul,Matrix.mul_assoc]
  have hQnext : (C⁻¹ᴴ*t)ᴴ*(N*Nᴴ)*(C⁻¹ᴴ*t)=tᴴ*G*t := by
    rw [Matrix.mul_assoc,hN',Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,
      Matrix.mul_assoc tᴴ,← Matrix.mul_assoc C⁻¹ C (G*t),
      Matrix.nonsing_inv_mul _ hC,Matrix.one_mul,← Matrix.mul_assoc]
  have hZ : -((P*Pᴴ)*(P⁻¹ᴴ*s))+(N*Nᴴ)*(C⁻¹ᴴ*t)=C*Z := by
    rw [hP',hN']
    unfold Z
    rw [Matrix.mul_add,Matrix.mul_neg,← Matrix.mul_assoc C (C⁻¹*P) s,
      ← Matrix.mul_assoc C C⁻¹ P,Matrix.mul_nonsing_inv _ hC,Matrix.one_mul]
  have hQuad : (C*Z)ᴴ*S⁻¹*(C*Z)=Zᴴ*F⁻¹*Z := by
    rw [Matrix.conjTranspose_mul,Matrix.mul_assoc Zᴴ Cᴴ S⁻¹]
    rw [show Cᴴ*S⁻¹=F⁻¹*C⁻¹ from ginibreTripleWeight_inv_relative P C N hC]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc C⁻¹ C Z,Matrix.nonsing_inv_mul _ hC,Matrix.one_mul]
  change (1/3:ℂ) • ((P⁻¹ᴴ*s)ᴴ*(P*Pᴴ)*(P⁻¹ᴴ*s)+(C⁻¹ᴴ*t)ᴴ*(N*Nᴴ)*(C⁻¹ᴴ*t))-
    (1/9:ℂ) • (_ᴴ*S⁻¹*_) = (1/3:ℂ) • (sᴴ*s+tᴴ*G*t)-(1/9:ℂ) • (Zᴴ*F⁻¹*Z)
  rw [hQprev,hQnext,hZ,hQuad]

end NHBandPoisson
