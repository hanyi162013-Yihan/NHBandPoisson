module

public import NHBandPoisson.GinibreSpecialEdgeVariance

/-! The local weighted site and edge coefficients in relative frame coordinates. -/

@[expose] public noncomputable section

open Matrix

namespace NHBandPoisson

variable {J : Type*} [Fintype J] [DecidableEq J]
local notation "M" => Matrix J J ℂ

def ginibreRelativeTripleWeight (P C N : M) : M :=
  ginibreTripleWeight ((C⁻¹*P)*(C⁻¹*P)ᴴ) 1 ((C⁻¹*N)*(C⁻¹*N)ᴴ)

theorem ginibreTripleWeight_relative (P C N : M) (hC : IsUnit C.det) :
    ginibreTripleWeight (P*Pᴴ) (C*Cᴴ) (N*Nᴴ)=
      C*ginibreRelativeTripleWeight P C N*Cᴴ := by
  have h (X : M) : C*(C⁻¹*X)=X := by
    rw [← Matrix.mul_assoc,Matrix.mul_nonsing_inv _ hC,Matrix.one_mul]
  have hG (X : M) : C*((C⁻¹*X)*(C⁻¹*X)ᴴ)*Cᴴ=X*Xᴴ := by
    calc
      _ = (C*(C⁻¹*X))*(C*(C⁻¹*X))ᴴ := by
        simp only [Matrix.conjTranspose_mul,Matrix.mul_assoc]
      _ = _ := by rw [h]
  simp only [ginibreTripleWeight,ginibreRelativeTripleWeight,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_add,Matrix.add_mul,
    hG,Matrix.mul_one]

theorem ginibreTripleWeight_inv_relative (P C N : M) (hC : IsUnit C.det) :
    Cᴴ*(ginibreTripleWeight (P*Pᴴ) (C*Cᴴ) (N*Nᴴ))⁻¹ =
      (ginibreRelativeTripleWeight P C N)⁻¹*C⁻¹ := by
  have h : Cᴴ*C⁻¹ᴴ=1 := by
    rw [← Matrix.conjTranspose_mul,Matrix.nonsing_inv_mul _ hC,Matrix.conjTranspose_one]
  rw [ginibreTripleWeight_relative P C N hC,Matrix.mul_inv_rev,Matrix.mul_inv_rev,
    ← Matrix.conjTranspose_nonsing_inv,← Matrix.mul_assoc,h,Matrix.one_mul]

theorem ginibreTripleRelativeTheta_prev (P C N : M) (hC : IsUnit C.det) :
    Cᴴ*(ginibreTripleWeight (P*Pᴴ) (C*Cᴴ) (N*Nᴴ))⁻¹*P =
      (ginibreRelativeTripleWeight P C N)⁻¹*(C⁻¹*P) := by
  rw [ginibreTripleWeight_inv_relative P C N hC,Matrix.mul_assoc]

theorem ginibreTripleRelativeTheta_next (P C N : M) (hC : IsUnit C.det) :
    Cᴴ*(ginibreTripleWeight (P*Pᴴ) (C*Cᴴ) (N*Nᴴ))⁻¹*(N*Nᴴ)*C⁻¹ᴴ =
      (ginibreRelativeTripleWeight P C N)⁻¹*((C⁻¹*N)*(C⁻¹*N)ᴴ) := by
  rw [ginibreTripleWeight_inv_relative P C N hC,Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]

end NHBandPoisson
