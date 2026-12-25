module

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Tactic

/-! The scalar-source conditional mean factors through the two adjacent edge differences. -/

@[expose] public noncomputable section

open Matrix

namespace NHBandPoisson

variable {I J K : Type*} [Fintype I] [DecidableEq I]
local notation "M" => Matrix I I ℂ

def ginibreFrameSiteMass (H : J → M) (i : J) : M :=
  H i*(H i)ᴴ

def ginibreFrameSmoothedMass (next : J ≃ J) (H : J → M) (i : J) : M :=
  (1/3:ℂ) • (ginibreFrameSiteMass H (next.symm i)+ginibreFrameSiteMass H i+
    ginibreFrameSiteMass H (next i))

def ginibreFrameSiteAverage (next : J ≃ J) (H : J → M) (w : J → Matrix I K ℂ) (i : J) : Matrix I K ℂ :=
  (H i)ᴴ*(ginibreFrameSmoothedMass next H i)⁻¹ *
    ((1/3:ℂ) • (H (next.symm i)*w (next.symm i)+H i*w i+H (next i)*w (next i)))

def ginibreFrameEdgeDiff (next : J ≃ J) (H : J → M) (w : J → Matrix I K ℂ) (i : J) : Matrix I K ℂ :=
  (H i)ᴴ*(((H (next i))ᴴ)⁻¹*w (next i)-((H i)ᴴ)⁻¹*w i)

def ginibreFrameSiteEdgeOperator (next : J ≃ J) (H : J → M) (e : J → Matrix I K ℂ) (i : J) : Matrix I K ℂ :=
  (H i)ᴴ*(ginibreFrameSmoothedMass next H i)⁻¹ *
    ((1/3:ℂ) • (H (next.symm i)*e (next.symm i)-
      ginibreFrameSiteMass H (next i)*((H i)ᴴ)⁻¹*e i))

theorem ginibreFrameSiteAverage_sub_eq_edge (next : J ≃ J) (H : J → M) (w : J → Matrix I K ℂ)
    (hH : ∀ i, IsUnit (H i).det) (i : J)
    (hS : IsUnit (ginibreFrameSmoothedMass next H i).det) :
    w i-ginibreFrameSiteAverage next H w i =
      ginibreFrameSiteEdgeOperator next H (ginibreFrameEdgeDiff next H w) i := by
  let S := ginibreFrameSmoothedMass next H i
  let F := ginibreFrameSiteMass H
  let e := ginibreFrameEdgeDiff next H w
  let t (j : J) := ((H j)ᴴ)⁻¹*w j
  let p := next.symm i
  let n := next i
  have hDet (j : J) : IsUnit ((H j)ᴴ).det := by
    rw [Matrix.det_conjTranspose]
    exact (hH j).star
  have hRecover (j : J) : (H j)ᴴ*t j=w j := by
    dsimp only [t]
    rw [← Matrix.mul_assoc,Matrix.mul_nonsing_inv _ (hDet j),Matrix.one_mul]
  have hP : H p*e p=F p*(t i-t p) := by
    change H p*((H p)ᴴ*(t (next p)-t p))=H p*(H p)ᴴ*(t i-t p)
    rw [show next p=i from Equiv.apply_symm_apply _ _,Matrix.mul_assoc]
  have hN : F n*((H i)ᴴ)⁻¹*e i=F n*(t n-t i) := by
    change F n*((H i)ᴴ)⁻¹*((H i)ᴴ*(t n-t i))=_
    rw [Matrix.mul_assoc,← Matrix.mul_assoc (((H i)ᴴ)⁻¹),Matrix.nonsing_inv_mul _ (hDet i),
      Matrix.one_mul]
  have hMass (j : J) : H j*w j=F j*t j := by rw [← hRecover j]; exact (Matrix.mul_assoc _ _ _).symm
  let U := (1/3:ℂ) • (H p*w p+H i*w i+H n*w n)
  have hBalance : (1/3:ℂ) • (H p*e p-F n*((H i)ᴴ)⁻¹*e i) = S*t i-U := by
    rw [hP,hN]
    dsimp only [S,U,ginibreFrameSmoothedMass]
    rw [Matrix.smul_mul,← smul_sub,hMass,hMass,hMass]
    change (1/3:ℂ) • (F p*(t i-t p)-F n*(t n-t i)) =
      (1/3:ℂ) • ((F p+F i+F n)*t i-(F p*t p+F i*t i+F n*t n))
    congr 1
    simp only [Matrix.mul_sub,Matrix.add_mul,Matrix.sub_mul,Matrix.mul_assoc]
    abel
  change w i-(H i)ᴴ*S⁻¹*U = (H i)ᴴ*S⁻¹ *
    ((1/3:ℂ) • (H p*e p-F n*((H i)ᴴ)⁻¹*e i))
  rw [hBalance,Matrix.mul_sub,← Matrix.mul_assoc,Matrix.mul_assoc (H i)ᴴ S⁻¹ S,
    Matrix.nonsing_inv_mul _ hS,Matrix.mul_one,hRecover]

end NHBandPoisson
