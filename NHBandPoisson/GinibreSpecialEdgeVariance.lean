module

public import NHBandPoisson.GinibreSpecialSiteEdge
public import Mathlib.LinearAlgebra.Matrix.Hermitian

/-! The three-site regression covariance depends on the two adjacent differences. -/

@[expose] public noncomputable section

open Matrix

namespace NHBandPoisson

variable {I K : Type*} [Fintype I] [DecidableEq I]
local notation "M" => Matrix I I ℂ

def ginibreTripleWeight (F G H : M) : M := (1/3:ℂ) • (F+G+H)

def ginibreTripleWeightedMean (F G H : M) (X Y Z : Matrix I K ℂ) : Matrix I K ℂ :=
  (1/3:ℂ) • (F*X+G*Y+H*Z)

def ginibreTripleWeightedSquare (F G H : M) (X Y Z : Matrix I K ℂ) : Matrix K K ℂ :=
  (1/3:ℂ) • (Xᴴ*F*X+Yᴴ*G*Y+Zᴴ*H*Z)

def ginibreTripleWeightedVariance (F G H : M) (X Y Z : Matrix I K ℂ) : Matrix K K ℂ :=
  let S := ginibreTripleWeight F G H
  let U := ginibreTripleWeightedMean F G H X Y Z
  ginibreTripleWeightedSquare F G H X Y Z-Uᴴ*S⁻¹*U

private theorem ginibreOneThird_star : star (1/3:ℂ)=(1/3:ℂ) := by
  simp [Complex.star_def, map_div₀]

theorem isHermitian_ginibreTripleWeight (F G H : M)
    (hF : F.IsHermitian) (hG : G.IsHermitian) (hH : H.IsHermitian) :
    (ginibreTripleWeight F G H).IsHermitian := by
  change ((1/3:ℂ) • (F+G+H))ᴴ=(1/3:ℂ) • (F+G+H)
  rw [Matrix.conjTranspose_smul,ginibreOneThird_star,Matrix.conjTranspose_add,
    Matrix.conjTranspose_add,hF.eq,hG.eq,hH.eq]

theorem ginibreTripleWeightedMean_sub (F G H : M) (X Y Z T : Matrix I K ℂ) :
    ginibreTripleWeightedMean F G H (X-T) (Y-T) (Z-T) =
      ginibreTripleWeightedMean F G H X Y Z-ginibreTripleWeight F G H*T := by
  unfold ginibreTripleWeightedMean ginibreTripleWeight
  rw [Matrix.smul_mul,← smul_sub]
  congr 1
  simp only [Matrix.mul_sub,Matrix.add_mul,Matrix.sub_mul,Matrix.mul_add]
  abel

theorem ginibreTripleWeightedSquare_sub (F G H : M) (X Y Z T : Matrix I K ℂ)
    (hF : F.IsHermitian) (hG : G.IsHermitian) (hH : H.IsHermitian) :
    let U := ginibreTripleWeightedMean F G H X Y Z
    let S := ginibreTripleWeight F G H
    ginibreTripleWeightedSquare F G H (X-T) (Y-T) (Z-T) =
      ginibreTripleWeightedSquare F G H X Y Z-Uᴴ*T-Tᴴ*U+Tᴴ*S*T := by
  dsimp only [ginibreTripleWeightedMean,ginibreTripleWeight,ginibreTripleWeightedSquare]
  simp only [Matrix.conjTranspose_smul,ginibreOneThird_star,Matrix.conjTranspose_add,
    Matrix.conjTranspose_mul,Matrix.conjTranspose_sub,hF.eq,hG.eq,hH.eq,
    Matrix.smul_mul,Matrix.mul_smul,← smul_sub,← smul_add]
  congr 1
  simp only [Matrix.mul_sub,Matrix.sub_mul,Matrix.add_mul,Matrix.mul_add,Matrix.mul_assoc]
  abel

private theorem ginibreSchurRegression_sub (S : M) (U T : Matrix I K ℂ) (hS : S.IsHermitian)
    (hU : IsUnit S.det) :
    (U-S*T)ᴴ*S⁻¹*(U-S*T) =
      Uᴴ*S⁻¹*U-Uᴴ*T-Tᴴ*U+Tᴴ*S*T := by
  rw [Matrix.conjTranspose_sub,Matrix.conjTranspose_mul,hS.eq]
  have hL : Uᴴ*S⁻¹*(S*T)=Uᴴ*T := by
    rw [Matrix.mul_assoc,← Matrix.mul_assoc S⁻¹,Matrix.nonsing_inv_mul _ hU,Matrix.one_mul]
  have hR : Tᴴ*S*S⁻¹*U=Tᴴ*U := by
    rw [Matrix.mul_assoc Tᴴ S S⁻¹,Matrix.mul_nonsing_inv _ hU,Matrix.mul_one]
  have hB : Tᴴ*S*S⁻¹*(S*T)=Tᴴ*S*T := by
    rw [Matrix.mul_assoc Tᴴ S S⁻¹,Matrix.mul_nonsing_inv _ hU,Matrix.mul_one,Matrix.mul_assoc]
  simp only [Matrix.sub_mul,Matrix.mul_sub,hL,hR,hB]
  abel

theorem ginibreTripleWeightedVariance_sub (F G H : M) (X Y Z T : Matrix I K ℂ)
    (hF : F.IsHermitian) (hG : G.IsHermitian) (hH : H.IsHermitian)
    (hS : IsUnit (ginibreTripleWeight F G H).det) :
    ginibreTripleWeightedVariance F G H (X-T) (Y-T) (Z-T) =
      ginibreTripleWeightedVariance F G H X Y Z := by
  simp only [ginibreTripleWeightedVariance,ginibreTripleWeightedMean_sub,
    ginibreTripleWeightedSquare_sub F G H X Y Z T hF hG hH,
    ginibreSchurRegression_sub _ _ _ (isHermitian_ginibreTripleWeight F G H hF hG hH) hS]
  abel

def ginibreTripleEdgeVariance (F G H : M) (s t : Matrix I K ℂ) : Matrix K K ℂ :=
  let S := ginibreTripleWeight F G H
  let U := -(F*s)+H*t
  (1/3:ℂ) • (sᴴ*F*s+tᴴ*H*t)-(1/9:ℂ) • (Uᴴ*S⁻¹*U)

theorem ginibreTripleWeightedVariance_eq_edges (F G H : M) (X Y Z : Matrix I K ℂ)
    (hF : F.IsHermitian) (hG : G.IsHermitian) (hH : H.IsHermitian)
    (hS : IsUnit (ginibreTripleWeight F G H).det) :
    ginibreTripleWeightedVariance F G H X Y Z =
      ginibreTripleEdgeVariance F G H (Y-X) (Z-Y) := by
  rw [← ginibreTripleWeightedVariance_sub F G H X Y Z Y hF hG hH hS,sub_self,
    show X-Y= -(Y-X) by abel]
  let s := Y-X
  let t := Z-Y
  let W := -(F*s)+H*t
  let S := ginibreTripleWeight F G H
  have hMean : ginibreTripleWeightedMean F G H (-s) 0 t=(1/3:ℂ) • W := by
    simp only [ginibreTripleWeightedMean,Matrix.mul_neg,Matrix.mul_zero,add_zero,W]
  have hSquare : ginibreTripleWeightedSquare F G H (-s) 0 t=(1/3:ℂ) • (sᴴ*F*s+tᴴ*H*t) := by
    simp only [ginibreTripleWeightedSquare,Matrix.conjTranspose_neg,Matrix.neg_mul,Matrix.mul_neg,
      neg_neg,Matrix.conjTranspose_zero,Matrix.zero_mul,add_zero]
  change ginibreTripleWeightedVariance F G H (-s) 0 t =
    (1/3:ℂ) • (sᴴ*F*s+tᴴ*H*t)-(1/9:ℂ) • (Wᴴ*S⁻¹*W)
  simp only [ginibreTripleWeightedVariance,hMean,hSquare,Matrix.conjTranspose_smul,
    ginibreOneThird_star,Matrix.smul_mul,Matrix.mul_smul,smul_smul,
    show (1/3:ℂ)*(1/3)=1/9 by norm_num,S]

end NHBandPoisson
