module

public import NHBandPoisson.GinibrePolarDeterminantPolynomial
public import NHBandPoisson.SchurFlagRingOrdinaryFactors
public import NHBandPoisson.SchurFlagDeterminantBounds
public import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-! The special determinant can be expanded using only k² radial columns at each site. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators ComplexConjugate

namespace NHBandPoisson

variable {L k m : ℕ}
local notation "J" => Fin L
local notation "F" => Fin k
local notation "T" => Fin m
local notation "A" => Matrix T T ℂ
local notation "S" => GinibreDualityFlavorIndex m k
local notation "K" => J × (F × F)

def ginibreSpecialRadialLeft {C : Type*} [CommRing C] (φ : ℂ →+* C)
    (P : J → Matrix T F ℂ) (x : J → Matrix F F C) : Matrix S K C :=
  Matrix.of (fun p j ↦ match p with
    | .inl p => -(φ (P j.1 p.1 j.2.1) * x j.1 p.2 j.2.2)
    | .inr _ => 0)

def ginibreSpecialRadialRight {C : Type*} [CommRing C] (φ : ℂ →+* C)
    (Q : J → Matrix F T ℂ) : Matrix K S C :=
  Matrix.of (fun j q ↦ match q with
    | .inl _ => 0
    | .inr q => if j.2.2=q.2 then φ (Q j.1 j.2.1 q.1) else 0)

def ginibreSpecialRadialAugmented {C : Type*} [CommRing C] (φ : ℂ →+* C)
    (D : A) (z : F → ℂ) (P : J → Matrix T F ℂ) (Q : J → Matrix F T ℂ) (B : J → A)
    (x y : J → Matrix F F C) : Matrix (S ⊕ K) (S ⊕ K) C :=
  Matrix.fromBlocks (ginibreFormalSpecialMatrix φ D z (fun _ ↦ 0) B (fun _ ↦ 0) y)
    (ginibreSpecialRadialLeft φ P x) (-ginibreSpecialRadialRight φ Q) 1

/-- An identity Schur complement moves every radial variable into the extra columns. -/
theorem det_ginibreSpecialRadialAugmented {C : Type*} [CommRing C] (φ : ℂ →+* C)
    (D : A) (z : F → ℂ) (P : J → Matrix T F ℂ) (Q : J → Matrix F T ℂ) (B : J → A)
    (x y : J → Matrix F F C) :
    (ginibreSpecialRadialAugmented φ D z P Q B x y).det =
      (ginibreFormalSpecialMatrix φ D z (fun i ↦ P i*Q i) B x y).det := by
  unfold ginibreSpecialRadialAugmented
  rw [Matrix.det_fromBlocks_one₂₂,Matrix.mul_neg,sub_neg_eq_add]
  congr 1
  ext (p|p) (q|q)
  · simp [ginibreFormalSpecialMatrix,ginibreSpecialRadialLeft,ginibreSpecialRadialRight,Matrix.mul_apply]
  · simp only [Matrix.add_apply,ginibreFormalSpecialMatrix,Matrix.fromBlocks_apply₁₂,
      Matrix.of_apply,Matrix.zero_apply,map_zero,zero_mul,Finset.sum_const_zero,neg_zero,zero_add,
      Matrix.mul_apply,ginibreSpecialRadialLeft,ginibreSpecialRadialRight,Fintype.sum_prod_type]
    simp only [neg_mul,← Finset.sum_neg_distrib]
    congr 1
    funext i
    simp only [map_sum,map_mul,Finset.sum_mul,← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro a _
    simp only [mul_ite,mul_zero,apply_ite (fun z : C ↦ -z),neg_zero,
      Finset.sum_ite_eq',Finset.mem_univ,ite_true]
    ring
  · simp [ginibreFormalSpecialMatrix,ginibreSpecialRadialLeft,ginibreSpecialRadialRight,Matrix.mul_apply]
  · simp [ginibreFormalSpecialMatrix,ginibreSpecialRadialLeft,ginibreSpecialRadialRight,Matrix.mul_apply]

def ginibreSiteAmplitudeRows (U : Matrix (J × F) T ℂ) (i : J) : Matrix F T ℂ :=
  Matrix.of (fun a p ↦ U (i,a) p)

theorem ginibreRingAmplitudeBlock_compress_rows {l : ℕ}
    (U : Matrix (Fin (l+1) × F) T ℂ) (i : Fin (l+1)) :
    Uᴴ * ginibreRingAmplitudeBlock i * U =
      (ginibreSiteAmplitudeRows U i)ᴴ * ginibreSiteAmplitudeRows U i := by
  rw [Matrix.mul_assoc]
  ext p q
  rw [Matrix.mul_apply,Matrix.mul_apply (M := (ginibreSiteAmplitudeRows U i)ᴴ)]
  simp only [Matrix.conjTranspose_apply,ginibreRingAmplitudeBlock,Matrix.diagonal_mul,
    ginibreSiteAmplitudeRows,Matrix.of_apply,Fintype.sum_prod_type]
  simp_rw [ite_mul,one_mul,zero_mul,mul_ite,mul_zero,Finset.sum_ite_irrel]
  simp only [Finset.sum_const_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true]

theorem ginibreSiteAmplitudeRows_norm_sq_sum (U : Matrix (J × F) T ℂ) (hU : Uᴴ*U=1) :
    (∑ i : J, ∑ a : F, ∑ p : T, ‖ginibreSiteAmplitudeRows U i a p‖^2) = (m:ℝ) := by
  calc
    _ = (Uᴴ*U).trace.re := by
      rw [trace_re_conjTranspose_mul_eq_sum_directionLengthSq,Fintype.sum_prod_type]
      rfl
    _ = _ := by rw [hU]; simp

end NHBandPoisson
