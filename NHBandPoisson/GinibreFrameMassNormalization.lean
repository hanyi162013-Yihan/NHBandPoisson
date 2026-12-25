module

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Measurable

/-! Normalization of an anchored cyclic frame by the square root of its mean mass. -/

@[expose] public noncomputable section

open Matrix MeasureTheory
open scoped MatrixOrder Matrix.Norms.L2Operator ComplexOrder BigOperators

namespace NHBandPoisson

variable {J : Type*} [Fintype J] [DecidableEq J]
local notation "M" => Matrix J J ℂ

def ginibreCycleMean (l : ℕ) (A : Fin (l+1) → M) : M :=
  (((l+1:ℕ):ℝ)⁻¹:ℝ) • ∑ i, A i

@[simp] theorem ginibreCycleMean_const (l : ℕ) (B : M) :
    ginibreCycleMean l (fun _ ↦ B)=B := by
  have hL : 0<((l+1:ℕ):ℝ) := by positivity
  rw [ginibreCycleMean,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℝ,smul_smul,inv_mul_cancel₀ hL.ne',one_smul]

theorem ginibreCycleMean_sub (l : ℕ) (A B : Fin (l+1) → M) :
    ginibreCycleMean l (fun i ↦ A i-B i)=ginibreCycleMean l A-ginibreCycleMean l B := by
  simp only [ginibreCycleMean,Finset.sum_sub_distrib,smul_sub]

theorem norm_ginibreCycleMean_le (l : ℕ) (A : Fin (l+1) → M) {b : ℝ}
    (hb : ∀ i, ‖A i‖≤b) : ‖ginibreCycleMean l A‖≤b := by
  have hL : 0<((l+1:ℕ):ℝ) := by positivity
  rw [ginibreCycleMean,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hL.le)]
  apply mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ hb i))
    (inv_nonneg.mpr hL.le) |>.trans_eq
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_assoc,
    inv_mul_cancel₀ hL.ne',one_mul]

theorem ginibreCycleMean_mul (l : ℕ) (A : Fin (l+1) → M) (B C : M) :
    ginibreCycleMean l (fun i ↦ B*A i*C)=B*ginibreCycleMean l A*C := by
  simp only [ginibreCycleMean,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_sum,Matrix.sum_mul]

def ginibreFrameMeanMass (l : ℕ) (H : Fin (l+1) → M) : M :=
  ginibreCycleMean l (fun i ↦ H i*(H i)ᴴ)

def ginibreFrameMassRoot (l : ℕ) (H : Fin (l+1) → M) : M :=
  CFC.sqrt (ginibreFrameMeanMass l H)

def ginibreMassNormalizedFrame (l : ℕ) (H : Fin (l+1) → M) (i : Fin (l+1)) : M :=
  (ginibreFrameMassRoot l H)⁻¹*H i

theorem ginibreFrameMeanMass_posDef (l : ℕ) (H : Fin (l+1) → M)
    (hH : ∀ i, IsUnit (H i)) : (ginibreFrameMeanMass l H).PosDef := by
  have hL : 0<((l+1:ℕ):ℝ) := by positivity
  apply (Matrix.posDef_sum Finset.univ_nonempty (fun i _ ↦ ?_)).smul (inv_pos.mpr hL)
  exact Matrix.PosDef.mul_conjTranspose_self (H i) (Matrix.vecMul_injective_of_isUnit (hH i))

theorem ginibreFrameMassRoot_posDef (l : ℕ) (H : Fin (l+1) → M)
    (hH : ∀ i, IsUnit (H i)) : (ginibreFrameMassRoot l H).PosDef := by
  let A := ginibreFrameMeanMass l H
  let S := ginibreFrameMassRoot l H
  have hA := ginibreFrameMeanMass_posDef l H hH
  have hSq : S*S=A := CFC.sqrt_mul_sqrt_self A hA.posSemidef.nonneg
  have hD := (Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit
  rw [← hSq,Matrix.det_mul] at hD
  exact (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).posDef_iff_isUnit.mpr
    ((Matrix.isUnit_iff_isUnit_det S).mpr (isUnit_of_mul_isUnit_left hD))

theorem ginibreFrameMeanMass_normalized (l : ℕ) (H : Fin (l+1) → M)
    (hH : ∀ i, IsUnit (H i)) : ginibreFrameMeanMass l (ginibreMassNormalizedFrame l H)=1 := by
  let A := ginibreFrameMeanMass l H
  let S := ginibreFrameMassRoot l H
  have hA := ginibreFrameMeanMass_posDef l H hH
  have hS := ginibreFrameMassRoot_posDef l H hH
  have hD := (Matrix.isUnit_iff_isUnit_det S).mp hS.isUnit
  have hSq : S*S=A := CFC.sqrt_mul_sqrt_self A hA.posSemidef.nonneg
  have hInvAdj : (S⁻¹)ᴴ=S⁻¹ := hS.inv.isHermitian.eq
  change ginibreCycleMean l (fun i ↦ S⁻¹*H i*(S⁻¹*H i)ᴴ)=1
  simp only [Matrix.conjTranspose_mul,hInvAdj,← Matrix.mul_assoc]
  rw [show (fun i ↦ S⁻¹*H i*(H i)ᴴ*S⁻¹)=(fun i ↦ S⁻¹*(H i*(H i)ᴴ)*S⁻¹) by
    funext i; rw [Matrix.mul_assoc S⁻¹ (H i) (H i)ᴴ],ginibreCycleMean_mul]
  change S⁻¹*A*S⁻¹=1
  rw [← hSq,← Matrix.mul_assoc S⁻¹ S S,Matrix.nonsing_inv_mul _ hD,Matrix.one_mul,
    Matrix.mul_nonsing_inv _ hD]

theorem ginibreMassNormalizedFrame_inv (l : ℕ) (H : Fin (l+1) → M)
    (hH : ∀ i, IsUnit (H i)) (i : Fin (l+1)) :
    (ginibreMassNormalizedFrame l H i)⁻¹=(H i)⁻¹*ginibreFrameMassRoot l H := by
  let S := ginibreFrameMassRoot l H
  have hD := (Matrix.isUnit_iff_isUnit_det S).mp (ginibreFrameMassRoot_posDef l H hH).isUnit
  change (S⁻¹*H i)⁻¹=(H i)⁻¹*S
  apply Matrix.inv_eq_right_inv
  rw [Matrix.mul_assoc,← Matrix.mul_assoc (H i) (H i)⁻¹ S,
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp (hH i)),Matrix.one_mul,
    Matrix.nonsing_inv_mul _ hD]

theorem ginibreMassNormalizedFrame_relative (l : ℕ) (H : Fin (l+1) → M)
    (hH : ∀ i, IsUnit (H i)) (i j : Fin (l+1)) :
    (ginibreMassNormalizedFrame l H i)⁻¹*ginibreMassNormalizedFrame l H j=(H i)⁻¹*H j := by
  let S := ginibreFrameMassRoot l H
  have hD := (Matrix.isUnit_iff_isUnit_det S).mp (ginibreFrameMassRoot_posDef l H hH).isUnit
  rw [ginibreMassNormalizedFrame_inv l H hH i]
  change (H i)⁻¹*S*(S⁻¹*H j)=(H i)⁻¹*H j
  rw [Matrix.mul_assoc,← Matrix.mul_assoc S S⁻¹,Matrix.mul_nonsing_inv _ hD,Matrix.one_mul]

end NHBandPoisson
