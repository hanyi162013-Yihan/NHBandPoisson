module

public import NHBandPoisson.GinibreShiftedTensorDeterminant
public import NHBandPoisson.GinibreSpecialLinearTrace
public import NHBandPoisson.CrossoverIndependentEdgeGauge
public import Mathlib.Data.Fin.VecNotation

/-! The nine scalar determinant terms, with their actual coefficients,
flat reference values, and first-order variations. -/

@[expose] public noncomputable section

open Matrix
open scoped Kronecker Fin.CommRing BigOperators

namespace NHBandPoisson

variable {l k : ℕ}
local notation "J" => Fin (l+1)
local notation "F" => Fin k
local notation "M" => Matrix F F ℂ
local notation "P" => Matrix (F×F) (F×F) ℂ
local notation "U" => ComplexUnitary F
local notation "Block" => GinibreSpecialLinearBlocks M
local notation "next" => finRotate (l+1)

def ginibreSpecialActualBlocks (g h : M) : Block :=
  let K := ginibreLocalSpecialEdgeCovariance g h
  ⟨ginibreLocalSpecialThetaLeft g h,ginibreLocalSpecialThetaRight g h,
    K.toBlocks₁₁,K.toBlocks₁₂,K.toBlocks₂₁,K.toBlocks₂₂⟩

def ginibreSpecialFlatBlocks (k : ℕ) : GinibreSpecialLinearBlocks (Matrix (Fin k) (Fin k) ℂ) :=
  ⟨(1/3:ℂ) • 1,(-1/3:ℂ) • 1,(2/9:ℂ) • 1,(1/9:ℂ) • 1,(1/9:ℂ) • 1,(2/9:ℂ) • 1⟩

@[simp] theorem ginibreSpecialActualBlocks_one :
    ginibreSpecialActualBlocks (1:M) 1=ginibreSpecialFlatBlocks k := by
  simp [ginibreSpecialActualBlocks,ginibreSpecialFlatBlocks,ginibreLocalSpecialEdgeCovariance_flat]

def ginibreRingScalarDeterminantTerms (a : ℂ) (R R₁ V V₁ : J → M) (A B : J → Block) :
    Fin 9 → GinibreShiftedTensorTerm l F F :=
  let E := ginibreSpecialFlatBlocks k
  let Δ : ℂ := ((1-‖a‖^2:ℝ):ℂ)
  let L (i : J) := A i
  let d (i : J) := B i
  let idM (_ : J) : M := 1
  let zeroM (_ : J) : M := 0
  ![
    ⟨true,true,0,1,idM,R,1,Δ • 1,zeroM,R₁⟩,
    ⟨true,false,-1,a,(fun i ↦ (L i).leftMean),idM,E.leftMean,1,(fun i ↦ (d i).leftMean),zeroM⟩,
    ⟨true,false,0,a,(fun i ↦ (L i).rightMean),idM,E.rightMean,1,(fun i ↦ (d i).rightMean),zeroM⟩,
    ⟨false,true,1,-star a,(fun i ↦ (L (next i)).leftMeanᴴ),V,E.leftMeanᴴ,1,
      (fun i ↦ (d (next i)).leftMeanᴴ),V₁⟩,
    ⟨false,true,0,-star a,(fun i ↦ (L i).rightMeanᴴ),idM,E.rightMeanᴴ,1,
      (fun i ↦ (d i).rightMeanᴴ),zeroM⟩,
    ⟨false,false,0,1,(fun i ↦ (L (next i)).topLeft),V,E.topLeft,1,(fun i ↦ (d (next i)).topLeft),V₁⟩,
    ⟨false,false,0,1,(fun i ↦ (L i).bottomRight),idM,E.bottomRight,1,(fun i ↦ (d i).bottomRight),zeroM⟩,
    ⟨false,false,1,1,(fun i ↦ (L (next i)).topRight),V,E.topRight,1,(fun i ↦ (d (next i)).topRight),V₁⟩,
    ⟨false,false,-1,1,(fun i ↦ (L i).bottomLeft),idM,E.bottomLeft,1,(fun i ↦ (d i).bottomLeft),zeroM⟩]

theorem ginibreRingScalarDeterminantTerms_offset (a : ℂ) (R R₁ V V₁ : J → M) (A B : J → Block)
    (j : Fin 9) :
    let d := (ginibreRingScalarDeterminantTerms a R R₁ V V₁ A B j).offset
    d=0 ∨ d=1 ∨ d=-1 := by
  fin_cases j <;> simp [ginibreRingScalarDeterminantTerms]

theorem sum_ginibre_finNine {Q : Type*} [AddCommMonoid Q] (f : Fin 9 → Q) :
    (∑ j, f j)=f 0+f 1+f 2+f 3+f 4+f 5+f 6+f 7+f 8 := by
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero,add_assoc]
  rfl

theorem sum_actual_crossoverLocalScalarDeterminantTerms (hl : 3≤l+1)
    (a : ℂ) (g h R R₁ V V₁ : J → M) (B : J → Block) :
    let A (i : J) := ginibreSpecialActualBlocks (g i) (h i)
    let T := ginibreRingScalarDeterminantTerms a R R₁ V V₁ A B
    let e := ginibreRingAugmentedTensorEquiv l k
    (∑ j, (T j).actual)=(crossoverLocalGaugedAugmented g h R V a).submatrix e e := by
  intro A T e
  rw [crossoverLocalGaugedAugmented_eq_shiftedFactors hl]
  apply (sum_ginibre_finNine (fun j ↦ (T j).actual)).trans
  simp only [T,ginibreRingScalarDeterminantTerms,ginibreRingShiftedFactors,
    GinibreShiftedTensorTerm.actual,GinibreShiftedTensorTerm.embed,Matrix.cons_val_zero,
    ginibreSpecialActualBlocks,A]
  rfl

theorem sum_actual_ginibreRingScalarDeterminantTerms (hl : 3≤l+1)
    (a : ℂ) (g h R R₁ V₁ : J → M) (u : J → U) (B : J → Block) :
    let A (i : J) := ginibreSpecialActualBlocks (g i) (h i)
    let V (i : J) := ginibreRingRelativeUnitary u i (next i)
    let T := ginibreRingScalarDeterminantTerms a R R₁ V V₁ A B
    let e := ginibreRingAugmentedTensorEquiv l k
    (∑ j, (T j).actual)=(ginibreRingGaugedAugmented g h R u a).submatrix e e := by
  intro A V T e
  rw [← crossoverLocalGaugedAugmented_eq]
  exact sum_actual_crossoverLocalScalarDeterminantTerms hl a g h R R₁ V V₁ B

private theorem sum_flat_ginibreRingScalarDeterminantTerms_eq_shiftedFactors (a : ℂ)
    (R R₁ V V₁ : J → M) (A B : J → Block) :
    let E := ginibreSpecialFlatBlocks k
    let R₀ (_ : J) : M := ((1-‖a‖^2:ℝ):ℂ) • 1
    (∑ j, (ginibreRingScalarDeterminantTerms a R R₁ V V₁ A B j).flat)=
      ginibreRingShiftedFactors (fun c X Y ↦ c • (X ⊗ₖ Y)) a R₀
        (fun _ ↦ E.leftMean) (fun _ ↦ E.rightMean) (fun _ ↦ E.topLeft)
        (fun _ ↦ E.topRight) (fun _ ↦ E.bottomLeft) (fun _ ↦ E.bottomRight) (fun _ ↦ 1) := by
  intro E R₀
  let T := ginibreRingScalarDeterminantTerms a R R₁ V V₁ A B
  change (∑ j, (T j).flat)=_
  apply (sum_ginibre_finNine (fun j ↦ (T j).flat)).trans
  simp only [T,ginibreRingScalarDeterminantTerms,ginibreRingShiftedFactors,
    GinibreShiftedTensorTerm.flat,GinibreShiftedTensorTerm.embed,Matrix.cons_val_zero]
  rfl

set_option maxHeartbeats 250000 in
theorem sum_flat_ginibreRingScalarDeterminantTerms (hl : 3≤l+1) (a : ℂ)
    (R R₁ V V₁ : J → M) (A B : J → Block) :
    (∑ j, (ginibreRingScalarDeterminantTerms a R R₁ V V₁ A B j).flat)=
      ginibreFlatAugmentedSiteEdge (l+1) a ⊗ₖ (1:P) := by
  let R₀ (_ : J) : M := ((1-‖a‖^2:ℝ):ℂ) • 1
  let u₀ (_ : J) : U := 1
  have hV (i : J) : ginibreRingRelativeUnitary u₀ i (next i)=1 := by
    exact ginibreRingRelativeUnitary_self (fun _ : J ↦ (1:U)) i
  have hG := ginibreRingGaugedAugmented_eq_shiftedFactors (l:=l) (k:=k) hl
    (fun _ ↦ (1:M)) (fun _ ↦ 1) R₀ u₀ a
  have hU := ginibreRingGaugedAugmented_flat (l:=l) (k:=k) a (1:U)
  refine (sum_flat_ginibreRingScalarDeterminantTerms_eq_shiftedFactors a R R₁ V V₁ A B).trans ?_
  refine Eq.trans ?_ hU
  unfold ginibreSpecialFlatBlocks
  simpa only [ginibreLocalSpecialThetaLeft_flat,ginibreLocalSpecialThetaRight_flat,
    ginibreLocalSpecialEdgeCovariance_flat,Matrix.toBlocks_fromBlocks₁₁,Matrix.toBlocks_fromBlocks₁₂,
    Matrix.toBlocks_fromBlocks₂₁,Matrix.toBlocks_fromBlocks₂₂,hV] using hG.symm

end NHBandPoisson
