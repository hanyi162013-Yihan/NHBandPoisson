module

public import NHBandPoisson.CrossoverCenterPhysicalPositiveMean
public import NHBandPoisson.CrossoverBulkPhysicalMixedCoefficients
public import Mathlib.LinearAlgebra.BilinearMap

/-! Polarization of the positive-frame jets records each quadratic
coefficient as a bilinear form on the two adjacent frame increments. -/

public noncomputable section

open Matrix
open scoped Matrix.Norms.L2Operator Fin.CommRing Fin.IntCast

namespace NHBandPoisson

variable {k : ℕ}
local notation "F" => Fin (k+1)
local notation "X" => HermitianMatrixCoordinates (k+1)
local notation "M" => Matrix F F ℂ
local notation "E" => (X×X)
local notation "B" => (E→ₗ[ℝ] E→ₗ[ℝ] M)

private def crossoverBulkFrameHalfDiagonal : X→ₗ[ℝ] M where
  toFun x := Matrix.diagonal (fun i ↦ ((x.1 i/2:ℝ):ℂ))
  map_add' x y := by
    ext i j
    by_cases h : i=j
    · subst j
      simp only [Matrix.diagonal_apply_eq,Matrix.add_apply,Prod.fst_add,Pi.add_apply,
        add_div,Complex.ofReal_add]
    · simp [Matrix.diagonal_apply_ne,h]
  map_smul' a x := by
    rw [← Matrix.diagonal_smul]
    congr 1
    funext i
    change (((a*x.1 i)/2:ℝ):ℂ)=a • ((x.1 i/2:ℝ):ℂ)
    rw [Complex.real_smul,← Complex.ofReal_mul]
    congr 1
    ring

private def crossoverBulkFrameShearLinear : X→ₗ[ℝ] M :=
  crossoverCenterFrameFirstLinear k-crossoverBulkFrameHalfDiagonal (k:=k)

@[simp] private theorem crossoverBulkFrameShearLinear_apply (x : X) :
    crossoverBulkFrameShearLinear (k:=k) x=ginibreFrameShear x := by
  simp only [crossoverBulkFrameShearLinear,LinearMap.sub_apply,crossoverCenterFrameFirstLinear_apply]
  unfold ginibreFrameLinearPart
  change ginibreFrameShear x+_-(crossoverBulkFrameHalfDiagonal (k:=k)) x=_
  exact add_sub_cancel_right _ _

private def crossoverBulkMatrixAdjointLinear : M→ₗ[ℝ] M where
  toFun A := Aᴴ
  map_add' := Matrix.conjTranspose_add
  map_smul' a A := by simp only [Matrix.conjTranspose_smul,star_trivial,RingHom.id_apply]

def crossoverBulkPhysicalSpecialLinearMap : GinibreSpecialLinearBlocks (E→ₗ[ℝ] M) :=
  let u := -(crossoverCenterFrameFirstLinear k).comp (LinearMap.fst ℝ X X)
  let v := (crossoverCenterFrameFirstLinear k).comp (LinearMap.snd ℝ X X)
  ginibreSpecialLinearFormula u ((crossoverBulkMatrixAdjointLinear (k:=k)).comp u)
    v ((crossoverBulkMatrixAdjointLinear (k:=k)).comp v)

theorem crossoverBulkPhysicalSpecialLinear_eq_linearMap (x y : X) :
    crossoverBulkPhysicalSpecialLinear x y=crossoverBulkPhysicalSpecialLinearMap.map (fun L ↦ L (x,y)) := by
  rw [crossoverBulkPhysicalSpecialLinear_eq]
  simp only [crossoverBulkPhysicalSpecialLinearMap,ginibreSpecialLinearFrameBlocks,ginibreSpecialLinearFormula,
    GinibreSpecialLinearBlocks.map,LinearMap.add_apply,LinearMap.sub_apply,LinearMap.smul_apply,
    LinearMap.comp_apply,LinearMap.neg_apply,LinearMap.fst_apply,LinearMap.snd_apply,
    crossoverCenterFrameFirstLinear_apply]
  rfl

private def crossoverBulkMatrixBilinProduct {D : Type*} [AddCommMonoid D] [Module ℝ D]
    (f g : D→ₗ[ℝ] M) : D→ₗ[ℝ] D→ₗ[ℝ] M :=
  (LinearMap.mul ℝ M).compl₁₂ f g

@[simp] private theorem crossoverBulkMatrixBilinProduct_apply
    {D : Type*} [AddCommMonoid D] [Module ℝ D] (f g : D→ₗ[ℝ] M) (x y : D) :
    crossoverBulkMatrixBilinProduct f g x y=f x*g y := rfl

private def crossoverBulkMatrixBilinAdjoint (f : B) : B :=
  f.compr₂ₛₗ (crossoverBulkMatrixAdjointLinear (k:=k))

@[simp] private theorem crossoverBulkMatrixBilinAdjoint_apply (f : B) (x y : E) :
    crossoverBulkMatrixBilinAdjoint f x y=(f x y)ᴴ := rfl

private def crossoverBulkFrameQuadraticBilin : X→ₗ[ℝ] X→ₗ[ℝ] M :=
  let S := crossoverBulkFrameShearLinear (k:=k)
  let D := crossoverBulkFrameHalfDiagonal (k:=k)
  crossoverBulkMatrixBilinProduct S S+crossoverBulkMatrixBilinProduct S D+
    (1/2:ℂ) • crossoverBulkMatrixBilinProduct D D

@[simp] private theorem crossoverBulkFrameQuadraticBilin_diag (x : X) :
    crossoverBulkFrameQuadraticBilin (k:=k) x x=ginibreFrameQuadraticPart x := by
  simp only [crossoverBulkFrameQuadraticBilin,LinearMap.add_apply,LinearMap.smul_apply,
    crossoverBulkMatrixBilinProduct_apply,crossoverBulkFrameShearLinear_apply,
    ginibreFrameQuadraticPart,pow_two]
  rfl

private def crossoverBulkFrameQuadraticLeft : B :=
  let p := (LinearMap.fst ℝ X X)
  let L := (crossoverCenterFrameFirstLinear k).comp p
  crossoverBulkMatrixBilinProduct L L-(crossoverBulkFrameQuadraticBilin (k:=k)).compl₁₂ p p

private def crossoverBulkFrameQuadraticRight : B :=
  let p := (LinearMap.snd ℝ X X)
  (crossoverBulkFrameQuadraticBilin (k:=k)).compl₁₂ p p

def crossoverBulkPhysicalSpecialQuadraticBilin : GinibreSpecialLinearBlocks B :=
  let u := -(crossoverCenterFrameFirstLinear k).comp (LinearMap.fst ℝ X X)
  let v := (crossoverCenterFrameFirstLinear k).comp (LinearMap.snd ℝ X X)
  let U := crossoverBulkFrameQuadraticLeft (k:=k)
  let V := crossoverBulkFrameQuadraticRight (k:=k)
  let au := (crossoverBulkMatrixAdjointLinear (k:=k)).comp u
  let av := (crossoverBulkMatrixAdjointLinear (k:=k)).comp v
  let H := v+av
  let H' := crossoverBulkMatrixBilinAdjoint V+crossoverBulkMatrixBilinProduct v av+V
  let D := (1/3:ℂ) • (u+au+H)
  let E₂ := (1/3:ℂ) • (crossoverBulkMatrixBilinAdjoint U+crossoverBulkMatrixBilinProduct u au+U+H')
  let P := -D
  let Q := crossoverBulkMatrixBilinProduct D D-E₂
  ⟨(1/3:ℂ) • (Q+crossoverBulkMatrixBilinProduct P u+U),
    (-1/3:ℂ) • (Q+crossoverBulkMatrixBilinProduct P H+H'),
    -((1/9:ℂ) • (crossoverBulkMatrixBilinAdjoint U+crossoverBulkMatrixBilinProduct au P+Q+
      crossoverBulkMatrixBilinProduct (au+P) u+U)),
    ((1/9:ℂ) • (crossoverBulkMatrixBilinAdjoint U+crossoverBulkMatrixBilinProduct au P+Q+
      crossoverBulkMatrixBilinProduct (au+P) H+H')),
    ((1/9:ℂ) • (H'+crossoverBulkMatrixBilinProduct H P+Q+crossoverBulkMatrixBilinProduct (H+P) u+U)),
    ((1/3:ℂ) • H'-(1/9:ℂ) • (H'+crossoverBulkMatrixBilinProduct H P+Q+
      crossoverBulkMatrixBilinProduct (H+P) H+H'))⟩

set_option maxHeartbeats 7000000 in
theorem crossoverBulkPhysicalSpecialQuadratic_eq_bilin (x y : X) :
    crossoverBulkPhysicalSpecialQuadratic x y=
      (crossoverBulkPhysicalSpecialQuadraticBilin (k:=k)).map (fun b ↦ b (x,y) (x,y)) := by
  simp only [crossoverBulkPhysicalSpecialQuadratic,crossoverCenterPhysicalPositiveLocalQuadratic,
    crossoverPhysicalPositiveThetaQuadratic,crossoverCenterPositiveCovarianceQuadratic,crossoverPositiveThetaQuadratic,
    Matrix.toBlocks_fromBlocks₁₁,Matrix.toBlocks_fromBlocks₁₂,Matrix.toBlocks_fromBlocks₂₁,Matrix.toBlocks_fromBlocks₂₂,
    crossoverBulkPhysicalSpecialQuadraticBilin,GinibreSpecialLinearBlocks.map,crossoverBulkFrameQuadraticLeft,
    crossoverBulkFrameQuadraticRight,crossoverBulkMatrixBilinProduct_apply,crossoverBulkMatrixBilinAdjoint_apply,
    LinearMap.add_apply,LinearMap.sub_apply,LinearMap.smul_apply,LinearMap.neg_apply,LinearMap.comp_apply,
    LinearMap.compl₁₂_apply,LinearMap.fst_apply,LinearMap.snd_apply,crossoverCenterFrameFirstLinear_apply,
    crossoverBulkFrameQuadraticBilin_diag,pow_two]
  rfl

local notation "D" => (Fin 3→X)

private def crossoverBulkPositiveNeighborPair (i j : Fin 3) : D→ₗ[ℝ] E :=
  (LinearMap.proj i).prod (LinearMap.proj j)

def crossoverBulkPhysicalPositiveLinearStencil (c : Fin 9) : D→ₗ[ℝ] M :=
  let A := crossoverBulkPhysicalSpecialLinearMap.map
    (fun L ↦ L.comp (crossoverBulkPositiveNeighborPair 0 1))
  let second := crossoverBulkPhysicalSpecialLinearMap.map
    (fun L ↦ L.comp (crossoverBulkPositiveNeighborPair 1 2))
  let adj (L : D→ₗ[ℝ] M) := (crossoverBulkMatrixAdjointLinear (k:=k)).comp L
  ![0,A.leftMean,A.rightMean,adj second.leftMean,adj A.rightMean,
    second.topLeft,A.bottomRight,second.topRight,A.bottomLeft] c

def crossoverBulkPhysicalPositiveQuadraticStencil (c : Fin 9) : D→ₗ[ℝ] D→ₗ[ℝ] M :=
  let p := crossoverBulkPositiveNeighborPair (k:=k) 0 1
  let q := crossoverBulkPositiveNeighborPair (k:=k) 1 2
  let A := crossoverBulkPhysicalSpecialQuadraticBilin.map (fun L ↦ L.compl₁₂ p p)
  let second := crossoverBulkPhysicalSpecialQuadraticBilin.map (fun L ↦ L.compl₁₂ q q)
  let adj (L : D→ₗ[ℝ] D→ₗ[ℝ] M) := L.compr₂ₛₗ (crossoverBulkMatrixAdjointLinear (k:=k))
  ![0,A.leftMean,A.rightMean,adj second.leftMean,adj A.rightMean,
    second.topLeft,A.bottomRight,second.topRight,A.bottomLeft] c

variable {l : ℕ}
local notation "J" => Fin (l+1)
local notation "next" => finRotate (l+1)
local notation "prev" => Equiv.symm (finRotate (l+1))

@[expose] def crossoverBulkPositiveNeighborField (x : J→X) (i : J) (s : Fin 3) : X :=
  x (i+Int.cast (crossoverBulkTraceStencilOffset s))

private theorem crossoverBulkPositiveNeighborField_apply (x : J→X) (i : J) :
    crossoverBulkPositiveNeighborField x i 0=x (prev i) ∧
      crossoverBulkPositiveNeighborField x i 1=x i ∧ crossoverBulkPositiveNeighborField x i 2=x (next i) := by
  have hp : i-1=prev i := by
    apply (finRotate (l+1)).injective
    rw [Equiv.apply_symm_apply,finRotate_apply,sub_add_cancel]
  have h0 : crossoverBulkTraceStencilOffset 0=(-1:ℤ) := by decide
  have h1 : crossoverBulkTraceStencilOffset 1=(0:ℤ) := by decide
  have h2 : crossoverBulkTraceStencilOffset 2=(1:ℤ) := by decide
  simp only [crossoverBulkPositiveNeighborField,h0,h1,h2,Int.cast_neg,Int.cast_one,Int.cast_zero,
    ← sub_eq_add_neg,hp,add_zero,finRotate_apply,true_and]

set_option maxHeartbeats 4500000 in
theorem ginibreRingScalarDeterminantTerms_linearLeft_positive_stencil (a : ℂ)
    (R R₁ V V₁ : J→M) (A : J→GinibreSpecialLinearBlocks M) (x : J→X) (c : Fin 9) (i : J) :
    let second (j : J) := crossoverBulkPhysicalSpecialLinear (x (prev j)) (x j)
    let T := ginibreRingScalarDeterminantTerms a R R₁ V V₁ A second
    (T c).linearLeft i=crossoverBulkPhysicalPositiveLinearStencil c (crossoverBulkPositiveNeighborField x i) := by
  intro second T
  let p := crossoverBulkPositiveNeighborField x i
  have hp := crossoverBulkPositiveNeighborField_apply x i
  change (T c).linearLeft i=crossoverBulkPhysicalPositiveLinearStencil c p
  have h₁ : second i=crossoverBulkPhysicalSpecialLinearMap.map (fun L ↦ L (p 0,p 1)) := by
    rw [show p 0=x (prev i) from hp.1,show p 1=x i from hp.2.1]
    exact crossoverBulkPhysicalSpecialLinear_eq_linearMap _ _
  have h₂ : second (next i)=crossoverBulkPhysicalSpecialLinearMap.map (fun L ↦ L (p 1,p 2)) := by
    rw [show p 1=x i from hp.2.1,show p 2=x (next i) from hp.2.2]
    simpa only [second,Equiv.symm_apply_apply] using crossoverBulkPhysicalSpecialLinear_eq_linearMap (x i) (x (next i))
  have h₂' := h₂
  rw [finRotate_apply] at h₂'
  fin_cases c <;>
    simp [T,ginibreRingScalarDeterminantTerms,crossoverBulkPhysicalPositiveLinearStencil,
      h₁,h₂',GinibreSpecialLinearBlocks.map,crossoverBulkPositiveNeighborPair,crossoverBulkMatrixAdjointLinear]

set_option maxHeartbeats 4500000 in
theorem crossoverBulkPhysicalTensorLeftQuadratic_eq_positive_stencil (x : J→X) (c : Fin 9) (i : J) :
    let p := crossoverBulkPositiveNeighborField x i
    crossoverBulkPhysicalTensorLeftQuadratic x c i=crossoverBulkPhysicalPositiveQuadraticStencil c p p := by
  intro p
  let second (j : J) := crossoverBulkPhysicalSpecialQuadratic (x (prev j)) (x j)
  have hp := crossoverBulkPositiveNeighborField_apply x i
  have h₁ : second i=crossoverBulkPhysicalSpecialQuadraticBilin.map (fun L ↦ L (p 0,p 1) (p 0,p 1)) := by
    rw [show p 0=x (prev i) from hp.1,show p 1=x i from hp.2.1]
    exact crossoverBulkPhysicalSpecialQuadratic_eq_bilin _ _
  have h₂ : second (next i)=crossoverBulkPhysicalSpecialQuadraticBilin.map (fun L ↦ L (p 1,p 2) (p 1,p 2)) := by
    rw [show p 1=x i from hp.2.1,show p 2=x (next i) from hp.2.2]
    simpa only [second,Equiv.symm_apply_apply] using crossoverBulkPhysicalSpecialQuadratic_eq_bilin (x i) (x (next i))
  have hQ : crossoverBulkPhysicalTensorLeftQuadratic x=
      ![fun _ ↦ 0,fun j ↦ (second j).leftMean,fun j ↦ (second j).rightMean,
        fun j ↦ (second (next j)).leftMeanᴴ,fun j ↦ (second j).rightMeanᴴ,fun j ↦ (second (next j)).topLeft,
        fun j ↦ (second j).bottomRight,fun j ↦ (second (next j)).topRight,fun j ↦ (second j).bottomLeft] := rfl
  rw [hQ]
  have h₂' := h₂
  rw [finRotate_apply] at h₂'
  fin_cases c <;>
    simp [crossoverBulkPhysicalPositiveQuadraticStencil,h₁,h₂',
      GinibreSpecialLinearBlocks.map,crossoverBulkPositiveNeighborPair,crossoverBulkMatrixAdjointLinear]

end NHBandPoisson
