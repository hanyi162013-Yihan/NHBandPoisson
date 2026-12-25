module

public import NHBandPoisson.CrossoverBlockCausalCutReversal
public import NHBandPoisson.CrossoverTwoSidedBorder
public import NHBandPoisson.CrossoverPathFunctional

/-! After balancing the two zero modes, the ideal physical cut has
constant incoming normal columns. Reversing its lower cut puts both
blocks in the causal path equation. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators

namespace NHBandPoisson

variable {L k : ℕ}
local notation "J" => Fin L
local notation "F" => Fin k
local notation "M" => Matrix F F ℂ
local notation "U" => ComplexUnitary F
local notation "P" => F×F
local notation "H" => Matrix P P ℂ
local notation "I" => J×P
local notation "A" => Matrix (I⊕I) (I⊕I) ℂ
local notation "B" => Matrix ((I⊕I)⊕(P⊕P)) ((I⊕I)⊕(P⊕P)) ℂ

def crossoverBalancedCutColumns : Matrix (I⊕I) (P⊕P) ℂ :=
  let C := crossoverBlockCausalOuterLeft (fun _ : J ↦ (1:H))
  Matrix.fromBlocks C 0 0 C

def crossoverBalancedCutReadout (P₀ Q₀ : J→H) (h : ℂ) :
    Matrix (P⊕P) (I⊕I) ℂ :=
  Matrix.fromBlocks (crossoverBlockCausalOuterRight (fun i ↦ (-h) • P₀ i)) 0
    0 (crossoverBlockCausalOuterRight (fun i ↦ (-h) • Q₀ i))

def crossoverBalancedCutKernel (Z : H) (P₀ Q₀ : J→H) (c : ℂ) : A :=
  let V (_i : J) : H := 1
  Matrix.fromBlocks 0 (crossoverBlockCausalOuter V (fun i ↦ c • (Z*Q₀ i)))
    (-crossoverBlockAntiCausalOuter V (fun i ↦ c • (Zᴴ*P₀ i))) 0

def crossoverBalancedCausalKernel (Z : H) (P₀ Q₀ : J→H) (c : ℂ) : A :=
  let V (_i : J) : H := 1
  Matrix.fromBlocks 0 (crossoverBlockCausalOuter V (fun i ↦ c • (Z*Q₀ i)))
    (crossoverBlockCausalOuter V (fun i ↦ c • (Zᴴ*P₀ i))) 0

def crossoverBalancedCausalDiagonal (Z : H) (P₀ : J→H) (c : ℂ) : A :=
  Matrix.fromBlocks 0 0 (crossoverBlockCausalOuterDiagonal (fun _ : J ↦ (1:H))
    (fun i ↦ c • (Zᴴ*P₀ i))) 0

theorem det_crossoverBalancedCutBorder_eq_causal (Z : H) (P₀ Q₀ : J→H) (c h : ℂ) :
    let D := crossoverBalancedCutColumns (L:=L) (k:=k)
    let E := crossoverBalancedCutReadout P₀ Q₀ h
    (Matrix.fromBlocks (1+crossoverBalancedCutKernel Z P₀ Q₀ c) D E 0 : B).det=
      (Matrix.fromBlocks
        (1+crossoverBalancedCausalKernel Z P₀ Q₀ c+crossoverBalancedCausalDiagonal Z P₀ c)
        D E 0 : B).det := by
  intro D E
  let V (_i : J) : H := 1
  let C : A := Matrix.fromBlocks (0:Matrix I I ℂ)
    (crossoverBlockCausalOuter V (fun i ↦ c • (Z*Q₀ i))) 0 0
  have h := det_crossoverBlockWeightedBorder_reverse_lowerCut (1+C)
    (crossoverBlockCausalOuterLeft V) V (fun i ↦ c • (Zᴴ*P₀ i)) E
  simpa only [D,crossoverBalancedCutColumns,C,V,add_assoc,Matrix.fromBlocks_add,add_zero,zero_add,
    crossoverBalancedCutKernel,crossoverBalancedCausalKernel,crossoverBalancedCausalDiagonal] using h

theorem trace_crossoverBalancedCausalDiagonal (Z : H) (P₀ : J→H) (c : ℂ) :
    (crossoverBalancedCausalDiagonal Z P₀ c).trace=0 :=
  trace_crossoverBlockCausalReversalDiagonal (fun _ : J ↦ (1:H)) (fun i ↦ c • (Zᴴ*P₀ i))

end NHBandPoisson
