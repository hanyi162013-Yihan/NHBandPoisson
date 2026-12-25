module

public import NHBandPoisson.CrossoverBalancedCutBorder
public import NHBandPoisson.CrossoverBlockCausalGridBorder

/-! The strictly causal balanced cut is exactly the finite Euler
border, reindexed by time first and internal block second. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators

namespace NHBandPoisson

variable {L k : ℕ}
local notation "J" => Fin L
local notation "F" => Fin k
local notation "P" => F×F
local notation "H" => Matrix P P ℂ
local notation "I" => J×P
local notation "N" => P⊕P
local notation "d" => Fintype.card N
local notation "K" => Fin d
local notation "T" => Matrix K K ℂ

def crossoverBalancedCausalStep (Z : H) (P₀ Q₀ : J→H) (c : ℂ) (j : ℕ) : T :=
  if hj : j<L then
    let e := (Fintype.equivFin N).symm
    (Matrix.fromBlocks (0:H) (-(c • (Z*Q₀ ⟨j,hj⟩))) (-(c • (Zᴴ*P₀ ⟨j,hj⟩))) 0).submatrix e e
  else 0

def crossoverBalancedCausalWeight (P₀ Q₀ : J→H) (h : ℂ) (j : ℕ) : T :=
  if hj : j<L then
    let e := (Fintype.equivFin N).symm
    (Matrix.fromBlocks (h • P₀ ⟨j,hj⟩) 0 0 (h • Q₀ ⟨j,hj⟩)).submatrix e e
  else 0

set_option maxHeartbeats 1900000 in
theorem det_crossoverBalancedCausalBorder_eq_euler (Z : H) (P₀ Q₀ : J→H) (c h : ℂ) :
    let D := crossoverBalancedCutColumns (L:=L) (k:=k)
    let E := crossoverBalancedCutReadout P₀ Q₀ h
    let R := crossoverBalancedCausalKernel Z P₀ Q₀ c
    (Matrix.fromBlocks (1+R) D E (0:Matrix N N ℂ)).det=
      (crossoverBlockEulerBorder (crossoverBalancedCausalStep Z P₀ Q₀ c)
        (crossoverBalancedCausalWeight P₀ Q₀ h) L).det := by
  intro D E R
  let e := (Fintype.equivFin N).symm
  let g : (J ×ₗ K)≃I⊕I :=
    (toLex : (J×K)≃(J ×ₗ K)).symm.trans
      (((Equiv.refl J).prodCongr e).trans (Equiv.prodSumDistrib J P P))
  let f := g.sumCongr e
  let S := Matrix.fromBlocks (1+R) D E (0:Matrix N N ℂ)
  have hg (i : J ×ₗ K) : g i=(Equiv.prodSumDistrib J P P) ((ofLex i).1,e (ofLex i).2) := rfl
  have hK₀ (i j : J ×ₗ K) :
      R (g i) (g j)=crossoverArcCausalGridKernel L (crossoverBalancedCausalStep Z P₀ Q₀ c) i j := by
    rw [hg,hg]
    unfold crossoverArcCausalGridKernel crossoverBalancedCausalStep
    have hj := (ofLex j).1.isLt
    simp only [dite_eq_left hj,Matrix.submatrix_apply]
    generalize (ofLex i).1 = s
    generalize (ofLex j).1 = t at *
    rcases hs : e (ofLex i).2 with (a|a) <;> rcases ht : e (ofLex j).2 with (b|b) <;>
      simp only [hs,ht,Equiv.prodSumDistrib_apply_left,Equiv.prodSumDistrib_apply_right,
        R,crossoverBalancedCausalKernel,Matrix.fromBlocks_apply₁₁,Matrix.fromBlocks_apply₁₂,
        Matrix.fromBlocks_apply₂₁,Matrix.fromBlocks_apply₂₂,crossoverBlockCausalOuter,
        Matrix.zero_apply,neg_zero,Matrix.neg_apply,neg_neg,ite_self,Matrix.one_mul]
  have hD (i : J ×ₗ K) (j : K) :
      D (g i) (e j)=crossoverArcCausalGridStack L (fun _ ↦ (1:T)) i j := by
    rw [hg]
    change D _ (e j)=(1:T) (ofLex i).2 j
    rw [← Matrix.submatrix_one_equiv e]
    rcases hi : e (ofLex i).2 with (a|a) <;> rcases hj : e j with (b|b) <;>
      simp only [hi,hj,Matrix.submatrix_apply,Equiv.prodSumDistrib_apply_left,
        Equiv.prodSumDistrib_apply_right,D,crossoverBalancedCutColumns,crossoverBlockCausalOuterLeft,
        ← Matrix.fromBlocks_one,Matrix.fromBlocks_apply₁₁,Matrix.fromBlocks_apply₁₂,
        Matrix.fromBlocks_apply₂₁,Matrix.fromBlocks_apply₂₂,Matrix.zero_apply]
  have hE (i : K) (j : J ×ₗ K) :
      E (e i) (g j)=crossoverArcCausalGridOutput L (crossoverBalancedCausalWeight P₀ Q₀ h) i j := by
    rw [hg]
    unfold crossoverArcCausalGridOutput crossoverBalancedCausalWeight
    have hj := (ofLex j).1.isLt
    simp only [dite_eq_left hj,Matrix.submatrix_apply]
    rcases hi : e i with (a|a) <;> rcases hj' : e (ofLex j).2 with (b|b) <;>
      simp only [hi,hj',Equiv.prodSumDistrib_apply_left,Equiv.prodSumDistrib_apply_right,
        E,crossoverBalancedCutReadout,crossoverBlockCausalOuterRight,Matrix.fromBlocks_apply₁₁,
        Matrix.fromBlocks_apply₁₂,Matrix.fromBlocks_apply₂₁,Matrix.fromBlocks_apply₂₂,
        Matrix.zero_apply,neg_zero,Matrix.neg_apply,Matrix.smul_apply,neg_smul,smul_eq_mul,neg_mul]
  have hMat :
      S.submatrix f f=crossoverBlockEulerBorder (crossoverBalancedCausalStep Z P₀ Q₀ c)
        (crossoverBalancedCausalWeight P₀ Q₀ h) L := by
    ext (i|i) (j|j)
    · change ((1+R : Matrix (I⊕I) (I⊕I) ℂ) (g i) (g j))=_
      rw [Matrix.add_apply,hK₀,show (1:Matrix (I⊕I) (I⊕I) ℂ) (g i) (g j)=
        (1:Matrix (J ×ₗ K) (J ×ₗ K) ℂ) i j from congrFun (congrFun (Matrix.submatrix_one_equiv g) i) j]
      rfl
    · exact hD i j
    · exact hE i j
    · rfl
  rw [← Matrix.det_submatrix_equiv_self f S,hMat]

end NHBandPoisson
